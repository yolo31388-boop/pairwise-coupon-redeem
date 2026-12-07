"""优惠券领取与核销核心模块。

本模块覆盖六个修复点：

1. 抵扣按门槛校验   :func:`cpn_threshold`
2. 领取按每人限领   :func:`cpn_per_user_limit`
3. 兑换按原路退回   :func:`cpn_refund_restore`
4. 券码按去空格     :func:`cpn_trim_code`
5. 有效期按时区边界 :func:`cpn_timezone_edge`
6. 状态按原子扣减   :func:`cpn_atomic_use`

其余函数提供加载、构建、渲染、校验、指标、审计、兜底、确定性与回放能力。
所有入口都容忍不完整输入：缺省时使用安全的默认值，不会返回 ``None``。
"""

from __future__ import annotations

import copy
import hashlib
import json
import re
import threading
from collections.abc import Iterable, Mapping, MutableMapping
from datetime import date, datetime, time, timedelta, timezone
from decimal import Decimal, InvalidOperation
from pathlib import Path
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError

DEFAULT_TIMEZONE = "Asia/Shanghai"

_DEFAULT_COUPON = {
    "coupon_id": "unknown",
    "code": "",
    "title": "优惠券",
    "type": "threshold",
    "threshold": 0,
    "discount": 0,
    "per_user_limit": 1,
    "store_id": None,
    "stock": None,
    "valid_from": None,
    "valid_to": None,
    "timezone": DEFAULT_TIMEZONE,
    "status": "unused",
    "version": 0,
    "user_id": None,
    "order_id": None,
}

# 券、订单、领取记录里常见的同义字段。
_ALIASES = {
    "coupon_id": ("coupon_id", "cpn_id", "coupon_code_id", "id"),
    "code": ("code", "coupon_code", "voucher_code", "券码"),
    "title": ("title", "name", "name_zh"),
    "type": ("type", "kind"),
    "threshold": ("threshold", "min_spend", "min_amount", "min_order_amount"),
    "discount": ("discount", "amount_off", "face_value", "value", "面额"),
    "per_user_limit": ("per_user_limit", "user_limit", "max_per_user", "limit_per_user"),
    "store_id": ("store_id", "shop_id", "merchant_id"),
    "stock": ("stock", "remaining", "total_stock", "inventory"),
    "status": ("status", "state"),
}

_ORDER_KEYS = ("amount", "subtotal", "total", "order_amount", "payable", "items")
_COUPON_KEYS = (
    "threshold", "min_spend", "min_amount", "discount", "amount_off",
    "coupon_id", "cpn_id", "per_user_limit", "face_value", "valid_from",
    "valid_to", "coupon_code",
)

# 这些状态的领取记录不占用每人限领额度。
_RELEASED_STATUSES = {"revoked", "cancelled", "canceled", "void", "invalid", "作废"}

# 核销是一个“检查 + 扣减”的复合操作，必须在同一把锁内完成。
_STATE_LOCK = threading.RLock()

_CODE_SPACE_RE = re.compile(r"^\s+|\s+$")
_DATE_ONLY_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")


# ---------------------------------------------------------------------------
# 内部工具
# ---------------------------------------------------------------------------


def _to_decimal(value, default=None):
    """把金额/门槛转换为 Decimal，无法解析时回退到 default。"""

    if value is None:
        return default
    if isinstance(value, Decimal):
        return value
    if isinstance(value, bool):
        return default
    try:
        text = str(value).strip()
        text = text.replace(",", "").replace("，", "")
        for symbol in ("¥", "￥", "元", "RMB", "rmb"):
            text = text.replace(symbol, "")
        return Decimal(text)
    except (InvalidOperation, ValueError, TypeError):
        return default


def _to_int(value, default=0):
    if value is None or isinstance(value, bool):
        return default
    try:
        return int(Decimal(str(value).strip()))
    except (InvalidOperation, ValueError, TypeError):
        return default


def _num(value):
    """把 Decimal 转成 JSON 友好的 int/float。"""

    if value is None:
        return None
    if isinstance(value, Decimal):
        if value == value.to_integral_value():
            return int(value)
        return float(value)
    return value


def _jsonable(value):
    if isinstance(value, Decimal):
        return _num(value)
    if isinstance(value, (datetime, date, time)):
        return value.isoformat()
    if isinstance(value, Path):
        return str(value)
    if isinstance(value, Mapping):
        return {str(k): _jsonable(v) for k, v in value.items()}
    if isinstance(value, (list, tuple, set)):
        return [_jsonable(v) for v in value]
    return value


def _tzinfo(name):
    try:
        return ZoneInfo(str(name or DEFAULT_TIMEZONE))
    except (ZoneInfoNotFoundError, ValueError, TypeError):
        return ZoneInfo(DEFAULT_TIMEZONE)


def _as_datetime(value, tz, *, end_of_day=False):
    """把字符串/datetime/date/epoch 统一成带时区的 datetime。

    朴素时间按券所属时区解释，而不是按 UTC，这是零点边界修复的关键。
    """

    if value is None:
        return None
    if isinstance(value, datetime):
        dt = value
    elif isinstance(value, date):
        # 日期形式表示“该日全天有效”，到期边界是次日零点（开区间）。
        boundary = (
            datetime.combine(value, time.min) + timedelta(days=1)
            if end_of_day
            else datetime.combine(value, time.min)
        )
        dt = boundary
    elif isinstance(value, (int, float)) and not isinstance(value, bool):
        dt = datetime.fromtimestamp(float(value), tz=tz)
    else:
        text = str(value).strip()
        if not text:
            return None
        normalized = text.replace("/", "-")
        if _DATE_ONLY_RE.match(normalized):
            parsed_date = date.fromisoformat(normalized)
            dt = datetime.combine(
                parsed_date, time.min
            ) + (timedelta(days=1) if end_of_day else timedelta())
        else:
            iso = text
            if iso.endswith("Z"):
                iso = iso[:-1] + "+00:00"
            try:
                dt = datetime.fromisoformat(iso)
            except ValueError:
                return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=tz)
    else:
        dt = dt.astimezone(tz)
    return dt


def _coupon_from(value=None):
    """把任意输入规范成券字典。标量输入按券 ID / 券码处理。"""

    coupon = dict(_DEFAULT_COUPON)
    if isinstance(value, Mapping):
        source = dict(value)
        nested = source.get("coupon")
        if isinstance(nested, Mapping):
            merged = dict(nested)
            merged.update({k: v for k, v in source.items() if k != "coupon"})
            source = merged

        # 先原样搬运所有非空字段（含 valid_to、order_id、used_at 等业务键），
        # 再按别名归一化规范字段。
        for key, val in source.items():
            if val is not None:
                coupon[key] = val
        for field, names in _ALIASES.items():
            for name in names:
                if name in source and source[name] is not None:
                    coupon[field] = source[name]
                    break
    elif value is not None:
        coupon["coupon_id"] = str(value)
        coupon["code"] = str(value)

    # 规范状态与计数。
    if isinstance(coupon.get("status"), str):
        coupon["status"] = coupon["status"].strip().lower()
    coupon["version"] = _to_int(coupon.get("version"), 0)
    return coupon


def _looks_like_order(value):
    return isinstance(value, Mapping) and any(k in value for k in _ORDER_KEYS)


def _looks_like_coupon(value):
    return isinstance(value, Mapping) and any(k in value for k in _COUPON_KEYS)


def _resolve_coupon_order(first, second):
    """允许 (券, 订单) 或 (订单, 券) 两种调用顺序。"""

    if _looks_like_order(first) and not _looks_like_coupon(first) and _looks_like_coupon(second):
        return second, first
    return first, second


def _order_amount(order):
    """返回 (金额 Decimal, 是否提供了订单)。"""

    if order is None:
        return Decimal(0), False
    if isinstance(order, Mapping):
        for key in ("amount", "subtotal", "total", "order_amount"):
            if key in order and order[key] is not None:
                return _to_decimal(order[key], Decimal(0)) or Decimal(0), True
        items = order.get("items")
        if isinstance(items, Iterable) and not isinstance(items, (str, bytes, Mapping)):
            total = Decimal(0)
            for item in items:
                if not isinstance(item, Mapping):
                    continue
                price = _to_decimal(
                    item.get("price", item.get("amount", item.get("unit_price"))),
                    Decimal(0),
                ) or Decimal(0)
                qty = _to_decimal(item.get("quantity", item.get("qty", 1)), Decimal(1)) or Decimal(1)
                total += price * qty
            return total, True
        return Decimal(0), True
    return _to_decimal(order, Decimal(0)) or Decimal(0), True


def _record_user(record):
    return record.get("user_id", record.get("uid", record.get("buyer_id")))


def _record_coupon(record):
    return record.get(
        "coupon_id", record.get("cpn_id", record.get("coupon_code", record.get("id")))
    )


def _record_status(record):
    status = record.get("status", record.get("state", "unused"))
    return status.strip().lower() if isinstance(status, str) else status


def _extract_records(value):
    """从事件流/列表/计数表中取出领取记录列表。"""

    if value is None or isinstance(value, (str, bytes)):
        return []
    if isinstance(value, Mapping):
        nested = value.get("claims") or value.get("records") or value.get("history")
        if nested is not None:
            return _extract_records(nested)
        if "status" in value or "used_at" in value:
            return [value]
        return []
    if isinstance(value, Iterable):
        return [item for item in value if isinstance(item, Mapping)]
    return []


def _count_from_map(counts, user_id, coupon_id):
    if not isinstance(counts, Mapping):
        return 0
    if user_id is not None and user_id in counts:
        entry = counts[user_id]
        if isinstance(entry, Mapping):
            if coupon_id is not None:
                return max(_to_int(entry.get(coupon_id), 0), 0)
            return max(sum(_to_int(v, 0) for v in entry.values()), 0)
        return max(_to_int(entry, 0), 0)
    if (user_id, coupon_id) in counts:
        return max(_to_int(counts[(user_id, coupon_id)], 0), 0)
    if coupon_id is not None and coupon_id in counts and user_id is None:
        entry = counts[coupon_id]
        if isinstance(entry, Mapping):
            return max(sum(_to_int(v, 0) for v in entry.values()), 0)
        return max(_to_int(entry, 0), 0)
    return 0


def _iso(dt):
    return dt.isoformat() if isinstance(dt, datetime) else None


# ---------------------------------------------------------------------------
# 1. 抵扣按门槛校验
# ---------------------------------------------------------------------------


def cpn_threshold(coupon=None, order=None, **kwargs):
    """按订单金额校验满减门槛并计算本次实际抵扣。

    未达到 ``threshold`` 时不产生任何抵扣（修复“券没有抵扣/无门槛乱抵扣”）。
    抵扣金额不会超过订单金额，也不会为负。
    """

    if order is None and kwargs.get("amount") is not None:
        order = kwargs["amount"]
    coupon, order = _resolve_coupon_order(coupon, order)
    coupon = _coupon_from(coupon)

    amount, has_order = _order_amount(order)
    threshold = _to_decimal(coupon.get("threshold"), Decimal(0)) or Decimal(0)
    face_value = _to_decimal(coupon.get("discount"), Decimal(0)) or Decimal(0)
    if threshold < 0:
        threshold = Decimal(0)
    if face_value < 0:
        face_value = Decimal(0)

    threshold_met = has_order and amount >= threshold
    applicable = threshold_met and face_value > 0
    actual = min(face_value, amount) if applicable else Decimal(0)
    payable = max(amount - actual, Decimal(0))

    if not has_order:
        reason = "no_order"
    elif not threshold_met:
        reason = "below_threshold"
    elif face_value <= 0:
        reason = "no_discount"
    else:
        reason = "ok"

    return {
        "ok": applicable,
        "applicable": applicable,
        "reason": reason,
        "coupon_id": coupon.get("coupon_id"),
        "type": coupon.get("type"),
        "threshold": _num(threshold),
        "order_amount": _num(amount),
        "face_value": _num(face_value),
        "discount": _num(actual),
        "payable": _num(payable),
        "threshold_met": threshold_met,
    }


# ---------------------------------------------------------------------------
# 2. 领取按每人限领
# ---------------------------------------------------------------------------


def cpn_per_user_limit(claims=None, user_id=None, coupon_id=None, limit=None, **kwargs):
    """校验同一用户对同一券的领取次数是否触碰每人限领。

    ``claims`` 可以是领取记录列表、``{"claims": [...]}`` 配置、
    ``{"counts": {user: n}}`` 计数表，或单个领取记录。
    """

    records = []
    counts_map = None
    if isinstance(claims, Mapping):
        config = dict(claims)
        records = _extract_records(config)
        counts_map = config.get("counts", config.get("usage"))
        user_id = config.get("user_id", user_id)
        coupon_id = config.get("coupon_id", config.get("cpn_id", coupon_id))
        limit = config.get(
            "per_user_limit", config.get("user_limit", config.get("limit", limit))
        )
    elif isinstance(claims, (list, tuple)):
        records = [item for item in claims if isinstance(item, Mapping)]
    elif isinstance(claims, int) and not isinstance(claims, bool):
        counts_map = {user_id: max(claims, 0)}

    user_id = kwargs.get("user_id", user_id)
    coupon_id = kwargs.get("coupon_id", kwargs.get("cpn_id", coupon_id))
    limit = kwargs.get("per_user_limit", kwargs.get("limit", limit))
    limit = max(_to_int(limit, 1), 0)

    if counts_map is not None:
        count = _count_from_map(counts_map, user_id, coupon_id)
    else:
        count = 0
        for record in records:
            if _record_status(record) in _RELEASED_STATUSES:
                continue
            if user_id is not None and _record_user(record) not in (None, user_id):
                continue
            if coupon_id is not None and _record_coupon(record) not in (None, coupon_id):
                continue
            count += 1

    requested = max(_to_int(kwargs.get("quantity", kwargs.get("requested", 1)), 1), 1)
    remaining = max(limit - count, 0)
    allowed = count + requested <= limit
    return {
        "ok": allowed,
        "allowed": allowed,
        "count": count,
        "limit": limit,
        "remaining": remaining,
        "requested": requested,
        "user_id": user_id,
        "coupon_id": coupon_id,
        "reason": "within_limit" if allowed else "limit_reached",
    }


# ---------------------------------------------------------------------------
# 3. 兑换按原路退回
# ---------------------------------------------------------------------------


def cpn_refund_restore(coupon=None, order=None, **kwargs):
    """订单退款时把已核销的券原路退回（恢复为未使用）。

    只允许从已使用状态退回；退款订单与核销订单不一致时拒绝退回。
    """

    coupon = _coupon_from(coupon)
    refund_order = kwargs.get("order_id")
    if order is not None:
        if isinstance(order, Mapping):
            refund_order = order.get("order_id", order.get("id", refund_order))
        else:
            refund_order = order

    with _STATE_LOCK:
        previous = coupon.get("status")
        used = previous in {"used", "redeemed", "consumed", "核销", "已使用"}
        used_order = kwargs.get("used_order_id", coupon.get("order_id"))

        if not used:
            return {
                "ok": False,
                "restored": False,
                "reason": "not_used",
                "status": previous,
                "previous_status": previous,
                "coupon": coupon,
            }
        if refund_order is not None and used_order is not None and str(refund_order) != str(used_order):
            return {
                "ok": False,
                "restored": False,
                "reason": "order_mismatch",
                "status": previous,
                "previous_status": previous,
                "coupon": coupon,
            }

        restored = copy.deepcopy(coupon)
        restored["status"] = "unused"
        restored["order_id"] = None
        restored["used_at"] = None
        restored["refunded_at"] = _iso(
            _as_datetime(kwargs.get("now"), _tzinfo(coupon.get("timezone"))) or datetime.now(
                _tzinfo(coupon.get("timezone"))
            )
        )
        restored["version"] = _to_int(coupon.get("version"), 0) + 1
        try:
            if isinstance(coupon, MutableMapping):
                coupon.update(restored)
                restored = coupon
        except Exception:  # pragma: no cover - 只读映射保持副本
            pass

        return {
            "ok": True,
            "restored": True,
            "reason": "refund_restored",
            "status": "unused",
            "previous_status": previous,
            "order_id": used_order,
            "refund_order_id": refund_order,
            "coupon": restored,
            "version": restored.get("version"),
        }


# ---------------------------------------------------------------------------
# 4. 券码按去空格
# ---------------------------------------------------------------------------


def cpn_trim_code(code=None, **kwargs):
    """券码去掉前后空白后参与匹配，不改变大小写与内部字符。"""

    if isinstance(code, Mapping):
        code = code.get("code", code.get("coupon_code", ""))
    if code is None:
        code = kwargs.get("coupon_code", kwargs.get("code", ""))
    text = "" if code is None else str(code)
    return text.strip()


# ---------------------------------------------------------------------------
# 5. 有效期按时区边界
# ---------------------------------------------------------------------------


def cpn_timezone_edge(valid_from=None, valid_to=None, now=None, timezone=None, **kwargs):
    """在券所属时区内判断有效期。

    - 朴素时间按券时区解释，不与 UTC 直接比较；
    - 仅日期形式的 ``valid_to`` 表示“该日全天有效”，到次日零点才失效；
    - 具体时刻形式的 ``valid_to`` 为开区间：``now < valid_to`` 时有效。
    """

    if isinstance(valid_from, Mapping):
        coupon = _coupon_from(valid_from)
        # 兼容 cpn_timezone_edge(coupon, now) 的调用方式。
        if valid_to is not None and now is None:
            now = valid_to
        valid_to = coupon.get("valid_to")
        valid_from = coupon.get("valid_from")
        timezone = coupon.get("timezone", timezone)

    timezone = kwargs.get("tz", timezone) or DEFAULT_TIMEZONE
    tz = _tzinfo(timezone)

    start = _as_datetime(valid_from, tz)
    end = _as_datetime(valid_to, tz, end_of_day=True)
    current = _as_datetime(now, tz) or datetime.now(tz)

    if start is not None and end is not None and start >= end:
        return {
            "ok": False,
            "valid": False,
            "reason": "invalid_window",
            "timezone": str(timezone),
            "valid_from": _iso(start),
            "valid_to": _iso(end),
            "now": _iso(current),
            "expires_at": _iso(end),
        }

    if start is not None and current < start:
        valid, reason = False, "not_started"
    elif end is not None and current >= end:
        valid, reason = False, "expired"
    else:
        valid, reason = True, "active"

    return {
        "ok": valid,
        "valid": valid,
        "reason": reason,
        "timezone": str(timezone),
        "valid_from": _iso(start),
        "valid_to": _iso(end),
        "now": _iso(current),
        "expires_at": _iso(end),
        "boundary": "valid_to_exclusive",
    }


# ---------------------------------------------------------------------------
# 6. 状态按原子扣减
# ---------------------------------------------------------------------------


def cpn_atomic_use(coupon=None, **kwargs):
    """以“检查状态 + 扣减库存 + 置为已使用”的原子操作核销券。

    并发调用共享同一个券字典时，只有第一次能成功；其余调用会看到
    ``status=used`` 而被拒绝。可选 ``expected_version`` 做乐观锁校验。
    """

    expected_status = kwargs.get("expected_status", "unused")
    expected_version = kwargs.get("expected_version")
    order_id = kwargs.get("order_id")
    now = kwargs.get("now")

    if isinstance(coupon, Mapping):
        expected_version = coupon.get("expected_version", expected_version)
        order_id = coupon.get("order_id", order_id)

    with _STATE_LOCK:
        state = _coupon_from(coupon)
        status = state.get("status")
        version = _to_int(state.get("version"), 0)

        if status != expected_status:
            return {
                "ok": False,
                "used": False,
                "reason": "status_conflict",
                "status": status,
                "expected_status": expected_status,
                "version": version,
                "order_id": state.get("order_id"),
            }
        if expected_version is not None and _to_int(expected_version, version) != version:
            return {
                "ok": False,
                "used": False,
                "reason": "version_conflict",
                "status": status,
                "expected_status": expected_version,
                "version": version,
                "order_id": state.get("order_id"),
            }

        stock = _to_decimal(state.get("stock"), None)
        if stock is not None and stock <= 0:
            return {
                "ok": False,
                "used": False,
                "reason": "out_of_stock",
                "status": status,
                "version": version,
                "stock": _num(stock),
                "order_id": state.get("order_id"),
            }

        used = copy.deepcopy(state)
        used["status"] = "used"
        used["version"] = version + 1
        if order_id is not None:
            used["order_id"] = order_id
        used["used_at"] = _iso(_as_datetime(now, _tzinfo(state.get("timezone"))) or datetime.now(
            _tzinfo(state.get("timezone"))
        ))
        if stock is not None:
            used["stock"] = _num(stock - 1)

        try:
            if isinstance(coupon, MutableMapping):
                coupon.update(used)
                used = coupon
        except Exception:  # pragma: no cover - 只读映射保持副本
            pass

        return {
            "ok": True,
            "used": True,
            "reason": "ok",
            "status": "used",
            "previous_status": status,
            "version": used.get("version"),
            "stock": used.get("stock"),
            "order_id": used.get("order_id"),
            "coupon": used,
        }


# ---------------------------------------------------------------------------
# 通用能力
# ---------------------------------------------------------------------------


def load_coupon(payload=None, **kwargs):
    """从字典、JSON 字符串、JSON 文件或券 ID 加载券。"""

    value = payload
    if isinstance(payload, (bytes, bytearray)):
        try:
            value = payload.decode("utf-8")
        except UnicodeDecodeError:
            value = None
    if isinstance(value, str):
        text = value.strip()
        if text.startswith("{") or text.startswith("["):
            try:
                value = json.loads(text)
            except json.JSONDecodeError:
                value = text
        else:
            try:
                candidate = Path(text)
                value = json.loads(candidate.read_text(encoding="utf-8")) if candidate.is_file() else text
            except (OSError, ValueError, json.JSONDecodeError):
                value = text
    coupon = _coupon_from(value)
    coupon.update({k: v for k, v in kwargs.items() if v is not None})
    return coupon


def build_coupon(coupon=None, **fields):
    """构建并校验一张券，返回带 ``ok`` / ``errors`` 的规范字典。"""

    if isinstance(coupon, Mapping):
        source = dict(coupon)
        source.update(fields)
    elif coupon is not None:
        source = {"coupon_id": str(coupon), "code": str(coupon), **fields}
    else:
        source = dict(fields)

    built = _coupon_from(source)
    errors = []

    threshold = _to_decimal(built.get("threshold"), Decimal(0)) or Decimal(0)
    discount = _to_decimal(built.get("discount"), Decimal(0)) or Decimal(0)
    if threshold < 0:
        errors.append("negative_threshold")
    if discount < 0:
        errors.append("negative_discount")
    if discount > threshold and threshold > 0:
        errors.append("discount_above_threshold")

    limit = _to_int(built.get("per_user_limit"), 1)
    if limit < 0:
        errors.append("negative_per_user_limit")
        limit = 0
    built["per_user_limit"] = limit

    built["code"] = cpn_trim_code(built.get("code"))
    tz = _tzinfo(built.get("timezone"))
    start = _as_datetime(built.get("valid_from"), tz)
    end = _as_datetime(built.get("valid_to"), tz, end_of_day=True)
    if start is not None and end is not None and start >= end:
        errors.append("invalid_validity_window")

    stock = _to_decimal(built.get("stock"), None)
    if stock is not None and stock < 0:
        errors.append("negative_stock")
        built["stock"] = 0

    built["ok"] = not errors
    built["errors"] = errors
    return built


def render_coupon(coupon=None, **kwargs):
    """渲染一条可读的券信息，缺省字段也能安全展示。"""

    coupon = _coupon_from(coupon)
    coupon.update({k: v for k, v in kwargs.items() if v is not None})

    threshold = _to_decimal(coupon.get("threshold"), Decimal(0)) or Decimal(0)
    discount = _to_decimal(coupon.get("discount"), Decimal(0)) or Decimal(0)
    if coupon.get("type") in {"percent", "percentage", "discount"}:
        value = f"折扣 { _num(discount) }"
    else:
        value = f"满 {_num(threshold)} 减 {_num(discount)}"

    code = cpn_trim_code(coupon.get("code")) or "-"
    coupon_id = coupon.get("coupon_id") or "-"
    status = coupon.get("status") or "unused"
    return (
        f"优惠券[{coupon_id}] {coupon.get('title')}：{value}；"
        f"券码 {code}；有效期 {coupon.get('valid_from') or '-'} ~ "
        f"{coupon.get('valid_to') or '-'}（{coupon.get('timezone')}）；"
        f"状态 {status}"
    )


def validate_coupon(coupon=None, order=None, claims=None, now=None, **kwargs):
    """聚合校验：状态、时区有效期、门槛、限领、券码格式。"""

    coupon, order = _resolve_coupon_order(coupon, order)
    coupon = _coupon_from(coupon)
    errors = []
    warnings = []

    status = coupon.get("status", "unused")
    if status != "unused":
        errors.append({"code": f"status_{status}", "message": f"券状态不可用：{status}"})

    window = cpn_timezone_edge(coupon, now=now)
    if not window["valid"]:
        errors.append({"code": window["reason"], "message": "券不在有效期内"})

    raw_code = "" if coupon.get("code") is None else str(coupon["code"])
    trimmed = cpn_trim_code(raw_code)
    if raw_code != trimmed:
        warnings.append({"code": "code_trimmed", "message": "券码前后空白已去除"})
    coupon["code"] = trimmed

    discount = Decimal(0)
    if order is not None:
        threshold_result = cpn_threshold(coupon, order)
        if not threshold_result["applicable"]:
            errors.append({
                "code": "threshold_not_met",
                "message": "订单金额未达到满减门槛",
            })
        discount = _to_decimal(threshold_result["discount"], Decimal(0)) or Decimal(0)

    if claims is not None:
        limit_result = cpn_per_user_limit(
            claims,
            user_id=kwargs.get("user_id", coupon.get("user_id")),
            coupon_id=kwargs.get("coupon_id", coupon.get("coupon_id")),
            limit=coupon.get("per_user_limit"),
        )
        if not limit_result["allowed"]:
            errors.append({"code": "per_user_limit_reached", "message": "已达到每人限领数量"})

    return {
        "ok": not errors,
        "valid": not errors,
        "errors": errors,
        "error_codes": [item["code"] for item in errors],
        "warnings": warnings,
        "coupon": coupon,
        "window": window,
        "discount": _num(discount),
        "payable": _num(
            max(
                (_order_amount(order)[0] if order is not None else Decimal(0)) - discount,
                Decimal(0),
            )
        ),
    }


def metrics_coupon(events=None, **kwargs):
    """统计领取、核销、退回、过期等事件数量与抵扣金额。"""

    if isinstance(events, Mapping):
        nested = events.get("events") or events.get("records")
        events = nested if nested is not None else [events]
    records = _extract_records(events)
    if isinstance(events, Iterable) and not isinstance(events, (str, bytes, Mapping)):
        records = [item for item in events if isinstance(item, Mapping)]

    by_type = {}
    by_status = {}
    discount_total = Decimal(0)
    users = set()
    coupons = set()

    for record in records:
        status = _record_status(record) or "unknown"
        event_type = record.get("type", record.get("event", record.get("action")))
        event_type = str(event_type).strip().lower() if event_type is not None else status
        by_type[event_type] = by_type.get(event_type, 0) + 1
        by_status[status] = by_status.get(status, 0) + 1

        user = _record_user(record)
        if user is not None:
            users.add(str(user))
        coupon = _record_coupon(record)
        if coupon is not None:
            coupons.add(str(coupon))

        value = record.get("discount", record.get("actual_discount"))
        if value is not None:
            discount_total += _to_decimal(value, Decimal(0)) or Decimal(0)

    return {
        "ok": True,
        "total": len(records),
        "by_type": dict(sorted(by_type.items())),
        "by_status": dict(sorted(by_status.items())),
        "discount_total": _num(discount_total),
        "unique_users": len(users),
        "unique_coupons": len(coupons),
    }


def audit_coupon(events=None, **kwargs):
    """审计事件流中的异常：重复核销、退款未退回、超限领取、门槛击穿等。"""

    if isinstance(events, Mapping):
        nested = events.get("events") or events.get("records")
        events = nested if nested is not None else [events]
    records = events if isinstance(events, Iterable) and not isinstance(events, (str, bytes, Mapping)) else []
    records = [item for item in records if isinstance(item, Mapping)]

    findings = []
    use_counts = {}
    claims = {}

    for index, record in enumerate(records):
        status = _record_status(record) or "unknown"
        event_type = record.get("type", record.get("event", record.get("action")))
        event_type = str(event_type).strip().lower() if event_type is not None else status
        instance = (
            record.get("coupon_instance_id", record.get("instance_id"))
            or _record_coupon(record)
            or record.get("event_id")
            or f"event-{index}"
        )

        code = record.get("code", record.get("coupon_code"))
        if isinstance(code, str) and code != cpn_trim_code(code):
            findings.append({"code": "code_not_trimmed", "detail": str(instance)})

        if event_type in {"use", "used", "redeem", "redeemed", "consume"}:
            use_counts[instance] = use_counts.get(instance, 0) + 1
            if use_counts[instance] > 1:
                findings.append({"code": "double_spend", "detail": str(instance)})

            discount = _to_decimal(record.get("discount", record.get("actual_discount")), Decimal(0)) or Decimal(0)
            amount = _to_decimal(record.get("order_amount", record.get("amount")), Decimal(0)) or Decimal(0)
            threshold = _to_decimal(record.get("threshold"), Decimal(0)) or Decimal(0)
            if discount > 0 and amount < threshold:
                findings.append({"code": "threshold_violation", "detail": str(instance)})

        if event_type in {"claim", "claimed", "receive"}:
            key = (str(_record_user(record)), str(_record_coupon(record)))
            claims[key] = claims.get(key, 0) + 1
            limit = _to_int(record.get("per_user_limit", record.get("user_limit")), None)
            if limit is not None and claims[key] > limit:
                findings.append({"code": "per_user_limit_exceeded", "detail": f"{key[0]}:{key[1]}"})

        if event_type in {"refund", "refunded"} and record.get("restored") is False:
            findings.append({"code": "refund_without_restore", "detail": str(instance)})

    findings.sort(key=lambda item: (item["code"], item["detail"]))
    unique = []
    for item in findings:
        if item not in unique:
            unique.append(item)
    return {
        "ok": not unique,
        "findings": unique,
        "count": len(unique),
        "finding_codes": sorted({item["code"] for item in unique}),
    }


def fallback_coupon(coupon=None, **kwargs):
    """输入不可用时的兜底券：永不出错，尽量保留可用字段。"""

    errors = []
    try:
        result = _coupon_from(coupon)
    except Exception:  # pragma: no cover - 防御异常输入
        result = dict(_DEFAULT_COUPON)
        errors.append("unparseable_input")
    result.update({k: v for k, v in kwargs.items() if v is not None})

    threshold = _to_decimal(result.get("threshold"), Decimal(0)) or Decimal(0)
    if threshold < 0:
        errors.append("negative_threshold")
        result["threshold"] = 0
    discount = _to_decimal(result.get("discount"), Decimal(0)) or Decimal(0)
    if discount < 0:
        errors.append("negative_discount")
        result["discount"] = 0

    limit = _to_int(result.get("per_user_limit"), 1)
    if limit < 0:
        errors.append("negative_per_user_limit")
        limit = 1
    result["per_user_limit"] = max(limit, 0)

    result["code"] = cpn_trim_code(result.get("code"))
    if result.get("status") not in {"unused", "used", "expired"}:
        errors.append("invalid_status")
        result["status"] = "unused"

    result["ok"] = True
    result["fallback_used"] = bool(errors or coupon is None)
    result["errors"] = errors
    return result


def determinism_coupon(coupon=None, **kwargs):
    """生成与调用次数无关的稳定指纹，用于幂等/对账。"""

    coupon = _coupon_from(coupon)
    coupon.update({k: v for k, v in kwargs.items() if v is not None})
    canonical = json.dumps(
        _jsonable(coupon), sort_keys=True, ensure_ascii=False, separators=(",", ":")
    )
    fingerprint = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return {
        "ok": True,
        "fingerprint": fingerprint,
        "canonical": canonical,
        "coupon": coupon,
    }


def replay_coupon(events=None, **kwargs):
    """按事件顺序重放领取/核销/退回/过期，得到最终状态。

    同一 ``event_id`` 重复投递会被幂等跳过；核销在重放中同样只允许一次。
    """

    if isinstance(events, Mapping):
        nested = events.get("events") or events.get("records")
        events = nested if nested is not None else [events]
    records = events if isinstance(events, Iterable) and not isinstance(events, (str, bytes, Mapping)) else []
    records = [item for item in records if isinstance(item, Mapping)]

    states = {}
    seen = set()
    rejected = []
    applied = 0
    skipped = 0
    claim_counts = {}

    def instance_of(record, index):
        return (
            record.get("coupon_instance_id")
            or record.get("instance_id")
            or _record_coupon(record)
            or record.get("event_id")
            or f"event-{index}"
        )

    for index, record in enumerate(records):
        event_id = record.get("event_id")
        if event_id is not None and event_id in seen:
            skipped += 1
            continue
        if event_id is not None:
            seen.add(event_id)

        event_type = record.get("type", record.get("event", record.get("action")))
        event_type = str(event_type).strip().lower() if event_type is not None else _record_status(record)
        instance = instance_of(record, index)

        if event_type in {"claim", "claimed", "receive"}:
            user = _record_user(record)
            coupon_id = _record_coupon(record)
            key = (str(user), str(coupon_id))
            limit = _to_int(
                record.get("per_user_limit", kwargs.get("per_user_limit", 1)), 1
            )
            if claim_counts.get(key, 0) + 1 > limit:
                rejected.append({"index": index, "event_id": event_id, "reason": "limit_reached"})
                continue
            claim_counts[key] = claim_counts.get(key, 0) + 1
            state = _coupon_from(record)
            state.update(
                {
                    "coupon_id": coupon_id or instance,
                    "user_id": user,
                    "status": "unused",
                    "version": 0,
                }
            )
            states[instance] = state
            applied += 1
        elif event_type in {"use", "used", "redeem", "redeemed", "consume"}:
            state = states.get(instance)
            if state is None:
                rejected.append({"index": index, "event_id": event_id, "reason": "unknown_coupon"})
                continue
            if state.get("status") != "unused":
                rejected.append({"index": index, "event_id": event_id, "reason": "status_conflict"})
                continue
            state["status"] = "used"
            state["version"] = _to_int(state.get("version"), 0) + 1
            state["order_id"] = record.get("order_id")
            applied += 1
        elif event_type in {"refund", "refunded", "restore", "restored"}:
            state = states.get(instance)
            if state is None:
                rejected.append({"index": index, "event_id": event_id, "reason": "unknown_coupon"})
                continue
            if state.get("status") != "used":
                rejected.append({"index": index, "event_id": event_id, "reason": "not_used"})
                continue
            state["status"] = "unused"
            state["order_id"] = None
            state["version"] = _to_int(state.get("version"), 0) + 1
            applied += 1
        elif event_type in {"expire", "expired"}:
            state = states.get(instance)
            if state is None:
                rejected.append({"index": index, "event_id": event_id, "reason": "unknown_coupon"})
                continue
            if state.get("status") != "unused":
                rejected.append({"index": index, "event_id": event_id, "reason": "status_conflict"})
                continue
            state["status"] = "expired"
            applied += 1
        else:
            rejected.append({"index": index, "event_id": event_id, "reason": "unknown_event"})

    final = {}
    for key, state in states.items():
        final[key] = {
            "coupon_id": state.get("coupon_id"),
            "user_id": state.get("user_id"),
            "status": state.get("status"),
            "version": _to_int(state.get("version"), 0),
            "order_id": state.get("order_id"),
        }

    return {
        "ok": not rejected,
        "states": final,
        "applied": applied,
        "skipped": skipped,
        "rejected": rejected,
        "event_count": len(records),
    }
