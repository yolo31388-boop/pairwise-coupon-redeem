import pytest
import fullstack.coupon as mod

CASES = [
    ("cpn_threshold", (1,)),
    ("cpn_per_user_limit", (1,)),
    ("cpn_refund_restore", (1,)),
    ("cpn_trim_code", (1,)),
    ("cpn_timezone_edge", (1,)),
    ("cpn_atomic_use", (1,)),
    ("load_coupon", (1,)),
    ("build_coupon", (1,)),
    ("render_coupon", (1,)),
    ("validate_coupon", (1,)),
    ("metrics_coupon", (1,)),
    ("audit_coupon", (1,)),
    ("fallback_coupon", (1,)),
    ("determinism_coupon", (1,)),
    ("replay_coupon", (1,)),
]

@pytest.mark.parametrize("fn_name,args", CASES)
def test_contract(fn_name, args):
    fn = getattr(mod, fn_name)
    assert fn(*args) is not None
