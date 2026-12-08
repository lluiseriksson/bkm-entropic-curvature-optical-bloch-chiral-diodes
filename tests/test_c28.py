import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def test_zero_float_suite_and_certificate():
    script = os.path.join(ROOT, "verify", "verify_zero_float.py")
    res = subprocess.run([sys.executable, script], capture_output=True, text=True, check=True)
    assert "ALL 6/6 ZERO-FLOAT Q(i) SUITES PASSED!" in res.stdout
    assert "ZERO_FLOAT_AST_CLEAN" in res.stdout
    cert_path = os.path.join(ROOT, "verify", "c28_exact_certificate.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    assert cert["arr_id"] == "ARR-2026-P957TBVHQ8QGJRH3"
    assert cert["suite6_ast_audit"]["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert cert["suite3_global_vs_local_separation_exact_Q"]["strict_local_vs_global_separation_certified"] is True
    assert cert["suite5_direct_24x24_positive_curvature_R6_diode"]["tau_1"]["direct_24x24_R_exact"] == 6
    assert cert["suite5_direct_24x24_positive_curvature_R6_diode"]["tau_2"]["direct_24x24_R_exact"] == 6
