#!/usr/bin/env python3
"""
reproduce_numerics.py — Reproduces every floating-point benchmark and table entry
reported in ARR-2026-P957TBVHQ8QGJRH3 (Cycle 28: Tables 1-2 & Figures 1-2).
All exact theorems/witnesses are independently certified in verify/verify_zero_float.py.
"""
import os
import sys
import numpy as np
import scipy.linalg as la

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from generate_figures import ob_bkm_exact, ob_global_ratio, build_tau_qutrit_curve


def reproduce_all():
    print("=== 1. T=0 OPTICAL BLOCH BKM CURVATURE BENCHMARKS (TABLE 1 & FIG. 1a) ===", flush=True)
    for label, gp in [("gp=0", 0.0), ("gp=1/4 (T1=T2)", 0.25), ("gp=1/2", 0.5)]:
        print(f"--- {label} (gd=1, gu=0) ---", flush=True)
        for om in (0.01, 0.25, 0.5, 1.0, 2.0, 5.0, 50.0, 500.0):
            al, kl = ob_bkm_exact(1.0, 0.0, gp, om)
            print(f"  Om={om:6.2f}: alpha_loc={al:+.6f}, kappa_BKM={kl:+.6f}", flush=True)

    # Exact gp=0 plateau-break Om_plat and zero-crossing Om_BKM^*
    lo, hi = 0.25, 0.50
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        _, kl = ob_bkm_exact(1.0, 0.0, 0.0, mid)
        if kl >= 0.5 - 1e-12:
            lo = mid
        else:
            hi = mid
    print(f"T=0, gp=0 exact plateau break: Om_plat = {0.5*(lo+hi):.6f}", flush=True)
    lo, hi = 1.0, 2.0
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        _, kl = ob_bkm_exact(1.0, 0.0, 0.0, mid)
        if kl > 0.0:
            lo = mid
        else:
            hi = mid
    print(f"T=0, gp=0 exact zero crossing: Om_BKM^* = {0.5*(lo+hi):.6f}", flush=True)

    # Finite T=0 T1=T2 dip minimum
    lo, hi = 0.1, 1.0
    for _ in range(50):
        m1 = lo + 0.38196601125 * (hi - lo)
        m2 = hi - 0.38196601125 * (hi - lo)
        if ob_bkm_exact(1.0, 0.0, 0.25, m1)[1] < ob_bkm_exact(1.0, 0.0, 0.25, m2)[1]:
            hi = m2
        else:
            lo = m1
    om_dip = 0.5 * (lo + hi)
    _, k_dip = ob_bkm_exact(1.0, 0.0, 0.25, om_dip)
    print(f"T=0, T1=T2 finite-Om dip minimum: Om_dip = {om_dip:.6f}, kappa_dip = {k_dip:.6f} (< 2/3 = 0.666667)", flush=True)

    print("\n=== 2. FIVE-WAY SEPARATION WITNESS AT T=0, T1=T2 (FIG. 2a) ===", flush=True)
    print(f"Global MLSI large-Om limit 1/(2 ln 2) = {1.0/(2*np.log(2)):.6f}", flush=True)
    for om in (0.5, 1.0, 2.0, 5.0, 10.0):
        al, kl = ob_bkm_exact(1.0, 0.0, 0.25, om)
        kg, aw = ob_global_ratio(1.0, 0.0, 0.25, om, -12.0 / 25.0, 16.0 / 25.0)
        print(f"  Om={om:5.1f}: alpha_loc={al:.5f}, k_loc={kl:+.5f}, k_glob(rho_*)={kg:+.5f}, alpha(rho_*)={aw:.5f}", flush=True)

    print("\n=== 3. DIRECT 24x24 tau-CAUCHY-BOCHNER POSITIVE-CURVATURE R=6 DIODE (TABLE 2 & FIG. 2b) ===", flush=True)
    for tau in (0.5, 1.0, 2.0, 3.0, 5.0, 10.0):
        m0, mc = build_tau_qutrit_curve(tau)
        k0 = la.eigvalsh(m0)[0]
        evc = la.eigvalsh(mc)
        R = evc[-1] / (-evc[0])
        kp = la.eigvalsh(m0 + 2.0 * mc)[0]
        km = la.eigvalsh(m0 - 2.0 * mc)[0]
        print(f"  tau={tau:4.1f}: k0={k0:+.5f}, R={R:.6f}, k(+2H)={kp:+.5f}, k(-2H)={km:+.5f}", flush=True)


if __name__ == "__main__":
    reproduce_all()
