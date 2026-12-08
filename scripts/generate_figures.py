#!/usr/bin/env python3
"""
generate_figures.py — Publication-grade vector figures for Cycle 28
(ARR-2026-P957TBVHQ8QGJRH3). Run on OVH Limburgo (/srv/venv/science/bin/python)
with OPENBLAS_NUM_THREADS=1.
"""
import os
import numpy as np
import scipy.linalg as la
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "DejaVu Sans",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 7.8,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "paper")
os.makedirs(OUT_DIR, exist_ok=True)

sx = np.array([[0, 1], [1, 0]], dtype=complex)
sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
sz = np.array([[1, 0], [0, -1]], dtype=complex)
sp_m = np.array([[0, 0], [1, 0]], dtype=complex)
sm_m = np.array([[0, 1], [0, 0]], dtype=complex)
I2 = np.eye(2, dtype=complex)
paulis = [sx / np.sqrt(2), sy / np.sqrt(2), sz / np.sqrt(2)]


def L_star_OB(rho, gd, gu, gp, Om, Del=0.0):
    H = Om * sx + Del * sz
    res = -1j * (H @ rho - rho @ H)
    for rate, L in ((gd, sm_m), (gu, sp_m), (gp, sz)):
        if rate != 0.0:
            Ld = L.conj().T; LdL = Ld @ L
            res = res + rate * (L @ rho @ Ld - 0.5 * (LdL @ rho + rho @ LdL))
    return res


def bkm_inv_op(sigma, X):
    ev, U = la.eigh(0.5 * (sigma + sigma.conj().T))
    Xt = U.conj().T @ X @ U
    M = np.zeros_like(Xt)
    for i in range(len(ev)):
        for j in range(len(ev)):
            if abs(ev[i] - ev[j]) < 1e-13:
                M[i, j] = 1.0 / ev[i]
            else:
                M[i, j] = (np.log(ev[i]) - np.log(ev[j])) / (ev[i] - ev[j])
    return U @ (M * Xt) @ U.conj().T


def ob_bkm_exact(gd, gu, gp, Om, Del=0.0):
    """Exact local MLSI alpha_loc and local BKM curvature kappa_BKM for Optical Bloch."""
    B4 = [I2 / np.sqrt(2)] + paulis
    M4 = np.array([[np.real(np.trace(B4[i].conj().T @ L_star_OB(B4[j], gd, gu, gp, Om, Del)))
                    for j in range(4)] for i in range(4)])
    r = la.solve(M4[1:, 1:], -M4[1:, 0] / np.sqrt(2))
    sig = 0.5 * I2 + sum(r[k] * paulis[k] for k in range(3))
    L3 = M4[1:, 1:]
    M_bkm = np.array([[np.real(np.trace(paulis[i].conj().T @ bkm_inv_op(sig, paulis[j])))
                       for j in range(3)] for i in range(3)])
    M_bkm = 0.5 * (M_bkm + M_bkm.T)
    evM, UM = la.eigh(M_bkm)
    Ms = UM @ np.diag(np.sqrt(evM)) @ UM.T
    Mis = UM @ np.diag(1.0 / np.sqrt(evM)) @ UM.T
    A = Ms @ (-L3) @ Mis
    HA = 0.5 * (A + A.T)
    KA = 0.5 * (A - A.T)
    evH, UH = la.eigh(HA)
    His = UH @ np.diag(1.0 / np.sqrt(evH)) @ UH.T
    Q = HA @ HA + 0.5 * (HA @ KA - KA @ HA)
    C = His @ (0.5 * (Q + Q.T)) @ His
    evC = la.eigvalsh(0.5 * (C + C.T))
    return float(evH[0]), float(evC[0])


def ob_global_ratio(gd, gu, gp, Om, ry, rz):
    g1 = gd + gu; g2 = 0.5 * g1 + 2 * gp
    D = g1 * g2 + 4 * Om * Om
    sig_z = (gd - gu) * g2 / D
    sig_y = -2 * Om * (gd - gu) / D
    sig = 0.5 * (I2 + sig_y * sy + sig_z * sz)
    rho = 0.5 * (I2 + ry * sy + rz * sz)
    ev_s, U_s = la.eigh(sig); log_sig = U_s @ np.diag(np.log(ev_s)) @ U_s.conj().T
    ev_r, U_r = la.eigh(rho); log_rho = U_r @ np.diag(np.log(ev_r)) @ U_r.conj().T
    Lrho = L_star_OB(rho, gd, gu, gp, Om)
    LLrho = L_star_OB(Lrho, gd, gu, gp, Om)
    I_val = -np.real(np.trace(Lrho @ (log_rho - log_sig)))
    dI_dt = -np.real(np.trace(LLrho @ (log_rho - log_sig)) + np.trace(Lrho @ bkm_inv_op(rho, Lrho)))
    D_val = np.real(np.trace(rho @ (log_rho - log_sig)))
    return float((-dI_dt) / (2.0 * I_val)), float(I_val / (2.0 * D_val))


def build_tau_qutrit_curve(tau):
    H1 = np.diag([1.0, -1.0, 0.0]).astype(complex)
    H2 = np.diag([1.0, 1.0, -2.0]).astype(complex)
    def E(i, j):
        M = np.zeros((3, 3), dtype=complex); M[i, j] = 1.0; return M
    X01 = E(0, 1) + E(1, 0); Y01 = -1j * (E(0, 1) - E(1, 0))
    X12 = E(1, 2) + E(2, 1); Y12 = -1j * (E(1, 2) - E(2, 1))
    X02 = E(0, 2) + E(2, 0); Y02 = -1j * (E(0, 2) - E(2, 0))
    hb = [H1, X01, Y01, X12, Y12, X02, Y02]
    mus = [0.0, -1.0, 1.0, -4.0, 4.0, -5.0, 5.0]
    A = np.array([[1.0 / (1.0 + 1j * tau * (mus[q] - mus[p])) for q in range(7)] for p in range(7)], dtype=complex)
    T = np.zeros((7, 7), dtype=complex); T[0, 0] = 2.0
    for m in range(3):
        p = 1 + 2 * m
        T[p, p] = 1.0; T[p, p + 1] = 1.0; T[p + 1, p] = -1j; T[p + 1, p + 1] = 1j
    Ar = (0.5 * (T @ A @ T.conj().T)).real
    M = Ar.copy(); Lt = np.eye(7); dv = np.zeros(7)
    for k in range(7):
        dv[k] = M[k, k]
        for i in range(k + 1, 7):
            lik = M[i, k] / dv[k]; Lt[i, k] = lik; M[i, k + 1:] -= lik * M[k, k + 1:]
    jps = [(dv[r], sum(Lt[a, r] * hb[a] for a in range(7))) for r in range(7)] + [(1.0 / 3.0, H2)]
    H_q = np.diag([0.0, 1.0, 5.0]).astype(complex)  # oriented so +H has +6/(2*tau) top slope!
    Ba = np.array([op / np.sqrt(np.trace(op.conj().T @ op).real) for op in hb + [H2]])

    def appL(Xb, H_op):
        res = (1j * (np.einsum("ij,...jk->...ik", H_op, Xb) - np.einsum("...ij,jk->...ik", Xb, H_op))) if H_op is not None else np.zeros_like(Xb)
        for rate, L in jps:
            Ld = L.conj().T; LdL = Ld @ L
            res += rate * (np.einsum("ij,...jk,kl->...il", Ld, Xb, L) - 0.5 * (np.einsum("ij,...jk->...ik", LdL, Xb) + np.einsum("...ij,jk->...ik", Xb, LdL)))
        return res

    def gam(Xb, Yb):
        res = np.zeros((8, 8, 3, 3), dtype=complex)
        for rate, L in jps:
            cX = np.einsum("ij,ajk->aik", L, Xb) - np.einsum("aij,jk->aik", Xb, L)
            cY = np.einsum("ij,bjk->bik", L, Yb) - np.einsum("bij,jk->bik", Yb, L)
            res += 0.5 * rate * np.einsum("aki,bkj->abij", cX.conj(), cY)
        return res

    G1_4 = gam(Ba, Ba)
    LB0 = appL(Ba, None); G20_4 = 0.5 * (appL(G1_4, None) - gam(LB0, Ba) - gam(Ba, LB0))
    LBp = appL(Ba, H_q); G2p_4 = 0.5 * (appL(G1_4, H_q) - gam(LBp, Ba) - gam(Ba, LBp))
    g1 = G1_4.transpose(0, 2, 1, 3).reshape(24, 24)
    g20 = G20_4.transpose(0, 2, 1, 3).reshape(24, 24)
    g2c = G2p_4.transpose(0, 2, 1, 3).reshape(24, 24) - g20
    ev, V = la.eigh(0.5 * (g1 + g1.conj().T))
    isq = V @ np.diag(1.0 / np.sqrt(ev)) @ V.conj().T
    m0 = 0.5 * (isq @ g20 @ isq + (isq @ g20 @ isq).conj().T)
    mc = 0.5 * (isq @ g2c @ isq + (isq @ g2c @ isq).conj().T)
    return m0, mc


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.4), dpi=220)

    # Panel (a): T=0 Driven Optical Bloch BKM Curvature & Local MLSI vs Rabi Drive Om
    Oms = np.geomspace(0.01, 25.0, 220)
    a_gp0, k_gp0 = zip(*[ob_bkm_exact(1.0, 0.0, 0.0, om) for om in Oms])
    a_t12, k_t12 = zip(*[ob_bkm_exact(1.0, 0.0, 0.25, om) for om in Oms])
    a_gp5, k_gp5 = zip(*[ob_bkm_exact(1.0, 0.0, 0.5, om) for om in Oms])

    ax1.axhline(0.0, color="#2c3e50", lw=1.0, ls="-")
    ax1.axhline(2.0 / 3.0, color="#148f77", lw=1.2, ls=":", label="Persistent $T_1=T_2$ limit $\\frac{2}{3}\\gamma_\\downarrow$")
    ax1.semilogx(Oms, k_t12, color="#148f77", lw=2.4, label="$\\kappa_{\\mathrm{BKM}}$ at $T_1=T_2$ ($\\gamma_\\phi=\\frac{1}{4}$): all-$\\Omega$ positive!")
    ax1.semilogx(Oms, a_t12, color="#148f77", lw=1.6, ls="--", alpha=0.8, label="$\\alpha_{\\mathrm{loc}}$ at $T_1=T_2$ ($\\to 1 - \\frac{1}{6\\Omega}$)")
    ax1.semilogx(Oms, k_gp0, color="#c0392b", lw=2.2, label="$\\kappa_{\\mathrm{BKM}}$ at $\\gamma_\\phi=0$ (flat plateau $\\frac{1}{2}$, slope $-\\Omega/\\sqrt{2}$)")
    ax1.semilogx(Oms, a_gp0, color="#e67e22", lw=1.7, ls="-.", label="$\\alpha_{\\mathrm{loc}} \\equiv \\frac{1}{2}$ exact ($\\gamma_\\phi=0$, all $\\Omega$!)")
    ax1.semilogx(Oms, k_gp5, color="#2980b9", lw=2.0, label="$\\kappa_{\\mathrm{BKM}}$ at $\\gamma_\\phi=\\frac{1}{2}$ (slope $-\\Omega/\\sqrt{6}$)")

    ax1.set_xlim(0.01, 25.0)
    ax1.set_ylim(-2.5, 1.25)
    ax1.set_xlabel("Rabi drive amplitude $\\Omega$  ($T = 0,\\; \\gamma_\\downarrow = 1,\\; \\gamma_\\uparrow = 0$)")
    ax1.set_ylabel("BKM entropic curvature / local MLSI")
    ax1.set_title("(a) Zero-Temperature NESS Healing & $T_1 = T_2$ Persistent Deficit")
    ax1.grid(True, which="major", alpha=0.22)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.96, edgecolor="#d5d8dc", fontsize=7.2)

    # Panel (b): Dip-Transition Polynomial at T1 = T2 (T=0 below 2/3 vs T>0 above 46/45)
    Oms_b = np.geomspace(0.05, 50.0, 200)
    _, k_t0 = zip(*[ob_bkm_exact(1.0, 0.0, 0.25, om) for om in Oms_b])
    _, k_tpos = zip(*[ob_bkm_exact(1.0, 0.2, 0.30, om) for om in Oms_b])
    # Normalize each curve relative to its exact persistent limit!
    diff_t0 = np.array(k_t0) - 2.0 / 3.0
    diff_tpos = np.array(k_tpos) - 46.0 / 45.0

    ax2.axhline(0.0, color="#2c3e50", lw=1.1, ls="--", label="Exact persistent limit $\\gamma_1(1 - \\frac{1}{3}\\eta^2)$")
    ax2.semilogx(Oms_b, diff_t0, color="#c0392b", lw=2.3,
                 label="$T=0$ ($\\eta=1 > \\eta_{\\mathrm{dip}}$): dips BELOW $\\frac{2}{3}$ ($P_{\\mathrm{dip}}=-8<0$)")
    ax2.semilogx(Oms_b, diff_tpos, color="#1b4f72", lw=2.3,
                 label="$\\gamma_\\uparrow=\\frac{1}{5}$ ($\\eta=\\frac{2}{3} < \\eta_{\\mathrm{dip}}$): ABOVE $\\frac{46}{45}$ ($P_{\\mathrm{dip}}=\\frac{1837}{81}>0$)")
    ax2.fill_between(Oms_b, diff_t0, 0, where=(diff_t0 < 0), color="#f5b7b1", alpha=0.45)

    imin = int(np.argmin(diff_t0))
    ax2.scatter([Oms_b[imin]], [diff_t0[imin]], color="#922b21", s=65, zorder=6)
    ax2.annotate(f"Finite-$\\Omega$ dip below $\\frac{{2}}{{3}}$\n($\\Delta\\kappa = {diff_t0[imin]:.4f}$)",
                 xy=(Oms_b[imin], diff_t0[imin]), xytext=(1.2, -0.025),
                 fontsize=7.8, color="#78281f",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#f1948a", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.0))

    ax2.set_xlim(0.05, 50.0)
    ax2.set_ylim(-0.045, 0.19)
    ax2.set_xlabel("Rabi drive amplitude $\\Omega$  (along $T_1 = T_2$ line)")
    ax2.set_ylabel("Excess over persistent limit  $\\kappa_{\\mathrm{BKM}}(\\Omega) - \\gamma_1(1-\\frac{1}{3}\\eta^2)$")
    ax2.set_title("(b) Exact Dip-Transition Law ($45 - 48\\eta^2 - 5\\eta^4 = 0$)")
    ax2.grid(True, which="major", alpha=0.22)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.96, edgecolor="#d5d8dc", fontsize=7.4)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(os.path.join(OUT_DIR, "fig1_bkm_optical_bloch_phase_diagram.pdf"), bbox_inches="tight")
    fig.savefig(os.path.join(OUT_DIR, "fig1_bkm_optical_bloch_phase_diagram.png"), dpi=220, bbox_inches="tight")
    plt.close(fig)
    print("Saved fig1_bkm_optical_bloch_phase_diagram.{pdf,png}", flush=True)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.4), dpi=220)

    # Panel (a): Five-Way Zero-Temperature Separation at T=0, T1=T2 (gd=1, gu=0, gp=1/4)
    Oms = np.linspace(0.2, 12.0, 120)
    a_loc = []
    k_loc = []
    k_glob_wit = []
    a_wit = []
    for om in Oms:
        al, kl = ob_bkm_exact(1.0, 0.0, 0.25, om)
        # Explicit Pythagorean witness rho_* = (1/2)(I - (12/25)sy + (16/25)sz), r = 4/5!
        kg, aw = ob_global_ratio(1.0, 0.0, 0.25, om, -12.0 / 25.0, 16.0 / 25.0)
        a_loc.append(al); k_loc.append(kl); k_glob_wit.append(kg); a_wit.append(aw)

    ax1.axhline(0.0, color="#2c3e50", lw=1.0)
    ax1.axhline(1.0, color="#1b4f72", lw=1.1, ls=":", alpha=0.7)
    ax1.axhline(1.0 / (2.0 * np.log(2.0)), color="#8e44ad", lw=1.6, ls="--",
                label="Global MLSI limit $\\frac{1}{2\\ln 2} \\approx 0.7213$")
    ax1.axhline(2.0 / 3.0, color="#148f77", lw=1.1, ls=":", alpha=0.8)
    ax1.plot(Oms, a_loc, color="#1b4f72", lw=2.2, label="Local MLSI $\\alpha_{\\mathrm{loc}}(\\Omega) \\to 1$")
    ax1.plot(Oms, k_loc, color="#148f77", lw=2.3, label="Local NESS $\\kappa_{\\mathrm{BKM}}^{\\mathrm{loc}}(\\Omega) \\to \\frac{2}{3}$")
    ax1.plot(Oms, k_glob_wit, color="#c0392b", lw=2.3,
             label="Global witness $\\rho_*$ ($r=\\frac{4}{5}$): $\\sim -c\\,\\Omega \\to -\\infty$")
    # Mark exact Q-certified Om=5 separation point!
    kg5, _ = ob_global_ratio(1.0, 0.0, 0.25, 5.0, -12.0 / 25.0, 16.0 / 25.0)
    _, kl5 = ob_bkm_exact(1.0, 0.0, 0.25, 5.0)
    ax1.scatter([5.0, 5.0], [kl5, kg5], color=["#148f77", "#c0392b"], s=55, zorder=6)
    ax1.annotate(f"Exact $\\mathbb{{Q}}$-certified separation\nat $\\Omega=5$: $+0.666 > 0 > {kg5:.3f}$",
                 xy=(5.0, kg5), xytext=(6.0, -0.35),
                 fontsize=7.6, color="#78281f",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#f1948a", alpha=0.96),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.0))

    ax1.set_xlim(0.2, 12.0)
    ax1.set_ylim(-3.2, 1.18)
    ax1.set_xlabel("Rabi drive amplitude $\\Omega$  ($T=0,\\; T_1=T_2:\\; \\gamma_\\downarrow=1, \\gamma_\\phi=\\frac{1}{4}$)")
    ax1.set_ylabel("Curvature / entropy-decay rate")
    ax1.set_title("(a) Five-Way Zero-Temperature Separation ($\\kappa_{\\mathrm{cb}} = -\\infty$)")
    ax1.grid(True, alpha=0.22)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.96, edgecolor="#d5d8dc", fontsize=7.2)

    # Panel (b): Direct 24x24 Positive-Curvature tau-Cauchy-Bochner Qutrit Diode (EXACT R = 6!)
    m0_1, mc_1 = build_tau_qutrit_curve(1.0)
    m0_2, mc_2 = build_tau_qutrit_curve(2.0)
    m0_05, mc_05 = build_tau_qutrit_curve(0.5)
    ts = np.linspace(-6.0, 6.0, 181)
    k_1 = np.array([la.eigvalsh(m0_1 + t * mc_1)[0] for t in ts])
    k_2 = np.array([la.eigvalsh(m0_2 + t * mc_2)[0] for t in ts])
    k_05 = np.array([la.eigvalsh(m0_05 + t * mc_05)[0] for t in ts])

    ax2.axhline(0.0, color="#2c3e50", lw=1.0)
    ax2.axvline(0.0, color="#95a5a6", lw=0.9, ls=":")
    ax2.axhspan(0, 4.5, color="#eafaf1", alpha=0.5, zorder=0)
    ax2.axhspan(-10.5, 0, color="#fdedec", alpha=0.4, zorder=0)

    ax2.plot(ts, k_2, color="#1b4f72", lw=2.3, label="$\\tau = 2$: $\\kappa_0 = +3.17 > 0$, exact $R = 6$")
    ax2.plot(ts, k_1, color="#8e44ad", lw=2.3, label="$\\tau = 1$: $\\kappa_0 = +2.00 > 0$, exact $R = 6$ (diode)")
    ax2.plot(ts, k_05, color="#c0392b", lw=1.9, ls="--", label="$\\tau = \\frac{1}{2}$: $\\kappa_0 = -0.24 < 0$, exact $R = 6$")

    kp2 = la.eigvalsh(m0_1 + 2.0 * mc_1)[0]
    km2 = la.eigvalsh(m0_1 - 2.0 * mc_1)[0]
    ax2.scatter([2.0, -2.0], [kp2, km2], color="#6c3483", s=60, zorder=6)
    ax2.annotate(f"$\\tau=1,\\; \\kappa_{{\\mathrm{{cb}}}}(+2H) = {kp2:+.2f} > 0$",
                 xy=(2.0, kp2), xytext=(1.3, 3.6),
                 fontsize=7.6, color="#145a32", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#82e0aa", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#1e8449", lw=1.0))
    ax2.annotate(f"$\\tau=1,\\; \\kappa_{{\\mathrm{{cb}}}}(-2H) = {km2:+.2f} < 0$",
                 xy=(-2.0, km2), xytext=(-5.7, -3.8),
                 fontsize=7.6, color="#78281f", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#f1948a", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.0))

    ax2.set_xlim(-6.0, 6.0)
    ax2.set_ylim(-10.0, 4.4)
    ax2.set_xlabel("Drive amplitude $t$  (anharmonic qutrit $H = t\\,\\mathrm{diag}(0, 1, 5)$)")
    ax2.set_ylabel("Completely bounded curvature $\\kappa_{\\mathrm{cb}}(tH)$")
    ax2.set_title("(b) Exact $R_+^*(3) = 6$ Positive-Curvature $\\tau$-Cauchy–Bochner Diode")
    ax2.grid(True, alpha=0.22)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.96, edgecolor="#d5d8dc", fontsize=7.4)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(os.path.join(OUT_DIR, "fig2_global_separation_and_tau_diode.pdf"), bbox_inches="tight")
    fig.savefig(os.path.join(OUT_DIR, "fig2_global_separation_and_tau_diode.png"), dpi=220, bbox_inches="tight")
    plt.close(fig)
    print("Saved fig2_global_separation_and_tau_diode.{pdf,png}", flush=True)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
