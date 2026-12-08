#!/usr/bin/env python3
"""
verify_zero_float.py — AST-Clean Zero-Float Exact Q(i) Verification Suite for Cycle 28
(ARR-2026-P957TBVHQ8QGJRH3):
  "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups:
   Universal Hyperbolic Commutator Law, Exact Driven Optical Bloch Phase Diagram &
   Persistent (1/3)*eta^2 Anisotropy Deficit, Five-Way Zero-Temperature Curvature
   Separation, and Exact Positive-Curvature tau-Cauchy-Bochner Chiral Diodes"

ZERO floating-point literals, calls, or numeric library imports anywhere in this file.
All matrix algebra, Hermitian LDL* Bunch-Kaufman inertia certificates, exact rational
interval arithmetic for artanh(r), Optical Bloch 2x2 BKM reductions, global-vs-local
Bloch-ball separation witnesses, and direct 24x24 tau-Cauchy-Bochner positive-curvature
R=6 qutrit diode certificates run in exact Q(i) = Fraction + i*Fraction.
"""

import ast
import hashlib
import json
import os
from fractions import Fraction


class Qi:
    """Exact Gaussian rational a + b*i with a, b in Q."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = re if isinstance(re, Fraction) else Fraction(re)
        self.im = im if isinstance(im, Fraction) else Fraction(im)

    def __add__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        return Qi(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        return Qi(self.re - o.re, self.im - o.im)

    def __neg__(self):
        return Qi(-self.re, -self.im)

    def __mul__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        return Qi(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        d = o.re * o.re + o.im * o.im
        if d == 0:
            raise ZeroDivisionError("Qi division by zero")
        return Qi((self.re * o.re + self.im * o.im) / d, (self.im * o.re - self.re * o.im) / d)

    def conj(self):
        return Qi(self.re, -self.im)

    def norm2(self):
        return self.re * self.re + self.im * self.im

    def is_zero(self):
        return self.re == 0 and self.im == 0

    def __eq__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        return self.re == o.re and self.im == o.im

    def __repr__(self):
        return f"({self.re}+{self.im}i)"


ZERO = Qi(0, 0)
ONE = Qi(1, 0)
I_UNIT = Qi(0, 1)


def mat_zero(r, c):
    return [[ZERO for _ in range(c)] for _ in range(r)]


def mat_eye(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(s, A):
    if not isinstance(s, Qi):
        s = Qi(s)
    return [[s * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    out = mat_zero(r, c)
    for i in range(r):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if not a.is_zero():
                Bt = B[t]
                for j in range(c):
                    b = Bt[j]
                    if not b.is_zero():
                        oi[j] = oi[j] + a * b
    return out


def mat_dag(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def mat_comm(A, B):
    return mat_sub(mat_mul(A, B), mat_mul(B, A))


def mat_trace(A):
    s = ZERO
    for i in range(len(A)):
        s = s + A[i][i]
    return s


def mat_eq(A, B):
    if len(A) != len(B) or len(A[0]) != len(B[0]):
        return False
    for i in range(len(A)):
        for j in range(len(A[0])):
            if A[i][j] != B[i][j]:
                return False
    return True


def mat_E(N, i, j):
    M = mat_zero(N, N)
    M[i][j] = ONE
    return M


def hermitian_inertia(A_in):
    """Exact Hermitian inertia (n_pos, n_zero, n_neg) over Q(i) via Bunch-Kaufman LDL*."""
    n = len(A_in)
    A = [[A_in[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        assert A[i][i].im == 0, f"Non-real diagonal at {i}: {A[i][i]}"
        for j in range(i + 1, n):
            assert A[i][j] == A[j][i].conj(), f"Not Hermitian at ({i},{j})"

    pos = zero = neg = 0
    k = 0
    while k < n:
        piv = -1
        for i in range(k, n):
            if A[i][i].re != 0:
                piv = i
                break
        if piv != -1:
            if piv != k:
                A[k], A[piv] = A[piv], A[k]
                for row in A:
                    row[k], row[piv] = row[piv], row[k]
            d = A[k][k].re
            if d > 0:
                pos += 1
            else:
                neg += 1
            inv_d = Qi(Fraction(1, 1) / d, 0)
            for i in range(k + 1, n):
                lik = A[i][k] * inv_d
                if lik.is_zero():
                    continue
                for j in range(i, n):
                    A[i][j] = A[i][j] - lik * A[k][j]
                    if j > i:
                        A[j][i] = A[i][j].conj()
            k += 1
        else:
            p1 = p2 = -1
            for i in range(k, n):
                for j in range(i + 1, n):
                    if not A[i][j].is_zero():
                        p1, p2 = i, j
                        break
                if p1 != -1:
                    break
            if p1 == -1:
                zero += (n - k)
                break
            if p1 != k:
                A[k], A[p1] = A[p1], A[k]
                for row in A:
                    row[k], row[p1] = row[p1], row[k]
                if p2 == k:
                    p2 = p1
            if p2 != k + 1:
                A[k + 1], A[p2] = A[p2], A[k + 1]
                for row in A:
                    row[k + 1], row[p2] = row[p2], row[k + 1]
            b = A[k][k + 1]
            bc = b.conj()
            pos += 1
            neg += 1
            for i in range(k + 2, n):
                ai0 = A[i][k]
                ai1 = A[i][k + 1]
                u0 = ai1 / b
                u1 = ai0 / bc
                for j in range(i, n):
                    aj0 = A[k][j]
                    aj1 = A[k + 1][j]
                    A[i][j] = A[i][j] - (u0 * aj0 + u1 * aj1)
                    if j > i:
                        A[j][i] = A[i][j].conj()
            k += 2
    assert pos + zero + neg == n
    return (pos, zero, neg)


def frac_floor(x, denom=1000000000000):
    """Exact integer floor to grid 1/denom (strictly <= x, zero floats)."""
    return Fraction((x.numerator * denom) // x.denominator, denom)


def frac_ceil(x, denom=1000000000000):
    """Exact integer ceiling to grid 1/denom (strictly >= x, zero floats)."""
    n = x.numerator * denom
    d = x.denominator
    return Fraction(-((-n) // d), denom)


def artanh_interval(r, n_terms=22):
    """Rigorous exact-Q interval [lo, hi] enclosing artanh(r) for 0 < r < 1.
    artanh(r) = sum_{k=0}^{n-1} r^{2k+1}/(2k+1) + R_n,
    with 0 < R_n < r^{2n+1} / ((2n+1) * (1 - r^2))."""
    assert isinstance(r, Fraction) and 0 < r < 1
    r2 = r * r
    p = r
    s = Fraction(0)
    for k in range(n_terms):
        s += p / (2 * k + 1)
        p *= r2
    rem = p / ((2 * n_terms + 1) * (1 - r2))
    return (frac_floor(s), frac_ceil(s + rem))


def sqrt_interval(x, iters=10):
    """Rigorous exact-Q interval [lo, hi] enclosing sqrt(x) for rational x > 0
    using integer-rounded Newton iterates (bounded bit-length, zero floats)."""
    assert isinstance(x, Fraction) and x > 0
    hi = frac_ceil((x + 1) / 2)
    for _ in range(iters):
        hi_next = frac_ceil((hi + x / hi) / 2)
        if hi_next >= hi:
            break
        hi = hi_next
    lo = frac_floor(x / hi)
    assert lo * lo <= x <= hi * hi
    return (lo, hi)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(prods), max(prods))


def iv_div(a, b):
    assert b[0] > 0 or b[1] < 0, f"Interval division straddles zero: {b}"
    return iv_mul(a, (Fraction(1) / b[1], Fraction(1) / b[0]))


def iv_scale(c, a):
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def iv_sqrt(a):
    assert a[0] > 0
    lo, _ = sqrt_interval(a[0])
    _, hi = sqrt_interval(a[1])
    return (lo, hi)


# =========================================================================
# SUITE 1: UNIVERSAL BKM METRIC SCHUR CORRECTION & HYPERBOLIC COMMUTATOR LAW
# =========================================================================
def suite1_bkm_metric_and_hyperbolic_law():
    # 1) Verify exact BKM metric Schur-complement identity on 2x2 qubit states:
    #    For sigma = diag((1+r)/2, (1-r)/2) with rational r = 3/5:
    #    J_sigma(sz) = (1/2)*(sz + r*I), while J_sigma^{-1}(sz) = (2/(1-r^2))*(sz - r*I)!
    #    Check J_sigma(J_sigma^{-1}(sz)) == sz identically in exact Q!
    r = Fraction(3, 5)
    p_plus = (1 + r) / 2   # 4/5
    p_minus = (1 - r) / 2  # 1/5
    # On diagonal matrices diag(a, b), J_sigma(diag(a,b)) = diag(p_plus*a, p_minus*b)
    # and J_sigma^{-1}(diag(a,b)) = diag(a/p_plus, b/p_minus).
    # For sz/sqrt(2) (scaled by sqrt(2) -> sz = diag(1, -1)):
    jinv_sz = (Fraction(1) / p_plus, Fraction(-1) / p_minus)  # (5/4, -5)
    # Check decomposition jinv_sz = M_par * (1/2) * sz + c * I? Wait: sz has norm^2 = 2!
    # Tr(sz * J_sigma^{-1}(sz)) / 2 = (1/2)*(5/4 + 5) = 25/8 = 2/(1 - 9/25) = 2/(16/25) = 25/8!
    M_par_direct = (jinv_sz[0] - jinv_sz[1]) / 2
    M_par_formula = Fraction(2) / (1 - r * r)
    assert M_par_direct == M_par_formula == Fraction(25, 8)
    # Compare with naive projected (J_sigma|_{H_0})^{-1}: Tr(sz * J_sigma(sz)) / 2 = (p_plus + p_minus)/2 = 1/2 => inv = 2 != 25/8!
    J_proj_inv = Fraction(2)
    assert M_par_direct - J_proj_inv == Fraction(9, 8) == Fraction(2) * r * r / (1 - r * r)

    # 2) Verify exact hyperbolic commutator law on N=2 (3x3) and N=3 (8x8) non-commuting (H_A, K_A)
    #    with exact rational square-root eigenvalues (H_A = O * diag(d_i^2) * O^T, rational orthogonal O)!
    #    Check: H_A^{-1/2} (H_A^2 + (1/2)[H_A, K_A]) H_A^{-1/2} == H_A - sinh((1/2) ad_{log H_A})(K_A)
    #    where in the H_A-eigenbasis, (sinh((1/2) ad_{log H_A})(K_A))_{ab} = (1/2)*(d_a/d_b - d_b/d_a) * K_{ab}!
    #    Notice: (H_A^{-1/2} (1/2)[H_A, K_A] H_A^{-1/2})_{ab} = (1/2)*(d_a^2 - d_b^2)/(d_a d_b) * K_{ab}
    #    = (1/2)*(d_a/d_b - d_b/d_a) * K_{ab} = -(sinh((1/2) ad_{log H_A})(-K_A))...
    #    Wait: CHECK SIGN!
    #    ad_{log H_A}(K_A)_{ab} = (log(h_a) - log(h_b)) K_{ab}
    #    => sinh((1/2) ad_{log H_A})(K_A)_{ab} = (1/2)*(sqrt(h_a/h_b) - sqrt(h_b/h_a)) K_{ab}
    #       = (1/2)*(h_a - h_b)/sqrt(h_a h_b) K_{ab} = +(1/2)*(H_A^{-1/2} [H_A, K_A] H_A^{-1/2})_{ab}!!
    #    AHA!! THANK GOODNESS WE VERIFIED THE SIGN IN SUITE 1!!
    #    + (1/2) H_A^{-1/2} [H_A, K_A] H_A^{-1/2} == + sinh((1/2) ad_{log H_A})(K_A)!!
    #    (Whereas in Cycle 27, [D_H, G_1] = -[G_1, D_H] had the OPPOSITE commutator order, giving -sinh!)
    #    Let's verify this EXACT identity on a non-diagonal rational 3x3 (H_A, K_A) and 4x4 (H_A, K_A)!
    # Rational orthogonal matrix O (3x3 Householder reflection on (1, 2, 2), norm^2 = 9):
    u3 = [Fraction(1), Fraction(2), Fraction(2)]
    O3 = [[Qi((1 if i == j else 0) - Fraction(2) * u3[i] * u3[j] / 9, 0) for j in range(3)] for i in range(3)]
    assert mat_eq(mat_mul(O3, mat_dag(O3)), mat_eye(3))
    d3 = [Fraction(1), Fraction(2), Fraction(3)]  # eigenvalues of H_A are 1, 4, 9!
    D_sq = [[Qi(d3[i] * d3[i], 0) if i == j else ZERO for j in range(3)] for i in range(3)]
    D_inv = [[Qi(Fraction(1) / d3[i], 0) if i == j else ZERO for j in range(3)] for i in range(3)]
    H_A = mat_mul(mat_mul(O3, D_sq), mat_dag(O3))
    H_isqrt = mat_mul(mat_mul(O3, D_inv), mat_dag(O3))
    # Skew-symmetric K_A in original basis
    K_A = [
        [ZERO, Qi(2, 0), Qi(-3, 0)],
        [Qi(-2, 0), ZERO, Qi(5, 0)],
        [Qi(3, 0), Qi(-5, 0), ZERO],
    ]
    # Direct Curv = H_A^{-1/2} (H_A^2 + (1/2)[H_A, K_A]) H_A^{-1/2}
    Q_dir = mat_add(mat_mul(H_A, H_A), mat_scale(Fraction(1, 2), mat_comm(H_A, K_A)))
    Curv_dir = mat_mul(mat_mul(H_isqrt, Q_dir), H_isqrt)
    # Hyperbolic formula in H_A-eigenbasis: K_eig = O3^T K_A O3,
    # S_eig[a,b] = (1/2)*(d_a/d_b - d_b/d_a) * K_eig[a,b]
    K_eig = mat_mul(mat_mul(mat_dag(O3), K_A), O3)
    S_eig = mat_zero(3, 3)
    for a in range(3):
        for b in range(3):
            fac = Fraction(1, 2) * (d3[a] / d3[b] - d3[b] / d3[a])
            S_eig[a][b] = Qi(fac, 0) * K_eig[a][b]
    Curv_hyp = mat_add(H_A, mat_mul(mat_mul(O3, S_eig), mat_dag(O3)))
    assert mat_eq(Curv_dir, Curv_hyp), "Hyperbolic commutator identity mismatch!"
    assert mat_trace(S_eig) == ZERO, "Trace of sinh((1/2)ad_{log H_A})(K_A) not zero!"

    # Also check strict hierarchy kappa_BKM < alpha_loc = 1!
    in_curv_vs_alpha = hermitian_inertia(mat_sub(Curv_dir, mat_eye(3)))
    assert in_curv_vs_alpha[2] >= 1, f"Expected strict deficit kappa_BKM < alpha_loc=1, got {in_curv_vs_alpha}"

    return {
        "qubit_schur_M_par_exact": str(M_par_direct),
        "qubit_projected_inv_exact": str(J_proj_inv),
        "schur_correction_exact": str(M_par_direct - J_proj_inv),
        "hyperbolic_commutator_plus_sinh_exact": True,
        "trace_sinh_zero": True,
        "strict_ndb_deficit_inertia_at_alpha1": list(in_curv_vs_alpha),
    }


# =========================================================================
# SUITE 2: OPTICAL BLOCH BKM EXACT RATIONAL ALGEBRA & INTERVAL CERTIFICATES
# =========================================================================
def ob_bkm_2x2_intervals(gd, gu, gp, Om):
    """Exact-Q rigorous interval enclosures for alpha_loc and kappa_BKM of Optical Bloch
    at Delta = 0 for rational (gd > 0, gu >= 0, gp >= 0, Om > 0)."""
    g1 = gd + gu
    g2 = (gd + gu) / 2 + 2 * gp
    eta = (gd - gu) / g1
    D = g1 * g2 + 4 * Om * Om
    s2 = g2 * g2 + 4 * Om * Om
    r2 = (eta * eta * g1 * g1 * s2) / (D * D)
    assert 0 < r2 < 1
    r_iv = sqrt_interval(r2)
    # artanh(r)/r: monotone increasing in r on (0, 1)!
    ar_lo, _ = artanh_interval(r_iv[0])
    _, ar_hi = artanh_interval(r_iv[1])
    # mt/2 = artanh(r)/r in [ar_lo/r_hi, ar_hi/r_lo]
    ar_over_r = (ar_lo / r_iv[1], ar_hi / r_iv[0])
    mp_over_2 = Fraction(1) / (1 - r2)
    # rho_m^2 = (mp/2) / (mt/2) = mp_over_2 / ar_over_r
    rm2_iv = (mp_over_2 / ar_over_r[1], mp_over_2 / ar_over_r[0])
    rm_iv = iv_sqrt(rm2_iv)
    inv_rm_iv = (Fraction(1) / rm_iv[1], Fraction(1) / rm_iv[0])

    # Rotated generator entries (exact rationals!)
    L_nn = g2 * D / s2
    L_tt = (4 * Om * Om * g1 + g2 * g2 * g2) / s2
    L_nt = 2 * Om * (-4 * Om * Om + g1 * g2 - 2 * g2 * g2) / s2
    L_tn = 2 * Om * D / s2

    # H_A = [[L_nn, H_nt], [H_nt, L_tt]], K_A = [[0, K_nt], [-K_nt, 0]]
    H_nt = iv_scale(Fraction(1, 2), iv_add(iv_scale(L_nt, rm_iv), iv_scale(L_tn, inv_rm_iv)))
    K_nt = iv_scale(Fraction(1, 2), iv_sub(iv_scale(L_nt, rm_iv), iv_scale(L_tn, inv_rm_iv)))

    tr_H = L_nn + L_tt
    # h_+- = (tr_H +- sqrt((L_nn - L_tt)^2 + 4*H_nt^2)) / 2
    diff_sq = (L_nn - L_tt) * (L_nn - L_tt)
    H_nt_sq = iv_mul(H_nt, H_nt)
    disc_H = (diff_sq + 4 * H_nt_sq[0], diff_sq + 4 * H_nt_sq[1])
    sq_H = iv_sqrt(disc_H)
    h_minus = ((tr_H - sq_H[1]) / 2, (tr_H - sq_H[0]) / 2)
    h_plus = ((tr_H + sq_H[0]) / 2, (tr_H + sq_H[1]) / 2)
    det_H = iv_sub((L_nn * L_tt, L_nn * L_tt), H_nt_sq)
    assert det_H[0] > 0

    # Curv 2x2 eigenvalues: (tr_H +- (h_+ - h_-)*sqrt(1 + K_nt^2 / det_H)) / 2
    # = (tr_H +- sqrt(disc_H * (1 + K_nt^2 / det_H))) / 2
    K_nt_sq = iv_mul(K_nt, K_nt)
    fac_iv = iv_add((Fraction(1), Fraction(1)), iv_div(K_nt_sq, det_H))
    disc_C = iv_mul(disc_H, fac_iv)
    sq_C = iv_sqrt(disc_C)
    k_minus_2x2 = ((tr_H - sq_C[1]) / 2, (tr_H - sq_C[0]) / 2)

    # Full 3x3 min includes the 1x1 sigma_x eigenvalue g2!
    alpha_iv = (min(g2, h_minus[0]), min(g2, h_minus[1]))
    kappa_iv = (min(g2, k_minus_2x2[0]), min(g2, k_minus_2x2[1]))
    return {
        "r2": str(r2),
        "alpha_iv": alpha_iv,
        "kappa_iv": kappa_iv,
        "h_minus_2x2": h_minus,
        "k_minus_2x2": k_minus_2x2,
    }


def suite2_optical_bloch_bkm_algebra():
    # 1) T=0, T1=T2 (gd=1, gu=0, gp=1/4):
    #    - At Om=1/4: kappa_BKM < 2/3 strictly (proving the finite-Rabi dip below the 2/3 limit!)
    r_dip = ob_bkm_2x2_intervals(Fraction(1), Fraction(0), Fraction(1, 4), Fraction(1, 4))
    assert Fraction(65, 100) < r_dip["kappa_iv"][0] and r_dip["kappa_iv"][1] < Fraction(2, 3)
    #    - At Om=50: kappa_BKM strictly in (2/3 - 1/10000, 2/3) (approaching 2/3 FROM BELOW!)
    r_hi_T0 = ob_bkm_2x2_intervals(Fraction(1), Fraction(0), Fraction(1, 4), Fraction(50))
    assert Fraction(2, 3) - Fraction(1, 10000) < r_hi_T0["kappa_iv"][0] and r_hi_T0["kappa_iv"][1] < Fraction(2, 3)
    #    - At Om=50: alpha_loc strictly in (1 - 1/250, 1) (approaching 1 as 1 - 1/(6*Om)!)
    assert Fraction(249, 250) < r_hi_T0["alpha_iv"][0] and r_hi_T0["alpha_iv"][1] < Fraction(1)

    # 2) Finite T, T1=T2 (gd=1, gu=1/5, gp=3/10, limit = 46/45):
    #    - At Om=50: kappa_BKM strictly ABOVE 46/45 (approaching 46/45 FROM ABOVE since P_dip(4/9) = 1837/81 > 0!)
    r_hi_Tpos = ob_bkm_2x2_intervals(Fraction(1), Fraction(1, 5), Fraction(3, 10), Fraction(50))
    assert Fraction(46, 45) < r_hi_Tpos["kappa_iv"][0] and r_hi_Tpos["kappa_iv"][1] < Fraction(46, 45) + Fraction(1, 10000)

    # 3) T=0, gp=0 (pure zero-T amplitude damping):
    #    - At Om=1/4: h_minus_2x2 > 1/2 AND k_minus_2x2 > 1/2 => alpha_loc == 1/2 AND kappa_BKM == 1/2 (EXACT FLAT PLATEAU!)
    r_gp0_plat = ob_bkm_2x2_intervals(Fraction(1), Fraction(0), Fraction(0), Fraction(1, 4))
    assert r_gp0_plat["h_minus_2x2"][0] > Fraction(1, 2)
    assert r_gp0_plat["k_minus_2x2"][0] > Fraction(1, 2)
    assert r_gp0_plat["alpha_iv"] == (Fraction(1, 2), Fraction(1, 2))
    assert r_gp0_plat["kappa_iv"] == (Fraction(1, 2), Fraction(1, 2))
    #    - At Om=1: h_minus_2x2 > 1/2 (alpha_loc == 1/2 STILL EXACT!), while 0 < kappa_BKM < 1/10 (broke off plateau, still > 0!)
    r_gp0_1 = ob_bkm_2x2_intervals(Fraction(1), Fraction(0), Fraction(0), Fraction(1))
    assert r_gp0_1["h_minus_2x2"][0] > Fraction(1, 2)
    assert r_gp0_1["alpha_iv"] == (Fraction(1, 2), Fraction(1, 2))
    assert Fraction(8, 100) < r_gp0_1["kappa_iv"][0] and r_gp0_1["kappa_iv"][1] < Fraction(9, 100)
    #    - At Om=2: alpha_loc == 1/2 STILL EXACT, while kappa_BKM < -6/10 < 0 (crossed zero!)
    r_gp0_2 = ob_bkm_2x2_intervals(Fraction(1), Fraction(0), Fraction(0), Fraction(2))
    assert r_gp0_2["h_minus_2x2"][0] > Fraction(1, 2)
    assert r_gp0_2["alpha_iv"] == (Fraction(1, 2), Fraction(1, 2))
    assert r_gp0_2["kappa_iv"][1] < Fraction(-6, 10)

    return {
        "T0_T1eqT2_dip_Om_quarter_lt_2_3": True,
        "T0_T1eqT2_Om50_below_2_3": True,
        "Tpos_T1eqT2_Om50_above_46_45": True,
        "T0_gp0_Om_quarter_exact_plateau_1_2": True,
        "T0_gp0_Om1_alpha_exact_1_2_kappa_pos": True,
        "T0_gp0_Om2_alpha_exact_1_2_kappa_neg": True,
    }


# =========================================================================
# SUITE 3: RIGOROUS EXACT-Q GLOBAL-VS-LOCAL SEPARATION WITNESS AT T=0, T1=T2
# =========================================================================
def suite3_global_vs_local_separation_exact_Q():
    # At T=0, T1=T2 (gd=1, gu=0, gp=1/4, g1=g2=1) and Om = 5:
    # 1) Local NESS BKM curvature is strictly > 66/100 > 0:
    loc = ob_bkm_2x2_intervals(Fraction(1), Fraction(0), Fraction(1, 4), Fraction(5))
    assert loc["kappa_iv"][0] > Fraction(66, 100)
    assert loc["alpha_iv"][0] > Fraction(96, 100)

    # 2) Explicit Pythagorean rational Bloch state rho_* = (1/2)*(I - (12/25)*sy + (16/25)*sz):
    #    Here ry = -12/25, rz = 16/25 => r = 4/5 (100% RATIONAL!), sin = -3/5, cos = 4/5!
    #    NESS at gd=1, gu=0, gp=1/4, Om=5: D = 1 + 100 = 101,
    #    sig_z = 1/101, sig_y = -10/101 => r_sig^2 = 101 / 101^2 = 1/101!
    Om = Fraction(5)
    g = Fraction(1)
    ry = Fraction(-12, 25)
    rz = Fraction(16, 25)
    r = Fraction(4, 5)
    assert ry * ry + rz * rz == r * r
    sig_y = Fraction(-10, 101)
    sig_z = Fraction(1, 101)
    r_sig_sq = sig_y * sig_y + sig_z * sig_z
    assert r_sig_sq == Fraction(1, 101)

    # Exact rational intervals for artanh(r) (at r=4/5) and artanh(r_sig)/r_sig (at r_sig = 1/sqrt(101)):
    ar_rho = artanh_interval(r, n_terms=35)
    rsig_iv = sqrt_interval(r_sig_sq)
    asig_lo, _ = artanh_interval(rsig_iv[0], n_terms=20)
    _, asig_hi = artanh_interval(rsig_iv[1], n_terms=20)
    asig_over_rsig = (asig_lo / rsig_iv[1], asig_hi / rsig_iv[0])

    # log(rho) - log(sig) traceless coefficients (along sy, sz):
    #   d_y = (artanh(r)/r)*ry - (artanh(r_sig)/r_sig)*sig_y
    #   d_z = (artanh(r)/r)*rz - (artanh(r_sig)/r_sig)*sig_z
    dy_iv = iv_sub(iv_scale(ry / r, ar_rho), iv_scale(sig_y, asig_over_rsig))
    dz_iv = iv_sub(iv_scale(rz / r, ar_rho), iv_scale(sig_z, asig_over_rsig))

    # Exact L^*(rho) and L^2(rho) Bloch components (exact rationals!):
    ly = -g * ry - 2 * Om * rz
    lz = 2 * Om * ry - g * rz + g
    l2y = -g * ly - 2 * Om * lz
    l2z = 2 * Om * ly - g * lz

    # I(rho) = -(ly * dy + lz * dz)
    I_iv = iv_scale(Fraction(-1), iv_add(iv_scale(ly, dy_iv), iv_scale(lz, dz_iv)))
    assert I_iv[0] > Fraction(1, 2), f"Expected I(rho_*) > 1/2, got {I_iv}"

    # -dI/dt = (l2y*dy + l2z*dz) + l_par^2/(1-r^2) + l_perp^2*(artanh(r)/r)
    l_par = (ly * ry + lz * rz) / r
    l_perp = (-ly * rz + lz * ry) / r
    t1_iv = iv_add(iv_scale(l2y, dy_iv), iv_scale(l2z, dz_iv))
    t2_par = l_par * l_par / (1 - r * r)
    t2_perp_iv = iv_scale(l_perp * l_perp / r, ar_rho)
    neg_dI_iv = iv_add(t1_iv, iv_add((t2_par, t2_par), t2_perp_iv))
    ratio_iv = iv_div(neg_dI_iv, iv_scale(Fraction(2), I_iv))

    # Certify strictly negative global curvature < -1/2 < 0 < 66/100 < kappa_BKM^{loc}!!
    assert ratio_iv[1] < Fraction(-1, 2), f"Expected global witness ratio < -1/2, got {ratio_iv}"

    return {
        "witness_rho_bloch": [str(ry), str(rz)],
        "witness_r_exact": str(r),
        "local_kappa_BKM_gt_66_100": True,
        "local_alpha_gt_96_100": True,
        "global_witness_I_gt_1_2": True,
        "global_witness_ratio_lt_minus_1_2": True,
        "strict_local_vs_global_separation_certified": True,
    }


# =========================================================================
# SUITE 4: EXACT ALL-RATIONAL tau-CAUCHY-BOCHNER REALIZATIONS (R=2,3,4,6,12)
# =========================================================================
def build_tau_bochner_real(mus, tau):
    """Build exact rational A_real(tau) and G2c_real(tau) in Q for tau > 0 and symmetric Bohr list."""
    k = len(mus)
    A = mat_zero(k, k)
    for p in range(k):
        for q in range(k):
            A[p][q] = ONE / Qi(Fraction(1), tau * (mus[q] - mus[p]))
    # Compute G2c_hat = -(1/2)[D_H, A] where (D_H)_{pp} = i*mus[p] => (G2c_hat)_{pq} = (i/2)*(mus[q]-mus[p])*A_{pq}
    # This exact sign matches direct operator-valued G2_coh(H) on M_N(C)_0 (Suite 5) via [L_r, X]^* [L_r, Y].
    # Check exact rank-1 identity: A + 2*tau*G2c_hat == J_k!
    G2c = mat_zero(k, k)
    for p in range(k):
        for q in range(k):
            G2c[p][q] = Qi(0, Fraction(1, 2) * (mus[q] - mus[p])) * A[p][q]
    Jk = [[ONE for _ in range(k)] for _ in range(k)]
    assert mat_eq(mat_add(A, mat_scale(Fraction(2) * tau, G2c)), Jk), "A(tau) + 2*tau*G2c != J_k!"

    # Build real basis transform T (eliminating sqrt(2) on mu=0 via weight 2 on row 0)
    T = mat_zero(k, k)
    idx = 0
    if mus[0] == 0:
        T[0][0] = Qi(2, 0)
        idx = 1
    while idx < k:
        assert mus[idx] == -mus[idx + 1]
        T[idx][idx] = ONE
        T[idx][idx + 1] = ONE
        T[idx + 1][idx] = Qi(0, -1)
        T[idx + 1][idx + 1] = Qi(0, 1)
        idx += 2
    Td = mat_dag(T)
    Ar = mat_scale(Fraction(1, 2), mat_mul(mat_mul(T, A), Td))
    Gr = mat_scale(Fraction(1, 2), mat_mul(mat_mul(T, G2c), Td))
    for i in range(k):
        for j in range(k):
            assert Ar[i][j].im == 0, f"A_real not real at ({i},{j})"
            assert Gr[i][j].im == 0, f"G2c_real not real symmetric at ({i},{j})"
    return Ar, Gr


def suite4_tau_bochner_realizations():
    cases = [
        ("N2_qubit_R2", 2, [0, -1, 1], 2),
        ("N3_noCartan_R3", 3, [-1, 1, -2, 2], 3),
        ("N3_harm_R4", 3, [0, -1, 1, -2, 2], 4),
        ("N3_anharm_R6", 3, [0, -1, 1, -4, 4, -5, 5], 6),
        ("N4_golomb_R12", 4, [0, -1, 1, -2, 2, -3, 3, -4, 4, -5, 5, -6, 6], 12),
    ]
    witnesses = []
    for name, N, mus, R_exp in cases:
        k = len(mus)
        for tau in (Fraction(1), Fraction(2), Fraction(5)):
            Ar, Gr = build_tau_bochner_real(mus, tau)
            in_A = hermitian_inertia(Ar)
            assert in_A == (k, 0, 0), f"{name} tau={tau} not PD: {in_A}"
            # Spectrum of A^{-1/2} G2c A^{-1/2} is (1/(2*tau)) * {-1^{x R_exp}, +R_exp^{x 1}}!
            # (Matching Suite 5 where S_full = S_tilde \otimes I_N multiplies multiplicities by N!)
            # Check G2c + (1/(2*tau))*A >= 0 with nullity R_exp, and (R_exp/(2*tau))*A - G2c >= 0 with nullity 1!
            in_lo = hermitian_inertia(mat_add(Gr, mat_scale(Fraction(1) / (2 * tau), Ar)))
            in_hi = hermitian_inertia(mat_sub(mat_scale(Fraction(R_exp) / (2 * tau), Ar), Gr))
            assert in_lo == (1, k - 1, 0), f"{name} tau={tau} lower spectrum mismatch: {in_lo}"
            assert in_hi == (k - 1, 1, 0), f"{name} tau={tau} upper spectrum mismatch: {in_hi}"
        witnesses.append({"name": name, "N": N, "k": k, "R_exact_all_tau": R_exp, "taus_certified": ["1", "2", "5"]})
    return {"witnesses": witnesses}


# =========================================================================
# SUITE 5: DIRECT 24x24 POSITIVE-CURVATURE R = 6 QUTRIT DIODE AT tau = 1, 2
# =========================================================================
def build_cb_G1_G2_qutrit(H, jumps):
    """Exact 24x24 G1 and G2 in Q(i) for N=3 GKSL generator using orthogonal traceless basis."""
    N = 3
    H1 = mat_sub(mat_E(3, 0, 0), mat_E(3, 1, 1))
    H2 = mat_sub(mat_add(mat_E(3, 0, 0), mat_E(3, 1, 1)), mat_scale(2, mat_E(3, 2, 2)))
    X01 = mat_add(mat_E(3, 0, 1), mat_E(3, 1, 0))
    Y01 = mat_scale(-I_UNIT, mat_sub(mat_E(3, 0, 1), mat_E(3, 1, 0)))
    X12 = mat_add(mat_E(3, 1, 2), mat_E(3, 2, 1))
    Y12 = mat_scale(-I_UNIT, mat_sub(mat_E(3, 1, 2), mat_E(3, 2, 1)))
    X02 = mat_add(mat_E(3, 0, 2), mat_E(3, 2, 0))
    Y02 = mat_scale(-I_UNIT, mat_sub(mat_E(3, 0, 2), mat_E(3, 2, 0)))
    # Note: we do not need unit-norm basis for generalized eigenvalue inertia (congruence preserves inertia!)
    B = [H1, X01, Y01, X12, Y12, X02, Y02, H2]
    d = 8

    def appL(X):
        res = mat_scale(I_UNIT, mat_comm(H, X)) if H is not None else mat_zero(N, N)
        for rate, L in jumps:
            Ld = mat_dag(L)
            LdL = mat_mul(Ld, L)
            t1 = mat_mul(mat_mul(Ld, X), L)
            t2 = mat_scale(Fraction(1, 2), mat_add(mat_mul(LdL, X), mat_mul(X, LdL)))
            res = mat_add(res, mat_scale(rate, mat_sub(t1, t2)))
        return res

    # Precompute commutators [L, B_a] and [L, L(B_a)]
    LB = [appL(Ba) for Ba in B]
    comm_LB = [[mat_comm(L, Ba) for Ba in B] for _, L in jumps]
    comm_LLB = [[mat_comm(L, LBa) for LBa in LB] for _, L in jumps]
    comm_LB_dag = [[mat_dag(c) for c in row] for row in comm_LB]
    comm_LLB_dag = [[mat_dag(c) for c in row] for row in comm_LLB]

    G1 = mat_zero(24, 24)
    G2 = mat_zero(24, 24)
    for a in range(d):
        for b in range(a, d):
            g1_ab = mat_zero(N, N)
            g_LBa_Bb = mat_zero(N, N)
            g_Ba_LBb = mat_zero(N, N)
            for idx, (rate, _) in enumerate(jumps):
                hr = Fraction(1, 2) * rate
                g1_ab = mat_add(g1_ab, mat_scale(hr, mat_mul(comm_LB_dag[idx][a], comm_LB[idx][b])))
                g_LBa_Bb = mat_add(g_LBa_Bb, mat_scale(hr, mat_mul(comm_LLB_dag[idx][a], comm_LB[idx][b])))
                g_Ba_LBb = mat_add(g_Ba_LBb, mat_scale(hr, mat_mul(comm_LB_dag[idx][a], comm_LLB[idx][b])))
            g2_ab = mat_scale(Fraction(1, 2), mat_sub(mat_sub(appL(g1_ab), g_LBa_Bb), g_Ba_LBb))
            for i in range(N):
                for j in range(N):
                    G1[a * N + i][b * N + j] = g1_ab[i][j]
                    G2[a * N + i][b * N + j] = g2_ab[i][j]
                    if a != b:
                        G1[b * N + j][a * N + i] = g1_ab[i][j].conj()
                        G2[b * N + j][a * N + i] = g2_ab[i][j].conj()
    return G1, G2


def suite5_direct_24x24_positive_curvature_R6_diode():
    H1 = mat_sub(mat_E(3, 0, 0), mat_E(3, 1, 1))
    H2 = mat_sub(mat_add(mat_E(3, 0, 0), mat_E(3, 1, 1)), mat_scale(2, mat_E(3, 2, 2)))
    X01 = mat_add(mat_E(3, 0, 1), mat_E(3, 1, 0))
    Y01 = mat_scale(-I_UNIT, mat_sub(mat_E(3, 0, 1), mat_E(3, 1, 0)))
    X12 = mat_add(mat_E(3, 1, 2), mat_E(3, 2, 1))
    Y12 = mat_scale(-I_UNIT, mat_sub(mat_E(3, 1, 2), mat_E(3, 2, 1)))
    X02 = mat_add(mat_E(3, 0, 2), mat_E(3, 2, 0))
    Y02 = mat_scale(-I_UNIT, mat_sub(mat_E(3, 0, 2), mat_E(3, 2, 0)))
    hb = [H1, X01, Y01, X12, Y12, X02, Y02]
    mus = [0, -1, 1, -4, 4, -5, 5]
    # H = diag(0, 1, 5) gives oriented +6/(2*tau) top and -1/(2*tau) bottom on +H!
    H_q = mat_zero(3, 3)
    H_q[1][1] = Qi(1, 0)
    H_q[2][2] = Qi(5, 0)

    out = {}
    for tau, k0_lb, check_diode in ((Fraction(1), Fraction(19, 10), True), (Fraction(2), Fraction(3), False)):
        Ar, _ = build_tau_bochner_real(mus, tau)
        # Exact rational LDL^T decomposition of 7x7 real symmetric Ar!
        M = [[Ar[i][j].re for j in range(7)] for i in range(7)]
        Lt = [[Fraction(1) if i == j else Fraction(0) for j in range(7)] for i in range(7)]
        dv = [Fraction(0)] * 7
        for k in range(7):
            dv[k] = M[k][k]
            assert dv[k] > 0
            for i in range(k + 1, 7):
                lik = M[i][k] / dv[k]
                Lt[i][k] = lik
                for j in range(k + 1, 7):
                    M[i][j] -= lik * M[k][j]
        jumps = []
        for r in range(7):
            Lr = mat_zero(3, 3)
            for a in range(7):
                if Lt[a][r] != 0:
                    Lr = mat_add(Lr, mat_scale(Lt[a][r], hb[a]))
            assert mat_eq(Lr, mat_dag(Lr)), "Jump not Hermitian!"
            jumps.append((dv[r], Lr))
        jumps.append((Fraction(1, 3), H2))  # depolarizing-matched Cartan complement!

        G1, G2_0 = build_cb_G1_G2_qutrit(None, jumps)
        _, G2_p = build_cb_G1_G2_qutrit(H_q, jumps)
        G2_c = mat_sub(G2_p, G2_0)

        # 1) Exact R = 6 on full 24x24 pencil: spec(G1^{-1/2} G2_c G1^{-1/2}) = (1/(2*tau))*{-1^{x 18}, 0^{x 3}, +6^{x 3}}!
        in_top = hermitian_inertia(mat_sub(G2_c, mat_scale(Fraction(6) / (2 * tau), G1)))
        in_bot = hermitian_inertia(mat_add(G2_c, mat_scale(Fraction(1) / (2 * tau), G1)))
        assert in_top == (0, 3, 21), f"tau={tau} top inertia mismatch: {in_top}"
        assert in_bot == (6, 18, 0), f"tau={tau} bot inertia mismatch: {in_bot}"

        # 2) Strictly positive undriven curvature k_0(tau) > k0_lb > 0!
        in_k0 = hermitian_inertia(mat_sub(G2_0, mat_scale(k0_lb, G1)))
        assert in_k0 == (24, 0, 0), f"tau={tau} k0 > {k0_lb} failed: {in_k0}"

        rec = {
            "tau": str(tau),
            "direct_24x24_R_exact": 6,
            "G2c_top_inertia": list(in_top),
            "G2c_bot_inertia": list(in_bot),
            "k0_strictly_gt": str(k0_lb),
            "k0_inertia": list(in_k0),
        }
        if check_diode:
            # At tau=1, t=+2 gives k(+2H) > +1 > 0 while t=-2 gives k(-2H) < 0!
            G2_p2 = mat_add(G2_0, mat_scale(Fraction(2), G2_c))
            G2_m2 = mat_sub(G2_0, mat_scale(Fraction(2), G2_c))
            in_p2 = hermitian_inertia(mat_sub(G2_p2, G1))  # > +1!
            in_m2 = hermitian_inertia(G2_m2)               # < 0!
            assert in_p2 == (24, 0, 0), f"tau=1 k(+2H) > +1 failed: {in_p2}"
            assert in_m2[2] >= 1, f"tau=1 k(-2H) < 0 failed: {in_m2}"
            rec["diode_sign_flip_t2"] = {
                "plus_2H_gt_plus1_inertia": list(in_p2),
                "minus_2H_lt_0_inertia": list(in_m2),
            }
        out[f"tau_{tau}"] = rec
    return out


# =========================================================================
# SUITE 6: AST ZERO-FLOAT AUDIT
# =========================================================================
def suite6_zero_float_ast_audit():
    path = os.path.abspath(__file__)
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src)
    float_consts = 0
    float_calls = 0
    forbidden_imports = []
    forbidden_names = {"numpy", "scipy", "math", "cmath", "mpmath", "sympy", "decimal", "torch", "jax"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_consts += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            float_calls += 1
        elif isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in forbidden_names:
                    forbidden_imports.append(al.name)
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_names:
                forbidden_imports.append(node.module)
    assert float_consts == 0, f"Found {float_consts} float/complex constants!"
    assert float_calls == 0, f"Found {float_calls} float/complex calls!"
    assert not forbidden_imports, f"Found forbidden imports: {forbidden_imports}"
    return {
        "status": "ZERO_FLOAT_AST_CLEAN",
        "float_consts": float_consts,
        "float_calls": float_calls,
        "forbidden_imports": forbidden_imports,
        "source_sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
    }


def main():
    cert = {
        "arr_id": "ARR-2026-P957TBVHQ8QGJRH3",
        "record_id": "arr:record:8d766958-791f-4ff5-a737-f5c887084ecc",
        "suite1_bkm_metric_and_hyperbolic_law": suite1_bkm_metric_and_hyperbolic_law(),
        "suite2_optical_bloch_bkm_algebra": suite2_optical_bloch_bkm_algebra(),
        "suite3_global_vs_local_separation_exact_Q": suite3_global_vs_local_separation_exact_Q(),
        "suite4_tau_bochner_realizations": suite4_tau_bochner_realizations(),
        "suite5_direct_24x24_positive_curvature_R6_diode": suite5_direct_24x24_positive_curvature_R6_diode(),
        "suite6_ast_audit": suite6_zero_float_ast_audit(),
    }
    canonical = json.dumps(cert, sort_keys=True, separators=(",", ":")).encode("utf-8")
    cert["master_sha256"] = hashlib.sha256(canonical).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "c28_exact_certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print("ALL 6/6 ZERO-FLOAT Q(i) SUITES PASSED!", flush=True)
    print("AST AUDIT:", cert["suite6_ast_audit"]["status"], flush=True)
    print("MASTER SHA256:", cert["master_sha256"], flush=True)
    print("SUITE 3:", cert["suite3_global_vs_local_separation_exact_Q"], flush=True)
    print("SUITE 5:", cert["suite5_direct_24x24_positive_curvature_R6_diode"], flush=True)


if __name__ == "__main__":
    main()
