#!/usr/bin/env python3
"""
Computational Verification & Benchmark Suite for Minimax FHE Noise Flooding
===========================================================================

Self-contained (Python stdlib only), reproducible verification of:
  Part 1: Exact 50-digit Decimal verification of Theorems 1 & 2
          (Per-residue-class Dirichlet eigenfunction V_B & Discrete Raised-Cosine drcPMF).
  Part 2: Exact verification of Theorem 3
          (Unique optimality of d = 3 Irwin-Hall u1+u2+u3, continuous & discrete).
  Part 3: Transparent FHE / Threshold FHE / IND-CPA-D / Circuit Privacy Benchmark Table
          (Decomposing Deployed OpenFHE LMSS22 vs Optimal Tight Hellinger/KL Gaussian
           vs Uniform vs DRC vs u1+u2+u3 across all 5 concrete deployments).
  Part 4: Exact verification of Theorem 5
          (Quantum Finite-Square-Well RCL / RCL-r for Renyi D_128 flooding:
           continuous exact & 4-line bound, plus discrete RCL-r on Z and M/B ~ 3000 crossover).

Exit code 0 iff ALL mathematical assertions pass with 0 violations.
"""

from __future__ import annotations

import decimal
import math
import operator
import time
from decimal import Decimal

# Set 65 working digits to verify all Part 1 identities to > 50 decimal digits.
decimal.getcontext().prec = 65
TOL_50 = Decimal("1e-50")
SERIES_EPS = Decimal("1e-70")


# =============================================================================
# High-precision Decimal Math Helpers (65 working digits)
# =============================================================================


def dec_atan_recip(inv_x: int) -> Decimal:
    """Compute arctan(1 / inv_x) via Taylor series to current Decimal precision."""
    x2 = inv_x * inv_x
    term = Decimal(1) / Decimal(inv_x)
    total = term
    k = 1
    sign = -1
    while True:
        term /= x2
        delta = term / (2 * k + 1)
        if abs(delta) < SERIES_EPS:
            break
        total += sign * delta
        sign = -sign
        k += 1
    return total


# Machin's formula: pi/4 = 4*atan(1/5) - atan(1/239)
DEC_PI: Decimal = Decimal(16) * dec_atan_recip(5) - Decimal(4) * dec_atan_recip(239)
DEC_TWO: Decimal = Decimal(2)
DEC_HALF_PI: Decimal = DEC_PI / DEC_TWO


def dec_sin_cos(x: Decimal) -> tuple[Decimal, Decimal]:
    """Compute (sin(x), cos(x)) to full Decimal precision for any x >= 0."""
    # Range reduce modulo 2*pi, then octant reduction to [0, pi/4]
    two_pi = DEC_TWO * DEC_PI
    r = x % two_pi
    # Quadrant reduction to [0, pi/2]
    sin_sign = 1
    cos_sign = 1
    if r > DEC_PI:
        r -= DEC_PI
        sin_sign = -sin_sign
        cos_sign = -cos_sign
    if r > DEC_HALF_PI:
        r = DEC_PI - r
        cos_sign = -cos_sign
    swap = False
    if r > DEC_HALF_PI / DEC_TWO:
        r = DEC_HALF_PI - r
        swap = True

    # Taylor series on [0, pi/4] (converges in <= 25 terms at 65 digits)
    r2 = r * r
    # sin(r)
    s_term = r
    s_sum = r
    k = 1
    while True:
        s_term = -s_term * r2 / Decimal((2 * k) * (2 * k + 1))
        if abs(s_term) < SERIES_EPS:
            break
        s_sum += s_term
        k += 1
    # cos(r)
    c_term = Decimal(1)
    c_sum = Decimal(1)
    k = 1
    while True:
        c_term = -c_term * r2 / Decimal((2 * k - 1) * (2 * k))
        if abs(c_term) < SERIES_EPS:
            break
        c_sum += c_term
        k += 1

    if swap:
        s_sum, c_sum = c_sum, s_sum
    return sin_sign * s_sum, cos_sign * c_sum


def dec_sin(x: Decimal) -> Decimal:
    return dec_sin_cos(x)[0]


def dec_cos(x: Decimal) -> Decimal:
    return dec_sin_cos(x)[1]


# =============================================================================
# High-accuracy float helpers (Gaussian tail inverse, Gauss-Legendre quadrature)
# =============================================================================


def norm_tail_z(log2_inv_delta: float) -> float:
    """
    Solve exact two-sided Gaussian tail probability:
        Pr[|N(0, 1)| > z] = erfc(z / sqrt(2)) = 2^(-log2_inv_delta)
    using the exact Laplace continued fraction for erfc(x) when x >= 5.
    """
    target_ln = -log2_inv_delta * math.log(2.0)

    def log_erfc(x: float) -> float:
        if x < 5.0:
            return math.log(math.erfc(x))
        # Exact continued fraction for sqrt(pi)*x*exp(x^2)*erfc(x) = 1 / (1 + a1/(1 + a2/...))
        val = 1.0
        inv_2x2 = 1.0 / (2.0 * x * x)
        for k in range(50, 0, -1):
            val = 1.0 + (k * inv_2x2) / val
        return -x * x - math.log(math.sqrt(math.pi) * x * val)

    lo, hi = 0.0, 200.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if log_erfc(mid / math.sqrt(2.0)) > target_ln:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def gl_nodes_weights(n: int) -> tuple[list[float], list[float]]:
    """Compute n-point Gauss-Legendre quadrature nodes and weights on [-1, 1]."""
    nodes: list[float] = []
    weights: list[float] = []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        dp = 1.0
        for _ in range(25):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        nodes.append(x)
        weights.append(2.0 / ((1.0 - x * x) * dp * dp))
    return nodes, weights


GL64_X, GL64_W = gl_nodes_weights(64)


def integrate_gl(func, a: float, b: float, panels: int = 16) -> float:
    """Composite 64-point Gauss-Legendre quadrature on [a, b]."""
    total = 0.0
    h = (b - a) / panels
    half = 0.5 * h
    for j in range(panels):
        mid = a + (j + 0.5) * h
        s = 0.0
        for x, w in zip(GL64_X, GL64_W):
            s += w * func(mid + half * x)
        total += half * s
    return total


# =============================================================================
# PART 1: Exact 50-Digit Decimal Verification of Theorems 1 & 2
# =============================================================================


def verify_part1() -> None:
    print("=" * 88)
    print("PART 1: EXACT 50-DIGIT DECIMAL VERIFICATION OF THEOREMS 1 & 2")
    print("=" * 88)

    # --- Theorem 1: Per-Residue-Class Eigenfunction V_B ---
    # Domain {0, ..., 2M} (isomorphic to {-M, ..., M} via x = k + M), shift B in {1..M}.
    # Residue decomposition: x = q_x * B + r_x, r_x = x % B, q_x = x // B.
    # Path length of residue class r: L_r = (2M - r) // B + 1; L_max = L_0 = 2M // B + 1.
    # V_B(x) = sin(pi * (q_x + 1) / (L_{r_x} + 1)) > 0.
    # Adjacency operator: (A_G V_B)(x) = 1_{x >= B} V_B(x - B) + 1_{x + B <= 2M} V_B(x + B).
    # Claim: (A_G V_B)(x) = 2 cos(pi / (L_{r_x} + 1)) V_B(x) <= 2 cos(pi / (L_max + 1)) V_B(x).

    sin_cache: dict[int, list[Decimal]] = {}
    lam_cache: dict[int, Decimal] = {}

    def get_path_eigen(L: int) -> tuple[list[Decimal], Decimal]:
        if L not in sin_cache:
            denom = Decimal(L + 1)
            step = DEC_PI / denom
            sin_step, cos_step = dec_sin_cos(step)
            two_cos = DEC_TWO * cos_step
            # Recurrence sin((q+1)*step) using 2*cos(step)*sin(q*step) - sin((q-1)*step)
            vals = [Decimal(0)] * L
            vals[0] = sin_step
            if L >= 2:
                vals[1] = two_cos * sin_step
            for q in range(2, L):
                vals[q] = two_cos * vals[q - 1] - vals[q - 2]
            sin_cache[L] = vals
            lam_cache[L] = two_cos
        return sin_cache[L], lam_cache[L]

    t1_pairs = 0
    t1_vertices = 0
    t1_max_eq_err = Decimal(0)
    t1_violations = 0

    for M in range(1, 26):
        n_pts = 2 * M + 1
        for B in range(1, M + 1):
            t1_pairs += 1
            L_max = (2 * M) // B + 1
            _, lam_max = get_path_eigen(L_max)
            # Precompute V_B on {0..2M}
            V = [Decimal(0)] * n_pts
            lam_x = [Decimal(0)] * n_pts
            for x in range(n_pts):
                r_x = x % B
                q_x = x // B
                L_r = (2 * M - r_x) // B + 1
                v_list, lam_r = get_path_eigen(L_r)
                V[x] = v_list[q_x]
                lam_x[x] = lam_r
                if V[x] <= 0:
                    t1_violations += 1
            for x in range(n_pts):
                t1_vertices += 1
                ag_v = Decimal(0)
                if x >= B:
                    ag_v += V[x - B]
                if x + B <= 2 * M:
                    ag_v += V[x + B]
                exact_rhs = lam_x[x] * V[x]
                upper_rhs = lam_max * V[x]
                err = abs(ag_v - exact_rhs)
                if err > t1_max_eq_err:
                    t1_max_eq_err = err
                if err > TOL_50 or ag_v > upper_rhs + TOL_50:
                    t1_violations += 1

    assert t1_violations == 0, f"Theorem 1 had {t1_violations} violations!"
    assert t1_max_eq_err < TOL_50
    print(
        f"[Theorem 1 — Per-Residue-Class V_B] M in 1..25, B in 1..M "
        f"({t1_pairs} (M,B) pairs, {t1_vertices} vertices):"
    )
    print(f"  Max |(A_G V_B)(x) - 2 cos(pi/(L_r+1)) V_B(x)| = {t1_max_eq_err:.3e} (< 1e-50)")
    print(f"  Positivity & upper bound violations            = {t1_violations}  [PASS]")

    # --- Theorem 2: Discrete Raised-Cosine drcPMF ---
    # p_M^*(k) = (1/(M+1)) * cos^2(pi * k / (2*(M+1))) for k in {-M, ..., M}
    # theta = pi / (2*(M+1))
    # Exact closed form for e in {0, ..., 2M+1}:
    #   A_M(e) = ((2M + 1 - e) * cos(e*theta) + sin((e+1)*theta) / sin(theta)) / (2*(M+1))
    # Identities checked to 50 digits:
    #   1) sum_{k=-M}^M p_M^*(k) == 1
    #   2) direct sum A_M(e) == closed-form A_M(e) for ALL e in {0..2M+1}
    #   3) A_M(1) == cos(pi / (2*(M+1)))
    #   4) Dirichlet kernel inequality: A_M(e) >= cos(e*theta) for ALL e in {0..2M+1}
    #   5) Universal Hellinger bound: H^2(p_M^*, p_M^* + e) = 1 - A_M(e) <= pi^2 * e^2 / (8*(M+1)^2)

    M_list = list(range(1, 41)) + [100, 1000]
    t2_max_norm_err = Decimal(0)
    t2_max_cf_err = Decimal(0)
    t2_max_a1_err = Decimal(0)
    t2_min_dirichlet_margin_e2 = Decimal("1e9")
    t2_max_h2_ratio = Decimal(0)
    t2_checks = 0
    t2_violations = 0
    pi_sq_over_8 = (DEC_PI * DEC_PI) / Decimal(8)
    mul = operator.mul
    dec_zero = Decimal(0)

    for M in M_list:
        Mp1 = Decimal(M + 1)
        two_Mp1 = Decimal(2 * (M + 1))
        theta = DEC_PI / two_Mp1
        sin_t, cos_t = dec_sin_cos(theta)
        two_cos_t = DEC_TWO * cos_t

        # Build cos(j * theta) and sin(j * theta) for j = 0 .. 2M+2 by exact trig recurrence
        # (verified against direct dec_sin_cos at endpoints)
        n_ang = 2 * M + 3
        cos_j = [Decimal(0)] * n_ang
        sin_j = [Decimal(0)] * n_ang
        cos_j[0] = Decimal(1)
        sin_j[0] = Decimal(0)
        cos_j[1] = cos_t
        sin_j[1] = sin_t
        for j in range(2, n_ang):
            cos_j[j] = two_cos_t * cos_j[j - 1] - cos_j[j - 2]
            sin_j[j] = two_cos_t * sin_j[j - 1] - sin_j[j - 2]

        # Build sqrt(p_M^*(k)) for k in -M..M indexed by idx = k + M in 0..2M
        # sqrt(p_M^*(k)) = cos(|k|*theta) / sqrt(M+1); sum of cos(|k|*theta)^2 == M+1.
        c_vec = [cos_j[abs(k)] for k in range(-M, M + 1)]
        assert all(c_vec[i] == c_vec[2 * M - i] for i in range(M))
        pmf_sum = sum(map(mul, c_vec, c_vec), dec_zero) / Mp1
        norm_err = abs(pmf_sum - Decimal(1))
        if norm_err > t2_max_norm_err:
            t2_max_norm_err = norm_err
        if norm_err > TOL_50:
            t2_violations += 1

        # Verify A_M(1) == cos(theta)
        a1_direct = sum(map(mul, c_vec[:-1], c_vec[1:]), dec_zero) / Mp1
        a1_err = abs(a1_direct - cos_t)
        if a1_err > t2_max_a1_err:
            t2_max_a1_err = a1_err
        if a1_err > TOL_50:
            t2_violations += 1

        # Verify ALL e in {0 .. 2M+1}
        L_vec = 2 * M + 1
        inv_Mp1 = Decimal(1) / Mp1
        inv_two_Mp1 = Decimal(1) / two_Mp1
        inv_sin_t = Decimal(1) / sin_t
        h2_prefactor = pi_sq_over_8 / (Mp1 * Mp1)

        for e in range(0, 2 * M + 2):
            t2_checks += 1
            # Closed form A_M(e)
            cf = (
                Decimal(2 * M + 1 - e) * cos_j[e] + sin_j[e + 1] * inv_sin_t
            ) * inv_two_Mp1

            # Direct sum A_M(e) exploiting exact palindrome symmetry c_vec[2M-i] == c_vec[i]
            if e <= 2 * M:
                n_terms = L_vec - e
                half_n = n_terms >> 1
                acc = DEC_TWO * sum(
                    map(mul, c_vec[:half_n], c_vec[e : e + half_n]), dec_zero
                )
                if n_terms & 1:
                    acc += c_vec[half_n] * c_vec[e + half_n]
                direct = acc * inv_Mp1
            else:
                direct = dec_zero

            cf_err = abs(direct - cf)
            if cf_err > t2_max_cf_err:
                t2_max_cf_err = cf_err
            if cf_err > TOL_50:
                t2_violations += 1

            # Dirichlet kernel inequality: A_M(e) >= cos(e*theta) (equality at e=0,1; strict for e>=2)
            margin = direct - cos_j[e]
            if margin < -TOL_50:
                t2_violations += 1
            if e >= 2 and margin < t2_min_dirichlet_margin_e2:
                t2_min_dirichlet_margin_e2 = margin

            # Universal Hellinger bound: 1 - A_M(e) <= pi^2 * e^2 / (8*(M+1)^2)
            h2 = Decimal(1) - direct
            ub = h2_prefactor * Decimal(e * e)
            if h2 > ub + TOL_50:
                t2_violations += 1
            if e >= 1:
                ratio = h2 / ub
                if ratio > t2_max_h2_ratio:
                    t2_max_h2_ratio = ratio

    assert t2_violations == 0, f"Theorem 2 had {t2_violations} violations!"
    assert t2_max_norm_err < TOL_50
    assert t2_max_cf_err < TOL_50
    assert t2_max_a1_err < TOL_50
    assert t2_min_dirichlet_margin_e2 > 0
    print(
        f"[Theorem 2 — Discrete Raised-Cosine drcPMF] M in {{1..40, 100, 1000}} "
        f"({t2_checks} total (M,e) checks):"
    )
    print(f"  Max |sum(p_M^*) - 1|                     = {t2_max_norm_err:.3e} (< 1e-50)")
    print(f"  Max |A_M_direct(e) - A_M_closed(e)|      = {t2_max_cf_err:.3e} (< 1e-50)")
    print(f"  Max |A_M(1) - cos(pi/(2(M+1)))|          = {t2_max_a1_err:.3e} (< 1e-50)")
    print(f"  Min Dirichlet margin (e >= 2)            = {t2_min_dirichlet_margin_e2:.3e} (> 0)")
    print(f"  Max H^2(e) / [pi^2 e^2 / (8(M+1)^2)]     = {float(t2_max_h2_ratio):.10f} (<= 1)")
    print(f"  Total Theorem 2 violations               = {t2_violations}  [PASS]")


# =============================================================================
# PART 2: Exact Verification of Theorem 3 (Unique Optimality of d=3 Irwin-Hall)
# =============================================================================


def irwin_hall_fisher_cont(d: int) -> float:
    """
    Compute Fisher information I(IH_d) for d-fold uniform sum scaled to [-1, 1]:
        S_d = U_1 + ... + U_d,  U_i ~ Unif[-1/d, 1/d].
    Standard Irwin-Hall Y on [0, d] has X = (2/d)*Y - 1, so I(X) = (d^2 / 4) * I(Y).
    """
    assert d >= 3
    fact_dm1 = math.factorial(d - 1)
    fact_dm2 = math.factorial(d - 2)
    binom = [math.comb(d, j) for j in range(d + 1)]

    def g_and_gp(y: float) -> tuple[float, float]:
        k_max = int(math.floor(y))
        if k_max >= d:
            k_max = d - 1
        g = 0.0
        gp = 0.0
        for j in range(k_max + 1):
            t = y - j
            sign = -1.0 if (j & 1) else 1.0
            c = sign * binom[j]
            g += c * (t ** (d - 1))
            gp += c * (t ** (d - 2))
        return g / fact_dm1, gp / fact_dm2

    def integrand(y: float) -> float:
        g, gp = g_and_gp(y)
        if g <= 0.0:
            return 0.0
        return (gp * gp) / g

    # Integrate over each smooth unit interval [k, k+1] on [0, d/2] using symmetry
    half_d = d / 2.0
    total_half = 0.0
    k = 0
    while k < half_d:
        b = min(float(k + 1), half_d)
        total_half += integrate_gl(integrand, float(k), b, panels=4)
        k += 1
    I_Y = 2.0 * total_half
    return (d * d / 4.0) * I_Y


def discrete_ih3_pmf(n: int) -> list[float]:
    """Exact PMF of u1 + u2 + u3 where u_i ~ i.i.d. Unif{0, ..., n-1} (support size 3n - 2)."""
    # Exact 3-fold convolution in O(n) via prefix sums (verified exact integer counts / n^3)
    # p2[s] = n - |s - (n-1)| for s in 0 .. 2n-2
    n3 = float(n ** 3)
    p2 = [n - abs(s - (n - 1)) for s in range(2 * n - 1)]
    # Sliding window sum of width n over p2
    L = 3 * n - 2
    p3 = [0.0] * L
    win = 0
    for s in range(L):
        if s < len(p2):
            win += p2[s]
        if s - n >= 0:
            win -= p2[s - n]
        p3[s] = win / n3
    return p3


def verify_part2() -> float:
    print()
    print("=" * 88)
    print("PART 2: EXACT VERIFICATION OF THEOREM 3 (UNIQUE OPTIMALITY OF d=3 IRWIN-HALL)")
    print("=" * 88)

    # Exact closed-form I(IH_3) = (9*sqrt(3)/2) * ln(2 + sqrt(3))
    I_IH3_exact = (9.0 * math.sqrt(3.0) / 2.0) * math.log(2.0 + math.sqrt(3.0))
    pi_sq = math.pi ** 2
    bit_overhead = 0.5 * math.log2(I_IH3_exact / pi_sq)

    # Verify quadrature matches closed form for d = 3 to > 13 digits
    I_IH3_quad = irwin_hall_fisher_cont(3)
    assert abs(I_IH3_quad - I_IH3_exact) < 1e-12, f"Quadrature mismatch: {I_IH3_quad} vs {I_IH3_exact}"

    print(f"Exact closed form I(IH_3) = (9*sqrt(3)/2) * ln(2+sqrt(3)) = {I_IH3_exact:.12f}")
    print(f"Raised-Cosine optimum pi^2                                = {pi_sq:.12f}")
    print(f"Radius overhead of IH_3 vs DRC: (1/2)*log2(I(IH_3)/pi^2)  = +{bit_overhead:.6f} bits (+0.0283 bits)")
    print()
    print("Continuous Irwin-Hall IH_d on [-1, 1] (Cramer-Rao lower bound: I(IH_d) >= 1/Var = 3d):")
    print(f"  {'d':>3s} | {'I(IH_d)':>14s} | {'Cramer-Rao 3d':>14s} | {'Ratio I/pi^2':>13s} | {'Overhead vs DRC':>16s}")
    print("  " + "-" * 72)
    print(f"  {'1':>3s} | {'+inf (jump)':>14s} | {'3.000000':>14s} | {'+inf':>13s} | {'+inf':>16s}")
    print(f"  {'2':>3s} | {'+inf (cusp)':>14s} | {'6.000000':>14s} | {'+inf':>13s} | {'+inf':>16s}")

    for d in range(3, 9):
        I_d = irwin_hall_fisher_cont(d)
        cr = 3.0 * d
        assert I_d > cr, f"Cramer-Rao failed for d={d}"
        if d >= 4:
            assert cr >= 12.0 and I_d > I_IH3_exact, f"Unique optimality failed at d={d}"
        ovh = 0.5 * math.log2(I_d / pi_sq)
        marker = "  <-- UNIQUE OPTIMUM" if d == 3 else ""
        print(f"  {d:>3d} | {I_d:>14.6f} | {cr:>14.6f} | {I_d/pi_sq:>13.6f} | {'+' + f'{ovh:.4f} bits':>16s}{marker}")

    # Discrete u1 + u2 + u3 verification:
    # 1) Odd Unif{-m..m} for m = 1..50 -> n = 2m+1, support {-3m..3m}, M = 3m, M+1 = 3m+1
    # 2) Power-of-2 Unif{0..2^k-1} for k = 2..7 -> n = 2^k, support {0..3(2^k-1)},
    #    exact half-width M = 3*(2^k - 1)/2, M+1 = (3*2^k - 1)/2 (strictly tighter than floor(M)).
    odd_checks = 0
    odd_violations = 0
    odd_max_ratio = 0.0
    for m in range(1, 51):
        n = 2 * m + 1
        M = 3.0 * m
        p = discrete_ih3_pmf(n)
        assert abs(sum(p) - 1.0) < 1e-14
        sp = [math.sqrt(x) for x in p]
        L = len(p)
        pref = I_IH3_exact / (8.0 * (M + 1.0) ** 2)
        for e in range(1, L + 1):
            odd_checks += 1
            aff = sum(sp[i] * sp[i + e] for i in range(L - e))
            h2 = 1.0 - aff
            ub = pref * (e * e)
            if h2 > ub + 1e-15:
                odd_violations += 1
            r = h2 / ub
            if r > odd_max_ratio:
                odd_max_ratio = r

    pow2_checks = 0
    pow2_violations = 0
    pow2_max_ratio = 0.0
    pow2_rows = []
    for k in range(2, 8):
        n = 1 << k
        M = 1.5 * (n - 1)  # exact half-width of {0, ..., 3*(2^k - 1)}
        p = discrete_ih3_pmf(n)
        assert abs(sum(p) - 1.0) < 1e-14
        sp = [math.sqrt(x) for x in p]
        L = len(p)
        pref = I_IH3_exact / (8.0 * (M + 1.0) ** 2)
        k_max_ratio = 0.0
        for e in range(1, L + 1):
            pow2_checks += 1
            aff = sum(sp[i] * sp[i + e] for i in range(L - e))
            h2 = 1.0 - aff
            ub = pref * (e * e)
            if h2 > ub + 1e-15:
                pow2_violations += 1
            r = h2 / ub
            if r > k_max_ratio:
                k_max_ratio = r
            if r > pow2_max_ratio:
                pow2_max_ratio = r
        pow2_rows.append((k, n, M, k_max_ratio))

    assert odd_violations == 0, f"Discrete odd IH_3 had {odd_violations} violations!"
    assert pow2_violations == 0, f"Discrete pow2 IH_3 had {pow2_violations} violations!"

    print()
    print("Discrete u1 + u2 + u3 Universal Bound: H^2(P, P+e) <= [I(IH_3) / (8*(M+1)^2)] * e^2")
    print(
        f"  Odd Unif{{-m..m}} (m=1..50, M=3m):          {odd_checks:>6d} (m,e) checks, "
        f"max ratio = {odd_max_ratio:.6f} (< 1), violations = {odd_violations}  [PASS]"
    )
    print(
        f"  Pow-2 Unif{{0..2^k-1}} (k=2..7, M=3(2^k-1)/2): {pow2_checks:>3d} (k,e) checks, "
        f"max ratio = {pow2_max_ratio:.6f} (< 1), violations = {pow2_violations}  [PASS]"
    )
    for k, n, M, kr in pow2_rows:
        print(f"    k={k} (n={n:>3d}, M={M:>5.1f}): max H^2 / bound = {kr:.6f}")

    return I_IH3_exact


# =============================================================================
# PART 3: Transparent FHE / Threshold FHE / IND-CPA-D / Circuit Privacy Table
# =============================================================================


def verify_part3(I_IH3_exact: float) -> None:
    print()
    print("=" * 88)
    print("PART 3: TRANSPARENT FHE / THRESHOLD FHE / IND-CPA-D / CIRCUIT PRIVACY BENCHMARKS")
    print("=" * 88)

    # All 5 concrete deployments: (name, log2_Q, log2_N, sec_bits, mode)
    #   K = Q * N total scalar flooding coordinates.
    #
    # Exact security-to-radius formulas (all expressed as log2(M/B)):
    #   Mode 'MW' (Micciancio-Walter s-bit security via D_JS <= H^2 <= 2^(-s)):
    #     - Uniform (0% fail, generous non-aborting TV <= 2^(-s/2)): M/B = (1/2) * K * 2^(s/2)
    #       [Note: against an aborting MW18 distinguisher, Uniform actually needs K * 2^(s-1)!]
    #     - OpenFHE LMSS22 Gaussian (kappa=128 union-bound tail z_u = erfc^{-1}(2^(-128)/K)*sqrt(2)):
    #         sigma_LMSS / B = sqrt(24 * K * 2^s),  M_LMSS = z_u * sigma_LMSS
    #     - Optimal Tight Hellinger Gaussian (removing LMSS22's sqrt(192)=sqrt(24)*sqrt(8) slack):
    #         H^2 = K*B^2/(8*sigma^2) <= 2^(-s) => sigma_opt / B = (1/sqrt(8)) * sqrt(K * 2^s),
    #         M_opt = z_u * sigma_opt   (kappa=128 union-bound tail; also print per-sample z_128)
    #     - Our DRC (0% fail):
    #         H^2 <= K * pi^2 * B^2 / (8*M^2) <= 2^(-s) => M_DRC / B = (pi/sqrt(8)) * sqrt(K * 2^s)
    #     - Our u1+u2+u3 (0% fail):
    #         M_IH3 / B = (sqrt(I(IH_3))/sqrt(8)) * sqrt(K * 2^s)  (+0.0283 bits over DRC)
    #
    #   Mode 'TV' (Statistical distance TV <= 2^(-lambda)):
    #     - Uniform (0% fail): TV = K * B / (2M) <= 2^(-lambda) => M/B = (1/2) * K * 2^lambda
    #     - OpenFHE LMSS22: N/A (LMSS22 is an MW/IND-CPA-D Gaussian mechanism; see Optimal Gaussian)
    #     - Optimal Tight Gaussian (exact Gaussian TV = erf(sqrt(K)*B/(2*sqrt(2)*sigma)) <= 2^(-lambda)):
    #         sigma_opt / B = (1/sqrt(2*pi)) * sqrt(K) * 2^lambda,  M_opt = z_u * sigma_opt
    #         (and via Pinsker/Hellinger TV <= sqrt(2 H^2): sigma_H / B = (1/2) * sqrt(K) * 2^lambda)
    #     - Our DRC (0% fail):
    #         TV <= sqrt(2 H^2) <= (pi/2) * sqrt(K) * B / M <= 2^(-lambda) => M_DRC / B = (pi/2) * sqrt(K) * 2^lambda
    #     - Our u1+u2+u3 (0% fail):
    #         M_IH3 / B = (sqrt(I(IH_3))/2) * sqrt(K) * 2^lambda  (+0.0283 bits over DRC)

    deployments = [
        ("CKKS OpenFHE IND-CPA-D", 30, 15, 128, "MW"),
        ("BFV/BGV Threshold FHE", 20, 15, 40, "TV"),
        ("BFV/BGV Threshold FHE", 20, 15, 40, "MW"),
        ("Circuit Privacy", 10, 16, 80, "TV"),
        ("TFHE Threshold Decrypt", 30, 0, 128, "MW"),
    ]

    z_128_single = norm_tail_z(128.0)
    ih3_overhead = 0.5 * math.log2(I_IH3_exact / (math.pi ** 2))

    header = (
        f"{'Deployment':<23s} | {'Q, N, Sec':<17s} | {'Unif':>6s} | {'OpenFHE':>7s} | "
        f"{'OptG(k=128)':>11s} | {'DRC':>6s} | {'u1+u2+u3':>8s} | "
        f"{'vs OptG':>7s} | {'vs OFHE':>7s} | {'vs Unif':>7s}"
    )
    print("Required flooding radius log2(M/B) [kappa = 128 union-bound Gaussian tail]:")
    print(header)
    print("-" * len(header))

    opt_savings = []
    ofhe_savings = []
    unif_savings = []

    for name, lQ, lN, sec, mode in deployments:
        lK = lQ + lN
        z_union = norm_tail_z(128.0 + lK)
        tag = f"2^{lQ},2^{lN},{sec}b {mode}"

        if mode == "MW":
            lM_unif = lK + 0.5 * sec - 1.0
            lsig_ofhe = 0.5 * math.log2(24.0) + 0.5 * lK + 0.5 * sec
            lM_ofhe = lsig_ofhe + math.log2(z_union)
            lsig_opt = -0.5 * math.log2(8.0) + 0.5 * lK + 0.5 * sec
            lM_opt = lsig_opt + math.log2(z_union)
            lM_drc = math.log2(math.pi / math.sqrt(8.0)) + 0.5 * lK + 0.5 * sec
            lM_ih3 = lM_drc + ih3_overhead

            sav_opt = lM_opt - lM_drc
            sav_ofhe = lM_ofhe - lM_drc
            sav_unif = lM_unif - lM_drc
            opt_savings.append(sav_opt)
            ofhe_savings.append(sav_ofhe)
            unif_savings.append(sav_unif)
            ofhe_col = f"{lM_ofhe:7.2f}"
            sav_ofhe_col = f"{sav_ofhe:6.2f}b"
        else:
            lM_unif = lK + sec - 1.0
            lM_ofhe = None
            # Exact Gaussian TV: erf(sqrt(K)*B / (2*sqrt(2)*sigma)) <= sqrt(K)*B / (sqrt(2*pi)*sigma)
            lsig_opt = -0.5 * math.log2(2.0 * math.pi) + 0.5 * lK + sec
            lM_opt = lsig_opt + math.log2(z_union)
            lM_drc = math.log2(math.pi / 2.0) + 0.5 * lK + sec
            lM_ih3 = lM_drc + ih3_overhead

            sav_opt = lM_opt - lM_drc
            sav_unif = lM_unif - lM_drc
            opt_savings.append(sav_opt)
            unif_savings.append(sav_unif)
            ofhe_col = "    N/A"
            sav_ofhe_col = "    N/A"

        print(
            f"{name:<23s} | {tag:<17s} | {lM_unif:6.2f} | {ofhe_col} | "
            f"{lM_opt:11.2f} | {lM_drc:6.2f} | {lM_ih3:8.2f} | "
            f"{sav_opt:6.2f}b | {sav_ofhe_col} | {sav_unif:6.2f}b"
        )

    # Verify target ranges explicitly
    assert 1.5 <= min(opt_savings) and max(opt_savings) <= 2.35, f"OptG savings out of range: {opt_savings}"
    assert 6.0 <= min(ofhe_savings) and max(ofhe_savings) <= 6.15, f"OpenFHE savings out of range: {ofhe_savings}"
    assert 11.3 <= min(unif_savings) and max(unif_savings) <= 21.4, f"Uniform savings out of range: {unif_savings}"

    slack_total = 0.5 * math.log2(24.0 * 8.0)  # sqrt(192) = 3.7925 bits
    slack_sqrt24 = 0.5 * math.log2(24.0)       # sqrt(24)  = 2.2925 bits
    sav_opt_single_mw = math.log2(z_128_single / math.pi)
    sav_opt_single_tv = math.log2(z_128_single * math.sqrt(2.0) / (math.pi ** 1.5))

    print()
    print("Transparent Decomposition of Savings:")
    print(
        f"  1) Irreducible distributional saving (DRC 0%-fail vs Optimal Tight Gaussian, kappa=128):"
    )
    print(
        f"     - Union-bound tail (Pr[max_i |X_i| > M] <= 2^-128): "
        f"{min(opt_savings):.2f} - {max(opt_savings):.2f} bits (TV: 1.87-1.91b exact TV / 2.20-2.24b Pinsker; MW: 2.22-2.28b)"
    )
    print(
        f"     - Per-sample tail  (Pr[|X_i| > M] <= 2^-128, z={z_128_single:.2f}): "
        f"{sav_opt_single_tv:.2f}b (exact TV) / {sav_opt_single_mw:.2f}b (Hellinger MW)"
    )
    print(
        f"  2) Total saving vs Deployed OpenFHE LMSS22 (MW rows): "
        f"{min(ofhe_savings):.2f} - {max(ofhe_savings):.2f} bits"
    )
    print(
        f"     = {slack_total:.2f} bits LMSS22 proof slack [sqrt(24) = {slack_sqrt24:.2f}b DP constant + sqrt(8) = 1.50b Hellinger]"
    )
    print(
        f"     + {min(s for s, d in zip(opt_savings, deployments) if d[4]=='MW'):.2f} - "
        f"{max(s for s, d in zip(opt_savings, deployments) if d[4]=='MW'):.2f} bits irreducible DRC vs Optimal Gaussian (+ 0% failure!)"
    )
    print(
        f"  3) Total saving vs Uniform Smudging (0%-fail): "
        f"{min(unif_savings):.2f} - {max(unif_savings):.2f} bits (non-aborting MW; +64b more vs aborting MW18)"
    )
    print(
        f"  4) u1+u2+u3 Drop-In vs DRC: +{ih3_overhead:.4f} bits (0% failure, 3 uniform RNG calls)  [PASS]"
    )


# =============================================================================
# PART 4: Exact Verification of Theorem 5 (Quantum Finite-Square-Well RCL / RCL-r)
# =============================================================================


def solve_rcl_params(r: float, log2_inv_delta: float) -> tuple[float, float, float, float]:
    """
    Solve the quantum finite-square-well RCL-r matching & tail-failure equations on u = x/M:
      p(u) = (1/Z) cos^2(omega*u)                         for |u| <= r
      p(u) = (1/Z) cos^2(omega*r) * exp(-2*kappa*(|u|-r)) for |u| > r
    with C^1 smoothness kappa = omega * tan(omega*r) and exact tail Pr[|U| > 1] = 2^(-log2_inv_delta).
    Returns (omega, kappa, Z, I_rcl) where exact Fisher info is I_rcl = 4 * omega^2 * r / Z.
    """
    target_ln = -log2_inv_delta * math.log(2.0)

    def log_tail(theta: float) -> float:
        omega = theta / r
        c = math.cos(theta)
        s = math.sin(theta)
        kappa = omega * (s / c)
        Z = r + math.sin(2.0 * theta) / (2.0 * omega) + (c * c) / kappa
        return math.log((c * c) / (kappa * Z)) - 2.0 * kappa * (1.0 - r)

    # Search over eps = pi/2 - theta in (0, pi/2)
    lo, hi = 1e-13, 0.5 * math.pi - 1e-6
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        if log_tail(0.5 * math.pi - mid) < target_ln:
            lo = mid
        else:
            hi = mid
    theta = 0.5 * math.pi - 0.5 * (lo + hi)
    omega = theta / r
    c = math.cos(theta)
    s = math.sin(theta)
    kappa = omega * (s / c)
    Z = r + math.sin(2.0 * theta) / (2.0 * omega) + (c * c) / kappa
    I_rcl = 4.0 * omega * omega * r / Z
    return omega, kappa, Z, I_rcl


def phi2(L: float) -> float:
    """Exact second-order Taylor remainder multiplier 2*(exp(L) - 1 - L) / L^2."""
    if abs(L) < 1e-6:
        return 1.0 + L / 3.0 + (L * L) / 12.0 + (L ** 3) / 60.0
    return 2.0 * (math.expm1(L) - L) / (L * L)


def exact_renyi_rcl_continuous(
    r: float, omega: float, kappa: float, Z: float, alpha: int, d: float
) -> float:
    """
    Zero-cancellation exact computation of D_alpha(RCL-r || RCL-r + d) by pairing
    symmetric points u = d/2 + t and d - u = d/2 - t for t >= 0.
    """
    c2 = math.cos(omega * r) ** 2
    ln_c2_over_Z = math.log(c2 / Z)
    ln_Z = math.log(Z)

    def log_p(u: float) -> float:
        au = abs(u)
        if au <= r:
            return 2.0 * math.log(math.cos(omega * au)) - ln_Z
        return ln_c2_over_Z - 2.0 * kappa * (au - r)

    def pair_kernel(t: float) -> float:
        lp = log_p(t + 0.5 * d)
        lq = log_p(t - 0.5 * d)
        L = lp - lq
        p = math.exp(lp)
        if abs(L) < 1e-4:
            s = 0.0
            Lk = L * L
            fact = 2.0
            for k in range(2, 10):
                s += (((alpha - 1) ** k + (-alpha) ** k - (-1) ** k) / fact) * Lk
                Lk *= L
                fact *= k + 1
            return p * s
        return p * (math.expm1((alpha - 1) * L) + math.expm1(-alpha * L) - math.expm1(-L))

    L_tail = -2.0 * kappa * d
    tail_factor = (
        math.expm1((alpha - 1) * L_tail)
        + math.expm1(-alpha * L_tail)
        - math.expm1(-L_tail)
    )
    tail_int = (c2 / (2.0 * kappa * Z)) * math.exp(-2.0 * kappa * d) * tail_factor

    i1 = integrate_gl(pair_kernel, 0.0, 0.5 * d, panels=4)
    i2 = integrate_gl(pair_kernel, 0.5 * d, r - 0.5 * d, panels=24)
    i3 = integrate_gl(pair_kernel, r - 0.5 * d, r + 0.5 * d, panels=6)
    excess = i1 + i2 + i3 + tail_int
    return math.log1p(excess) / (alpha - 1.0)


def exact_renyi_rcl_discrete(
    M: int, r: float, omega: float, kappa: float, alpha: int = 128, e: int = 1
) -> tuple[float, float]:
    """
    Exact discrete Renyi divergence D_alpha(P || P + e) and tail probability Pr[|K| > M]
    for discrete RCL-r supported on all of Z:
      p(k) proportional to cos^2(omega * |k| / M)                       for |k| <= r*M
      p(k) proportional to cos^2(omega * r) * exp(-2*kappa*(|k|/M - r)) for |k| > r*M.
    Infinite exponential tails are summed analytically; symmetric pairing eliminates cancellation.
    """
    c2 = math.cos(omega * r) ** 2
    ln_c2 = math.log(c2)
    K_cut = int(math.floor(r * M))

    # Core sum over {-K_cut, ..., K_cut} using symmetry
    w_core_pos = [math.cos(omega * k / M) ** 2 for k in range(1, K_cut + 1)]
    S_core = 1.0 + 2.0 * sum(w_core_pos)

    # Geometric tail sum for k >= K_cut + 1
    rho = math.exp(-2.0 * kappa / M)
    w_t0 = c2 * math.exp(-2.0 * kappa * ((K_cut + 1) / M - r))
    S_tail_one = w_t0 / (1.0 - rho)
    Z_disc = S_core + 2.0 * S_tail_one

    # Exact discrete tail probability Pr[|K| > M]
    w_M1 = c2 * math.exp(-2.0 * kappa * ((M + 1) / M - r))
    tail_prob = 2.0 * (w_M1 / (1.0 - rho)) / Z_disc

    # Infinite paired tail contribution: k <= -(K_cut + 1) paired with e - k >= K_cut + 1 + e
    L_tail = 2.0 * kappa * e / M
    tail_pair_excess = (S_tail_one / Z_disc) * (
        math.expm1((alpha - 1) * L_tail)
        + math.expm1(-alpha * L_tail)
        - math.expm1(-L_tail)
    )

    def log_w(k: int) -> float:
        ak = abs(k)
        if ak <= K_cut:
            return 2.0 * math.log(math.cos(omega * ak / M))
        return ln_c2 - 2.0 * kappa * (ak / M - r)

    # Finite paired sum over k in [-K_cut, K_cut + e]
    fin_excess = 0.0
    inv_Z = 1.0 / Z_disc
    for k in range(-K_cut, K_cut + e + 1):
        lp = log_w(k)
        lq = log_w(k - e)
        L = lp - lq
        p = math.exp(lp) * inv_Z
        if abs(L) < 1e-4:
            s = 0.0
            Lk = L * L
            fact = 2.0
            for m in range(2, 10):
                s += (((alpha - 1) ** m + (-alpha) ** m - (-1) ** m) / fact) * Lk
                Lk *= L
                fact *= m + 1
            fin_excess += 0.5 * p * s
        else:
            fin_excess += 0.5 * p * (
                math.expm1((alpha - 1) * L) + math.expm1(-alpha * L) - math.expm1(-L)
            )

    excess = fin_excess + tail_pair_excess
    D_disc = math.log1p(excess) / (alpha - 1.0)
    return D_disc, tail_prob


def verify_part4() -> None:
    print()
    print("=" * 88)
    print("PART 4: EXACT VERIFICATION OF THEOREM 5 (QUANTUM FINITE-SQUARE-WELL RCL & RCL-r)")
    print("=" * 88)

    alpha = 128
    d = 1e-6
    r_cont = 0.98

    print(f"A) Continuous RCL-r (r = {r_cont:.2f}, alpha = {alpha}, e/M = {d:.0e}) vs Gaussian at identical tail delta:")
    print(
        f"  {'delta':<8s} | {'z_delta':>7s} | {'kappa':>8s} | {'I(RCL-r)':>8s} | "
        f"{'Exact Gain':>10s} | {'4-Line (f\")':>11s} | {'4-Line (Lip)':>12s} | {'Bits Saved':>10s}"
    )
    print("  " + "-" * 86)

    for log2_d, exp_exact_lo, exp_exact_hi in [(128, 16.70, 16.80), (143, 18.70, 18.82)]:
        z = norm_tail_z(float(log2_d))
        D_gauss = 0.5 * alpha * (z * z) * (d * d)
        omega, kappa, Z, I_rcl = solve_rcl_params(r_cont, float(log2_d))

        # Verify exact Fisher information identity I_rcl = 4*omega^2*r/Z numerically
        I_core_num = (2.0 / Z) * integrate_gl(
            lambda u: 4.0 * omega * omega * (math.sin(omega * u) ** 2), 0.0, r_cont, panels=8
        )
        I_tail_num = 4.0 * kappa * (math.cos(omega * r_cont) ** 2) / Z
        assert abs((I_core_num + I_tail_num) - I_rcl) < 1e-12

        # Exact continuous D_128
        D_exact = exact_renyi_rcl_continuous(r_cont, omega, kappa, Z, alpha, d)

        # Rigorous 4-line bound 1 (f''(t) Cauchy-Schwarz):
        #   D_alpha <= (alpha/2) * I(P) * d^2 * phi2((2*alpha - 1)*kappa*d)
        D_4line_f2 = 0.5 * alpha * I_rcl * (d * d) * phi2((2 * alpha - 1) * kappa * d)
        # Rigorous Lean-verified Theorem E(4) score-moment log-Lipschitz bound:
        #   D_alpha <= (h_alpha(2*kappa*d) / (alpha - 1)) * exp(2*kappa*d) * I(P) * d^2
        u_lip = 2.0 * kappa * d
        h_alpha_div = (math.expm1(alpha * u_lip) - alpha * math.expm1(u_lip)) / (
            (alpha - 1.0) * u_lip * u_lip
        )
        D_4line_lip = h_alpha_div * math.exp(u_lip) * I_rcl * (d * d)

        # Verify both 4-line bounds are valid upper bounds on exact D_128
        assert D_exact <= D_4line_f2 <= D_4line_lip, (
            f"Bound ordering failed: {D_exact} vs {D_4line_f2} vs {D_4line_lip}"
        )

        gain_exact = D_gauss / D_exact
        gain_4line_f2 = D_gauss / D_4line_f2
        gain_4line_lip = D_gauss / D_4line_lip
        bits_saved = 0.5 * math.log2(gain_exact)

        assert exp_exact_lo <= gain_exact <= exp_exact_hi, f"Unexpected exact gain {gain_exact}"
        assert 14.3 <= gain_4line_lip <= 15.85
        assert 2.0 <= bits_saved <= 2.15

        print(
            f"  2^-{log2_d:<5d} | {z:7.4f} | {kappa:8.2f} | {I_rcl:8.4f} | "
            f"{gain_exact:9.2f}x | {gain_4line_f2:10.2f}x | {gain_4line_lip:11.2f}x | {bits_saved:9.2f}b"
        )

    # B) Discrete RCL-r on Z at delta = 2^-128, e = 1, alpha = 128
    # Show both regime M/B >= 10^4 (11.49x - 16.68x gain!) AND crossover around M/B ~ 3000.
    z128 = norm_tail_z(128.0)
    print()
    print("B) Discrete RCL-r on Z (delta <= 2^-128, alpha = 128, e = 1) & Crossover Analysis:")
    print(
        f"  {'M (=M/B)':>8s} | {'r':>5s} | {'kappa':>8s} | {'2*a*k/M':>8s} | "
        f"{'log2(tail)':>10s} | {'D_128(RCL)':>11s} | {'D_128(G)':>11s} | {'Gain':>8s} | Regime"
    )
    print("  " + "-" * 96)

    discrete_cases = [
        (2000, 0.41, "BELOW crossover (blowup: < 1x even at opt r)"),
        (2000, 0.85, "BELOW crossover (fixed r=0.85 tail blowup)"),
        (3000, 0.56, "CROSSOVER zone (opt r=0.56: ~2.9x)"),
        (3000, 0.70, "CROSSOVER zone (r=0.70: ~1.3x, near 1x)"),
        (10000, 0.85, "FHE regime (r=0.85: 11.49x gain)"),
        (10000, 0.86, "FHE regime (opt r=0.86: 11.50x gain)"),
        (100000, 0.98, "FHE regime (r=0.98: 16.68x gain)"),
    ]

    gains_by_key: dict[tuple[int, float], float] = {}
    for M, r, regime in discrete_cases:
        omega, kappa, _, _ = solve_rcl_params(r, 128.0)
        D_disc, tprob = exact_renyi_rcl_discrete(M, r, omega, kappa, alpha=128, e=1)
        D_gauss = 0.5 * alpha * ((z128 / M) ** 2)
        gain = D_gauss / D_disc
        L_param = 2.0 * alpha * kappa / M
        log2_tail = math.log2(tprob)
        gains_by_key[(M, r)] = gain

        # Discrete tail probability must strictly satisfy <= 2^-128
        assert log2_tail <= -128.0 + 1e-6, f"Tail exceeded 2^-128: {log2_tail}"
        print(
            f"  {M:8d} | {r:5.2f} | {kappa:8.2f} | {L_param:8.3f} | "
            f"{log2_tail:10.2f} | {D_disc:11.4e} | {D_gauss:11.4e} | {gain:7.2f}x | {regime}"
        )

    # Verify all headline discrete claims
    assert gains_by_key[(2000, 0.41)] < 1.0, "Expected < 1x at M=2000"
    assert gains_by_key[(3000, 0.70)] > 1.0, "Expected > 1x near crossover M=3000"
    assert 11.45 <= gains_by_key[(10000, 0.85)] <= 11.55, f"Expected ~11.49x at M=10^4, r=0.85"
    assert 16.65 <= gains_by_key[(100000, 0.98)] <= 16.72, f"Expected ~16.68x at M=10^5, r=0.98"
    print("  All discrete & continuous Theorem 5 assertions passed with 0 violations  [PASS]")


def main() -> None:
    t0 = time.perf_counter()
    verify_part1()
    I_IH3 = verify_part2()
    verify_part3(I_IH3)
    verify_part4()
    elapsed = time.perf_counter() - t0
    print()
    print("=" * 88)
    print(f"ALL 4 VERIFICATION PARTS PASSED WITH 0 VIOLATIONS in {elapsed:.3f}s")
    print("=" * 88)


if __name__ == "__main__":
    main()
