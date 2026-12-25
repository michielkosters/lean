#!/usr/bin/env python3
"""
verify_ring_sumcheck.py
=======================
Self-contained, exact-rational computational verification and benchmark suite for
Paper 3: Hensel-Hasse Dynamic Programming, Universal MGF Bounds, the d = q
Valuation-Dropping Phase Transition, CRT Factorization, and Concrete Z_{2^64}
Modulus-Lifted SNARK Benchmarks.

Dependencies: Python 3 standard library only (fractions, math, time, functools).
All DP values, brute-force optima, witnesses, and CRT checks use exact rational
arithmetic (`fractions.Fraction`).
"""

from fractions import Fraction
from functools import lru_cache
import math
import time


# =============================================================================
# Core Exact Rational Utilities & Hensel-Hasse Dynamic Program
# =============================================================================

def val_p(x: int, p: int, k: int) -> int:
    """p-adic valuation truncated at k for x in Z / p^k Z."""
    x %= (p ** k)
    if x == 0:
        return k
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def partitions_at_most(d: int, max_s: int, exact_sum: bool = False):
    """
    Return all non-increasing positive-integer tuples (m_1, ..., m_s) with
    s <= max_s and sum(m_i) <= d (or == d if exact_sum=True).
    """
    res = []
    if not exact_sum or d == 0:
        res.append(())

    def rec(rem_d: int, rem_s: int, max_m: int, cur: tuple):
        if rem_s == 0 or rem_d == 0:
            return
        for m in range(min(rem_d, max_m), 0, -1):
            nxt = cur + (m,)
            if not exact_sum or rem_d - m == 0:
                res.append(nxt)
            rec(rem_d - m, rem_s - 1, m, nxt)

    rec(d, max_s, d, ())
    return res


def phi_dp_exact(t: int, d: int, phi: tuple, q: int, capped: bool = False,
                 exact_sum_only: bool = False):
    """
    Exact rational Hensel-Hasse DP:
      - capped=False -> Phi_t(d, phi; q)
      - capped=True  -> Phi_t^{cap}(d, phi; q) (restricts top-level s <= q - 1)
    phi is a tuple of length t + 1 representing a non-decreasing payoff on {0..t}.
    Returns (opt_value: Fraction, opt_partition: tuple[int, ...]).
    """
    assert len(phi) == t + 1
    if t == 0 or d == 0:
        return phi[0], ()

    @lru_cache(maxsize=None)
    def solve_uncapped(rem: int, deg: int, offset: int):
        if rem == 0 or deg == 0:
            return phi[offset], ()
        max_s = min(q, deg)
        best_val = Fraction(-1)
        best_part = ()
        for part in partitions_at_most(deg, max_s, exact_sum=exact_sum_only):
            s = len(part)
            val = Fraction(q - s, q) * phi[offset]
            for m in part:
                c = min(m, rem)
                sub_val, _ = solve_uncapped(rem - c, m, offset + c)
                val += Fraction(1, q) * sub_val
            if val > best_val:
                best_val = val
                best_part = part
        return best_val, best_part

    if not capped:
        return solve_uncapped(t, d, 0)

    max_s = min(q - 1, d)
    best_val = Fraction(-1)
    best_part = ()
    for part in partitions_at_most(d, max_s, exact_sum=exact_sum_only):
        s = len(part)
        val = Fraction(q - s, q) * phi[0]
        for m in part:
            c = min(m, t)
            sub_val, _ = solve_uncapped(t - c, m, c)
            val += Fraction(1, q) * sub_val
        if val > best_val:
            best_val = val
            best_part = part
    return best_val, best_part


def poly_mul_mod(a: list, b: list, mod: int) -> list:
    """Multiply two polynomials over Z / mod Z (coeff[i] is coeff of X^i)."""
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % mod
    return res


def poly_pow_linear_mod(alpha: int, exp: int, mod: int) -> list:
    """Return coefficients of (X - alpha)^exp mod mod."""
    res = [1]
    base = [(-alpha) % mod, 1 % mod]
    for _ in range(exp):
        res = poly_mul_mod(res, base, mod)
    return res


def poly_eval_mod(coeffs: list, x: int, mod: int) -> int:
    """Evaluate polynomial at x modulo mod via Horner's method."""
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % mod
    return acc


def build_monic_witness(p: int, t: int, d: int, phi: tuple, capped: bool = False):
    """
    Construct an explicit full-degree-saturated monic product polynomial
    f(X) in Z_{p^t}[X] of EXACT degree d (leading coeff 1) achieving
    Phi_t(d, phi; p) (or Phi_t^{cap}(d, phi; p) with f(0)+f(1) != 0 mod p).
    """
    mod = p ** t
    if t == 0:
        return [0] * d + [1]
    if d == 0:
        return [1 % mod]

    # Assert Full-Degree Saturation: exact-sum partitions achieve the same optimum
    opt_all, _ = phi_dp_exact(t, d, phi, p, capped=capped, exact_sum_only=False)
    opt_sat, part = phi_dp_exact(t, d, phi, p, capped=capped, exact_sum_only=True)
    assert opt_all == opt_sat, f"Full-degree saturation failed: {opt_all} != {opt_sat}"
    assert sum(part) == d and len(part) >= 1

    s = len(part)
    if capped:
        # Pick alpha_1 = 1, alpha_2..alpha_s in {2..p-1}; excludes 0, includes 1.
        # Guarantees f(0) != 0 mod p and f(1) == 0 mod p => f(0)+f(1) != 0 mod p.
        assert s <= p - 1
        roots = [1] + list(range(2, s + 1))
    else:
        assert s <= p
        roots = list(range(s))

    prod = [1 % mod]
    for alpha, m in zip(roots, part):
        if m >= t:
            g_i = poly_pow_linear_mod(alpha, m, mod)
        else:
            sub_phi = phi[m:]
            tilde_g = build_monic_witness(p, t - m, m, sub_phi, capped=False)
            assert len(tilde_g) == m + 1 and tilde_g[m] % (p ** (t - m)) == 1
            # Lift g_i(X) = sum_{j=0}^m (p^{m-j} * a_j) * (X - alpha)^j mod p^t
            g_i = [0] * (m + 1)
            for j in range(m + 1):
                aj = 1 if j == m else tilde_g[j]
                scale = (pow(p, m - j) * aj) % mod
                lin_pow = poly_pow_linear_mod(alpha, j, mod)
                for idx, coeff in enumerate(lin_pow):
                    g_i[idx] = (g_i[idx] + scale * coeff) % mod
        assert len(g_i) == m + 1 and g_i[m] == 1
        prod = poly_mul_mod(prod, g_i, mod)

    assert len(prod) == d + 1 and prod[d] == 1
    if capped:
        s01 = (poly_eval_mod(prod, 0, mod) + poly_eval_mod(prod, 1, mod)) % p
        assert s01 != 0, f"Capped witness violated f(0)+f(1) != 0 mod {p}"
    return prod


def eval_expected_payoff(coeffs: list, p: int, k: int, phi: tuple) -> Fraction:
    """Exact E_{r <- Z_{p^k}}[phi(v_p(f(r)))]."""
    mod = p ** k
    vtab = [val_p(x, p, k) for x in range(mod)]
    tot = Fraction(0)
    for r in range(mod):
        tot += phi[vtab[poly_eval_mod(coeffs, r, mod)]]
    return tot / mod


def brute_force_primitive_max(p: int, k: int, d: int, payoffs: dict):
    """
    Enumerate ALL primitive polynomials f in Z_{p^k}[X]_{<= d} in a single pass,
    returning dicts:
      - max_uncap[name]: max E[phi(v_p(f(r)))] over all primitive f
      - max_cap[name]:   max E[phi(v_p(f(r)))] over all f with f(0)+f(1) != 0 mod p
    """
    mod = p ** k
    vtab = [val_p(x, p, k) for x in range(mod)]
    pows = [[pow(r, j, mod) for r in range(mod)] for j in range(d + 1)]
    names = list(payoffs.keys())
    max_uncap = {name: Fraction(-1) for name in names}
    max_cap = {name: Fraction(-1) for name in names}

    evals = [0] * mod
    prim_count = 0
    cap_count = 0

    def rec(j: int, any_unit_hi: bool, sum_hi_mod_p: int):
        nonlocal prim_count, cap_count
        if j == 0:
            for c0 in range(mod):
                c0_unit = (c0 % p != 0)
                if not (any_unit_hi or c0_unit):
                    continue
                prim_count += 1
                is_capped = ((2 * c0 + sum_hi_mod_p) % p != 0)
                if is_capped:
                    cap_count += 1
                # Count histogram of valuations once for all payoffs!
                hist = [0] * (k + 1)
                for r in range(mod):
                    hist[vtab[(evals[r] + c0) % mod]] += 1
                for name in names:
                    phi = payoffs[name]
                    tot = Fraction(0)
                    for v, cnt in enumerate(hist):
                        if cnt:
                            tot += cnt * phi[v]
                    val = tot / mod
                    if val > max_uncap[name]:
                        max_uncap[name] = val
                    if is_capped and val > max_cap[name]:
                        max_cap[name] = val
            return

        pj = pows[j]
        for cj in range(mod):
            if cj != 0:
                for r in range(mod):
                    evals[r] = (evals[r] + cj * pj[r]) % mod
            rec(j - 1, any_unit_hi or (cj % p != 0), (sum_hi_mod_p + cj) % p)
            if cj != 0:
                for r in range(mod):
                    evals[r] = (evals[r] - cj * pj[r]) % mod

    rec(d, False, 0)
    return max_uncap, max_cap, prim_count, cap_count


# =============================================================================
# Multi-Round Exact Rational DP (Fast Bottom-Up Version)
# =============================================================================

def multi_round_dp_exact(k: int, degs: tuple, q: int, v0: int = 0,
                         capped: bool = True) -> Fraction:
    """
    Exact rational multi-round DP over a chain ring with nilpotency index k,
    residue field size q, degree schedule degs = (d_1, ..., d_m), initial
    valuation v0 (so t = k - v0).
      - capped=True:  W_cap (exact Sumcheck soundness when all d_i <= q)
      - capped=False: uncapped adaptive SZ DP (valid upper bound for ALL d_i)
    Uses exact `fractions.Fraction` arithmetic.
    """
    t = k - v0
    if t <= 0:
        return Fraction(1)
    max_d = max(degs)
    q_inv = Fraction(1, q)
    parts_uncap = {deg: partitions_at_most(deg, min(q, deg))
                   for deg in range(1, max_d + 1)}
    parts_cap_map = {deg: partitions_at_most(deg, min(q - 1, deg))
                     for deg in set(degs)}

    phi = [Fraction(0)] * t + [Fraction(1)]
    for d in reversed(degs):
        # Compute uncapped table F[v][deg] = Phi_{t-v}(deg, phi[v:]; q)
        F = [[Fraction(0)] * (d + 1) for _ in range(t + 1)]
        for deg in range(d + 1):
            F[t][deg] = phi[t]
        for v in range(t - 1, -1, -1):
            F[v][0] = phi[v]
            for deg in range(1, d + 1):
                best = phi[v]
                for part in parts_uncap[deg]:
                    s = len(part)
                    val = Fraction(q - s, q) * phi[v]
                    for mi in part:
                        nv = t if v + mi >= t else v + mi
                        val += q_inv * F[nv][mi]
                    if val > best:
                        best = val
                F[v][deg] = best

        if not capped:
            phi = [F[v][d] for v in range(t + 1)]
        else:
            new_phi = [Fraction(0)] * (t + 1)
            new_phi[t] = phi[t]
            pc = parts_cap_map[d]
            for v in range(t - 1, -1, -1):
                best = phi[v]
                for part in pc:
                    s = len(part)
                    val = Fraction(q - s, q) * phi[v]
                    for mi in part:
                        nv = t if v + mi >= t else v + mi
                        val += q_inv * F[nv][mi]
                    if val > best:
                        best = val
                new_phi[v] = best
            phi = new_phi

    return phi[0]


def negbin_exact_d1(t: int, m: int, q: int) -> Fraction:
    """
    Exact closed-form Negative Binomial tail probability for d = 1:
      Pr[sum_{i=1}^m Geom_0(1 - 1/q) >= t]
      = Pr[Bin(t + m - 1, 1/q) >= t].
    """
    p = Fraction(1, q)
    one_minus_p = 1 - p
    n = t + m - 1
    tot = Fraction(0)
    for j in range(t, n + 1):
        tot += math.comb(n, j) * (p ** j) * (one_minus_p ** (n - j))
    return tot


def thm2_closed_form_bits(t: int, m: int, d: int, q: int) -> float:
    """
    Theorem 2 closed-form security (in bits, i.e., -log2(bound)) for homogeneous
    degree d over m rounds with remaining valuation gap t = k - v0 and residue
    field size q, subject to the exact saddle-point validity condition
    t * (q - 1) >= m * d.
    """
    if t * (q - 1) < m * d:
        return 0.0
    log2_bound = (
        -(t / d) * math.log2(q)
        + m * math.log2(1.0 - 1.0 / q)
        + (t / d) * math.log2((t + m * d) / t)
        + m * math.log2((t + m * d) / (m * d))
    )
    return -log2_bound


def thm2_unconstrained_formula(t: int, m: int, d: int, q: int) -> float:
    """Unconstrained closed-form expression (invalid when t*(q-1) < m*d)."""
    return (
        (q ** (-t / d))
        * ((1.0 - 1.0 / q) ** m)
        * (((t + m * d) / t) ** (t / d))
        * (((t + m * d) / (m * d)) ** m)
    )


def product_mgf_best_bits(t: int, deg_counts: list, q: int) -> float:
    """
    Optimal security (in bits, -log2(bound)) from the heterogeneous-degree
    product MGF bound:
      min_{1 <= lam < q^(1/d_max)} (prod_j M(q, d_j, lam)^{m_j}) * lam^{-t}
    where deg_counts is a list of (d_j, m_j) pairs and M(q, d, lam) = (1 - 1/q) / (1 - lam^d / q).
    """
    d_max = max(d for d, _ in deg_counts)
    lo = 0.0
    hi = math.log(q) / d_max - 1e-12
    log_num = math.log(1.0 - 1.0 / q)
    total_m = sum(m_j for _, m_j in deg_counts)

    def f(u: float) -> float:
        lam = math.exp(u)
        val = total_m * log_num - t * u
        for d_j, m_j in deg_counts:
            ld = lam ** d_j
            if ld >= q:
                return 1e300
            val -= m_j * math.log(1.0 - ld / q)
        return val / math.log(2.0)

    gr = (math.sqrt(5.0) - 1.0) / 2.0
    a, b = lo, hi
    c = b - gr * (b - a)
    d_pt = a + gr * (b - a)
    fc, fd = f(c), f(d_pt)
    for _ in range(120):
        if fc < fd:
            b, d_pt, fd = d_pt, c, fc
            c = b - gr * (b - a)
            fc = f(c)
        else:
            a, c, fc = c, d_pt, fd
            d_pt = a + gr * (b - a)
            fd = f(d_pt)
    u_opt = 0.5 * (a + b)
    best_log2 = min(f(0.0), f(u_opt))
    return max(0.0, -best_log2)


def frac_to_sec_bits(p: Fraction) -> float:
    """Exact -log2(p) for positive Fraction p without float underflow."""
    assert p > 0
    return -(math.log2(p.numerator) - math.log2(p.denominator))


# =============================================================================
# Exact Brute-Force Actual Sumcheck Solver (Allows Valuation-Dropping!)
# =============================================================================

def exact_1round_actual_sumcheck_bf(p: int, k: int, d: int, phi: list):
    """
    Exact brute-force max E[phi(v_p(e(r)))] over ALL e in Z_{p^k}[X]_{<= d}
    with e(0) + e(1) = delta != 0 (NO restriction on v_p(e); valuation-dropping
    is fully allowed). Also verifies unit-scaling invariance across all delta.
    Returns list best[0..k-1] indexed by v0 = v_p(delta).
    """
    mod = p ** k
    vtab = [val_p(x, p, k) for x in range(mod)]
    pows = [[pow(r, j, mod) for r in range(mod)] for j in range(d + 1)]
    # Exact integer scaling of phi for fast inner loop without Fraction overhead
    denom = 1
    for x in phi:
        denom = math.lcm(denom, x.denominator)
    phi_int = [int(x * denom) for x in phi]
    best_by_delta = [-1] * mod
    evals = [0] * mod

    def rec(j: int, sum_hi: int):
        if j == 0:
            for c0 in range(mod):
                s = (2 * c0 + sum_hi) % mod
                if s == 0:
                    continue
                tot = 0
                for r in range(mod):
                    tot += phi_int[vtab[(evals[r] + c0) % mod]]
                if tot > best_by_delta[s]:
                    best_by_delta[s] = tot
            return
        pj = pows[j]
        for cj in range(mod):
            if cj != 0:
                for r in range(mod):
                    evals[r] = (evals[r] + cj * pj[r]) % mod
            rec(j - 1, (sum_hi + cj) % mod)
            if cj != 0:
                for r in range(mod):
                    evals[r] = (evals[r] - cj * pj[r]) % mod

    rec(d, 0)

    # Verify unit-scaling invariance: all delta with same v_p(delta) have identical optimum
    best = [Fraction(-1)] * k
    scale = denom * mod
    for s in range(1, mod):
        v0 = vtab[s]
        val = Fraction(best_by_delta[s], scale)
        if best[v0] == -1:
            best[v0] = val
        else:
            assert best[v0] == val, (
                f"Unit-scaling invariance failed for s={s}, v0={v0}"
            )
    return best


def exact_multi_round_actual_sumcheck_bf(p: int, k: int, degs: tuple, v0: int = 0):
    """Exact multi-round actual Sumcheck winning probability via brute force."""
    phi = [Fraction(1) if v == k else Fraction(0) for v in range(k + 1)]
    for d in reversed(degs):
        res = exact_1round_actual_sumcheck_bf(p, k, d, phi)
        phi = res + [Fraction(1)]
    return phi[v0], phi


# =============================================================================
# Exact All-Degree Adaptive Sumcheck DP (PhiAt0, PhiSum, W_exact)
# =============================================================================

def W_exact_dp(k: int, degs: tuple, q: int, v0: int = 0) -> Fraction:
    """
    Exact rational all-degree adaptive Sumcheck DP W_exact(q, k, degs, v0),
    valid for ALL degree schedules d_i >= 1 (including the d_i > q valuation-dropping
    phase!). Uses exact integer-scaled arithmetic matching Lean's `W_exact` / `PhiSum` / `PhiAt0`.
    """
    if v0 >= k:
        return Fraction(1)
    q_inv = Fraction(1, q)
    phi = [Fraction(0)] * k + [Fraction(1)]
    is_pow2 = (q == 2)

    for round_idx, d in enumerate(reversed(degs)):
        if d <= q:
            # By Theorem C, PhiSum == PhiCap whenever 1 <= d <= q
            max_s = min(q, d)
            F = [[Fraction(0)] * (d + 1) for _ in range(k + 1)]
            for deg in range(d + 1):
                F[k][deg] = phi[k]
            PC_d = [Fraction(0)] * (k + 1)
            PC_d[k] = phi[k]
            for v in range(k - 1, -1, -1):
                pv = phi[v]
                F[v][0] = pv
                gains = [Fraction(0)] + [F[k if v + c >= k else v + c][c] - pv for c in range(1, d + 1)]
                bg = [[Fraction(0)] * (d + 1) for _ in range(max_s + 1)]
                for s in range(1, max_s + 1):
                    prev_s = bg[s - 1]
                    cur_s = bg[s]
                    for rem in range(1, d + 1):
                        best = prev_s[rem]
                        for c in range(1, rem + 1):
                            val = gains[c] + prev_s[rem - c]
                            if val > best:
                                best = val
                        cur_s[rem] = best
                for deg in range(1, d + 1):
                    F[v][deg] = pv + bg[min(q, deg)][deg] * q_inv
                PC_d[v] = pv + bg[min(q - 1, d)][d] * q_inv
            phi = PC_d
            continue

        denom = 1
        for x in phi:
            denom = math.lcm(denom, x.denominator)
        S_scale = denom * (q ** k)
        phi_i = [int(x * S_scale) for x in phi]
        max_s = min(q, d)

        F_i = [[0] * (d + 1) for _ in range(k + 1)]
        for deg in range(d + 1):
            F_i[k][deg] = phi_i[k]
        BG_i = [None] * (k + 1)
        for v in range(k - 1, -1, -1):
            pv = phi_i[v]
            F_i[v][0] = pv
            gains = [0] + [F_i[k if v + c >= k else v + c][c] - pv for c in range(1, d + 1)]
            bg = [[0] * (d + 1) for _ in range(max_s + 1)]
            for s in range(1, max_s + 1):
                prev_s = bg[s - 1]
                cur_s = bg[s]
                for rem in range(1, d + 1):
                    best = prev_s[rem]
                    for c in range(1, rem + 1):
                        val = gains[c] + prev_s[rem - c]
                        if val > best:
                            best = val
                    cur_s[rem] = best
            BG_i[v] = bg
            if is_pow2:
                for deg in range(1, d + 1):
                    F_i[v][deg] = pv + (bg[2 if deg >= 2 else deg][deg] >> 1)
            else:
                for deg in range(1, d + 1):
                    F_i[v][deg] = pv + bg[min(q, deg)][deg] // q

        PC_i = [[0] * (d + 1) for _ in range(k + 1)]
        for deg in range(d + 1):
            PC_i[k][deg] = phi_i[k]
        for v in range(k):
            pv = phi_i[v]
            PC_i[v][0] = pv
            bg_v = BG_i[v]
            if is_pow2:
                bg1 = bg_v[1]
                for deg in range(1, d + 1):
                    PC_i[v][deg] = pv + (bg1[deg] >> 1)
            else:
                for deg in range(1, d + 1):
                    PC_i[v][deg] = pv + bg_v[min(q - 1, deg)][deg] // q

        new_phi_i = [0] * (k + 1)
        new_phi_i[k] = phi_i[k]
        w_list = [v0] if round_idx == len(degs) - 1 else range(k)
        s_qm1 = min(q - 1, d)
        s_qm2 = min(q - 2, d)
        qm1 = q - 1
        qm2 = q - 2
        phik = phi_i[k]

        if is_pow2 and d == 3:
            for w in w_list:
                pw = phi_i[w]
                a1 = PC_i[w][1]
                a2_next = PC_i[w][2]
                best_sum = PC_i[w][3]
                a2_arr = [0] * (w + 1)
                a2_arr[w] = a2_next
                for u in range(w - 1, -1, -1):
                    pu = phi_i[u]
                    vc2 = pw
                    if u + 2 <= w:
                        t2 = a2_arr[u + 2]
                        if t2 > vc2:
                            vc2 = t2
                    c_a2 = (pu + BG_i[u][1][1] + a1) >> 1
                    if c_a2 > a2_next:
                        a2_next = c_a2
                    c_a2b = (pu + vc2) >> 1
                    if c_a2b > a2_next:
                        a2_next = c_a2b
                    a2_arr[u] = a2_next
                    f1 = phik if u + 1 >= k else F_i[u + 1][1]
                    f2 = phik if u + 2 >= k else F_i[u + 2][2]
                    s1 = (f1 + (vc2 if vc2 > a1 else a1)) >> 1
                    if s1 > best_sum:
                        best_sum = s1
                    s2 = (f2 + a1) >> 1
                    if s2 > best_sum:
                        best_sum = s2
                new_phi_i[w] = best_sum
        else:
            for w in w_list:
                A_w = [[0] * d for _ in range(w + 1)]
                for deg in range(d):
                    A_w[w][deg] = PC_i[w][deg]
                best_sum = PC_i[w][d]
                for base in range(w - 1, -1, -1):
                    p_base = phi_i[base]
                    bg_base = BG_i[base]
                    A_next = A_w[base + 1]
                    A_cur = A_w[base]
                    A_cur[0] = phi_i[w]
                    vc = [0] * d
                    lim_w = w - base
                    for c0 in range(1, d):
                        best_vc = -1
                        lim = c0 if c0 < lim_w else lim_w
                        for c in range(1, lim + 1):
                            deg_c = c0 if c == c0 else c - 1
                            v_cand = A_w[base + c][deg_c]
                            if v_cand > best_vc:
                                best_vc = v_cand
                        vc[c0] = best_vc
                    for deg in range(1, d):
                        best = A_next[deg]
                        for c0 in range(1, deg + 1):
                            rem = deg - c0
                            other_bg = bg_base[s_qm1 if s_qm1 < rem else rem][rem]
                            num = qm1 * p_base + other_bg + vc[c0]
                            cand = (num >> 1) if is_pow2 else (num // q)
                            if cand > best:
                                best = cand
                        A_cur[deg] = best
                    for c0 in range(1, d):
                        val0_free = phik if base + c0 >= k else F_i[base + c0][c0]
                        for c1 in range(1, d - c0 + 1):
                            rem = d - c0 - c1
                            other_bg = bg_base[s_qm2 if s_qm2 < rem else rem][rem] if q >= 3 else 0
                            num = qm2 * p_base + other_bg + val0_free + vc[c1]
                            cand = (num >> 1) if is_pow2 else (num // q)
                            if cand > best_sum:
                                best_sum = cand
                new_phi_i[w] = best_sum

        if round_idx == len(degs) - 1:
            return Fraction(new_phi_i[v0], S_scale)
        g_all = S_scale
        for val in new_phi_i:
            if val:
                g_all = math.gcd(g_all, val)
                if g_all == 1:
                    break
        den_red = S_scale // g_all
        phi = [Fraction(val // g_all, den_red) for val in new_phi_i]

    return phi[v0]


def phi_sum_single_round_dp(q: int, k: int, d: int, phi: tuple) -> list:
    """Single-round exact PhiSum(q, k, d, v0, phi) for all v0 in 0..k-1."""
    def shift(ph, kk, s):
        return (ph[kk],) if s >= kk else tuple(ph[min(kk, s + t)] for t in range(kk - s + 1))

    def bg_fn(s_max, rem, gfn):
        @lru_cache(maxsize=None)
        def rec(s, r):
            if s == 0 or r == 0:
                return Fraction(0)
            best = rec(s - 1, r)
            for c in range(1, r + 1):
                v = gfn(c) + rec(s - 1, r - c)
                if v > best:
                    best = v
            return best
        return rec(s_max, rem)

    @lru_cache(maxsize=None)
    def phi_at0(kk, dd, ww, ph):
        if ww >= kk:
            return ph[kk]
        if kk == 0 or dd == 0:
            return ph[ww]
        best, _ = phi_dp_exact(kk - ww, dd, shift(ph, kk, ww), q, capped=True)
        for u in range(ww):
            def og(c):
                val, _ = phi_dp_exact(max(0, kk - (u + c)), c, shift(ph, kk, u + c), q, capped=False)
                return val - ph[u]
            for c0 in range(1, dd + 1):
                ov = Fraction(q - 1, q) * ph[u] + bg_fn(q - 1, dd - c0, og) / q
                vc = Fraction(-1)
                for c in range(1, min(c0, ww - u) + 1):
                    deg_c = c0 if c == c0 else c - 1
                    v_c = phi_at0(kk - (u + c), deg_c, ww - (u + c), shift(ph, kk, u + c))
                    if v_c > vc:
                        vc = v_c
                cand = ov + vc / q
                if cand > best:
                    best = cand
        return best

    res = []
    for v0 in range(k):
        best, _ = phi_dp_exact(k - v0, d, shift(phi, k, v0), q, capped=True)
        for u in range(v0):
            def og(c):
                val, _ = phi_dp_exact(max(0, k - (u + c)), c, shift(phi, k, u + c), q, capped=False)
                return val - phi[u]
            for c0 in range(1, d):
                v0_free = phi[k] if u + c0 >= k else phi_dp_exact(k - (u + c0), c0, shift(phi, k, u + c0), q, capped=False)[0]
                for c1 in range(1, d - c0 + 1):
                    ov = Fraction(q - 2, q) * phi[u] + bg_fn(q - 2, d - c0 - c1, og) / q
                    vc = Fraction(-1)
                    for c in range(1, min(c1, v0 - u) + 1):
                        deg_c = c1 if c == c1 else c - 1
                        v_c = phi_at0(k - (u + c), deg_c, v0 - (u + c), shift(phi, k, u + c))
                        if v_c > vc:
                            vc = v_c
                    cand = ov + (v0_free + vc) / q
                    if cand > best:
                        best = cand
        res.append(best)
    return res


def exact_1round_actual_sumcheck_fpt_bf(p: int, k: int, d: int, phi: list):
    """Exact 1-round brute-force actual Sumcheck over equal-characteristic F_p[T]/(T^k)."""
    N = p ** k
    def to_vec(a):
        v = []
        for _ in range(k):
            v.append(a % p); a //= p
        return v
    def from_vec(v):
        res = 0
        for x in reversed(v):
            res = res * p + (x % p)
        return res
    vecs = [to_vec(a) for a in range(N)]
    vtab = [next((i for i in range(k) if vecs[a][i] != 0), k) for a in range(N)]
    add_tab = [[from_vec([(vecs[a][i] + vecs[b][i]) % p for i in range(k)]) for b in range(N)] for a in range(N)]
    sub_tab = [[from_vec([(vecs[a][i] - vecs[b][i]) % p for i in range(k)]) for b in range(N)] for a in range(N)]
    mul_tab = [[0] * N for _ in range(N)]
    for a in range(N):
        va = vecs[a]
        for b in range(N):
            vb = vecs[b]
            c = [0] * k
            for i in range(k):
                if va[i]:
                    for j in range(k - i):
                        c[i + j] = (c[i + j] + va[i] * vb[j]) % p
            mul_tab[a][b] = from_vec(c)
    pows = [[1] * N]
    for _ in range(d):
        prev = pows[-1]
        pows.append([mul_tab[prev[r]][r] for r in range(N)])
    denom = 1
    for x in phi:
        denom = math.lcm(denom, x.denominator)
    phi_int = [int(x * denom) for x in phi]
    best_by_delta = [-1] * N
    evals = [0] * N

    def rec(j, sum_hi):
        if j == 0:
            for c0 in range(N):
                s = add_tab[add_tab[c0][c0]][sum_hi]
                if s == 0:
                    continue
                tot = 0
                for r in range(N):
                    tot += phi_int[vtab[add_tab[evals[r]][c0]]]
                if tot > best_by_delta[s]:
                    best_by_delta[s] = tot
            return
        pj = pows[j]
        for cj in range(N):
            if cj:
                for r in range(N):
                    evals[r] = add_tab[evals[r]][mul_tab[cj][pj[r]]]
            rec(j - 1, add_tab[sum_hi][cj])
            if cj:
                for r in range(N):
                    evals[r] = sub_tab[evals[r]][mul_tab[cj][pj[r]]]
    rec(d, 0)
    best = [Fraction(-1)] * k
    scale = denom * N
    for s in range(1, N):
        v0 = vtab[s]
        val = Fraction(best_by_delta[s], scale)
        if best[v0] == -1:
            best[v0] = val
        else:
            assert best[v0] == val
    return best


def exact_crt_1round_bf(N: int, d: int):
    """
    Exact brute-force 1-round actual Sumcheck zero-probability over Z_N for
    every nonzero delta in {1..N-1}.
    """
    pows = [[pow(r, j, N) for r in range(N)] for j in range(d + 1)]
    best = [Fraction(-1)] * N
    evals = [0] * N

    def rec(j: int, sum_hi: int):
        if j == 0:
            for c0 in range(N):
                s = (2 * c0 + sum_hi) % N
                if s == 0:
                    continue
                zeros = sum(1 for r in range(N) if (evals[r] + c0) % N == 0)
                val = Fraction(zeros, N)
                if val > best[s]:
                    best[s] = val
            return
        pj = pows[j]
        for cj in range(N):
            if cj != 0:
                for r in range(N):
                    evals[r] = (evals[r] + cj * pj[r]) % N
            rec(j - 1, (sum_hi + cj) % N)
            if cj != 0:
                for r in range(N):
                    evals[r] = (evals[r] - cj * pj[r]) % N

    rec(d, 0)
    return best


# =============================================================================
# PART 1: Theorem 1 — Exact Verification of Phi_k, Phi_k^{cap}, & Saturation
# =============================================================================

def run_part1():
    print("=" * 84)
    print("PART 1: THEOREM 1 — EXACT HENSEL-HASSE DP (Phi_k, Phi_k^cap) & FULL-DEGREE SATURATION")
    print("=" * 84)

    test_cases = [(2, 3, 2), (2, 3, 3), (2, 4, 2), (3, 2, 2), (3, 3, 2)]
    total_checks = 0
    mismatches = 0

    print(
        f"{'(p,k,d)':>10s} | {'Payoff':>14s} | {'Phi_k (BF=DP=Wit)':>18s} | "
        f"{'Phi_k^cap (BF=DP=Wit)':>21s} | {'Status':>6s}"
    )
    print("-" * 84)

    for (p, k, d) in test_cases:
        # Choose rational lambda strictly inside (1, p^(1/d)) for exponential payoff
        if p == 2 and d == 2:
            lam = Fraction(5, 4)   # 1.25 < sqrt(2) ~= 1.414
        elif p == 2 and d == 3:
            lam = Fraction(6, 5)   # 1.20 < 2^(1/3) ~= 1.2599
        elif p == 3 and d == 2:
            lam = Fraction(3, 2)   # 1.50 < sqrt(3) ~= 1.732
        else:
            lam = Fraction(11, 10)

        payoffs = {
            "zero_ind": tuple(Fraction(1 if v == k else 0) for v in range(k + 1)),
            "linear_v": tuple(Fraction(v) for v in range(k + 1)),
            f"exp({lam})^v": tuple(lam ** v for v in range(k + 1)),
            "step(v>=1)": tuple(Fraction(1 if v >= 1 else 0) for v in range(k + 1)),
        }

        bf_uncap, bf_cap, prim_cnt, cap_cnt = brute_force_primitive_max(p, k, d, payoffs)
        expected_prim = (p ** k) ** (d + 1) - (p ** (k - 1)) ** (d + 1)
        assert prim_cnt == expected_prim

        for name, phi in payoffs.items():
            # Uncapped Phi_k
            dp_u, _ = phi_dp_exact(k, d, phi, p, capped=False)
            wit_u = build_monic_witness(p, k, d, phi, capped=False)
            wit_u_val = eval_expected_payoff(wit_u, p, k, phi)

            # Capped Phi_k^cap
            dp_c, _ = phi_dp_exact(k, d, phi, p, capped=True)
            wit_c = build_monic_witness(p, k, d, phi, capped=True)
            wit_c_val = eval_expected_payoff(wit_c, p, k, phi)

            ok_u = (bf_uncap[name] == dp_u == wit_u_val)
            ok_c = (bf_cap[name] == dp_c == wit_c_val)
            total_checks += 2
            if not (ok_u and ok_c):
                mismatches += 1
            assert ok_u, f"Uncapped mismatch {(p,k,d)} {name}: BF={bf_uncap[name]}, DP={dp_u}, Wit={wit_u_val}"
            assert ok_c, f"Capped mismatch {(p,k,d)} {name}: BF={bf_cap[name]}, DP={dp_c}, Wit={wit_c_val}"

            print(
                f"{str((p, k, d)):>10s} | {name:>14s} | {str(dp_u):>18s} | "
                f"{str(dp_c):>21s} | {'PASS':>6s}"
            )

    assert mismatches == 0
    print("-" * 84)
    print(f"Summary: {total_checks}/{total_checks} exact checks PASSED (0 mismatches); "
          f"all monic full-degree-saturated witnesses verified.\n")


# =============================================================================
# PART 2: Theorem 2 — Universal MGF Convexity & Closed-Form Bound
# =============================================================================

def run_part2():
    print("=" * 84)
    print("PART 2: THEOREM 2 — UNIVERSAL MGF CONVEXITY & CLOSED-FORM BOUND (t(q-1) >= md)")
    print("=" * 84)

    # 2A: Exact MGF bound E[lambda^{v_pi(f(r))}] <= (1 - 1/q) / (1 - lambda^d / q)
    mgf_cases = [
        (2, 3, 2, [Fraction(1), Fraction(6, 5), Fraction(5, 4), Fraction(11, 8)]),
        (2, 3, 3, [Fraction(1), Fraction(11, 10), Fraction(6, 5), Fraction(5, 4)]),
        (2, 4, 2, [Fraction(1), Fraction(6, 5), Fraction(5, 4), Fraction(11, 8)]),
        (3, 2, 2, [Fraction(1), Fraction(5, 4), Fraction(3, 2), Fraction(17, 10)]),
        (3, 3, 2, [Fraction(1), Fraction(5, 4), Fraction(3, 2), Fraction(17, 10)]),
        (5, 4, 3, [Fraction(1), Fraction(5, 4), Fraction(3, 2), Fraction(17, 10)]),
    ]

    print(
        f"{'(q,k,d)':>10s} | {'lambda':>7s} | {'Phi_k (Exact)':>16s} | "
        f"{'MGF Bound':>16s} | {'Slack':>10s} | {'Status':>6s}"
    )
    print("-" * 84)

    mgf_checks = 0
    for (q, k, d, lams) in mgf_cases:
        for lam in lams:
            assert lam >= 1 and lam ** d < q
            phi = tuple(lam ** v for v in range(k + 1))
            exact_mgf, _ = phi_dp_exact(k, d, phi, q, capped=False)
            bound = Fraction(q - 1, q) / (1 - (lam ** d) / q)
            assert exact_mgf <= bound, (
                f"MGF bound violated for {(q,k,d)} lam={lam}: {exact_mgf} > {bound}"
            )
            mgf_checks += 1
            if lam == lams[-1] or (q == 2 and k == 3 and lam == lams[2]):
                print(
                    f"{str((q, k, d)):>10s} | {str(lam):>7s} | {float(exact_mgf):>16.6f} | "
                    f"{float(bound):>16.6f} | {float(bound - exact_mgf):>10.6f} | {'PASS':>6s}"
                )

    print("-" * 84)
    print(f"Verified MGF bound across {mgf_checks} exact (q, k, d, lambda) instances (0 violations).")

    # 2B: Exact Boundary Counterexample when t(q-1) < md
    q, d, m, t = 2, 2, 1, 1
    assert t * (q - 1) < m * d
    u_star = Fraction(t, t + m * d)
    assert u_star == Fraction(1, 3) < Fraction(1, q)
    lam_star = math.sqrt(q * float(u_star))
    assert lam_star < 1.0
    formula_val = thm2_unconstrained_formula(t, m, d, q)
    exact_formula_closed = 3.0 * math.sqrt(6.0) / 8.0
    assert abs(formula_val - exact_formula_closed) < 1e-15
    assert abs(formula_val - 0.9185586535436918) < 1e-12
    assert formula_val < 1.0

    # Counterexample polynomial f(X) = X(X-1) over Z_2
    f_ce = [0, 1, 1]  # X^2 + X == X(X-1) mod 2
    vanish_prob = eval_expected_payoff(f_ce, 2, 1, (Fraction(0), Fraction(1)))
    assert vanish_prob == Fraction(1)

    print("\nBoundary Counterexample when t(q - 1) < md:")
    print(f"  Parameters: q={q}, d={d}, m={m}, t={t}  =>  t(q-1) = {t*(q-1)} < md = {m*d}")
    print(f"  Unconstrained saddle u* = t/(t+md) = {u_star} < 1/q = 1/{q}  =>  lambda* = sqrt(2/3) = {lam_star:.6f} < 1 (INVALID)")
    print(f"  Unconstrained formula yields 3*sqrt(6)/8 = {formula_val:.6f} (0.9186 < 1)")
    print(f"  Witness f(X) = X(X - 1) in Z_2[X]_{{<=2}} vanishes with probability = {vanish_prob} > {formula_val:.4f}!")

    # 2C: Verify guarded Theorem 2 bound >= exact uncapped DP across valid regime t(q-1) >= md
    regime_checks = 0
    for q_r in [2, 3, 5, 16]:
        for d_r in [1, 2, 3]:
            for m_r in [1, 2, 4]:
                t_min = math.ceil((m_r * d_r) / (q_r - 1))
                for t_r in [t_min, t_min + 2, t_min + 5]:
                    assert t_r * (q_r - 1) >= m_r * d_r
                    dp_prob = multi_round_dp_exact(t_r, (d_r,) * m_r, q_r, v0=0, capped=False)
                    dp_bits = frac_to_sec_bits(dp_prob)
                    thm2_bits = thm2_closed_form_bits(t_r, m_r, d_r, q_r)
                    assert thm2_bits <= dp_bits + 1e-12, (
                        f"Thm 2 exceeded DP: q={q_r},d={d_r},m={m_r},t={t_r}: "
                        f"thm2={thm2_bits} > dp={dp_bits}"
                    )
                    regime_checks += 1
    print(f"Guarded Theorem 2 bound verified <= exact DP security across {regime_checks} "
          f"parameter tuples with t(q-1) >= md.\n")


# =============================================================================
# PART 3: Theorem 3 & Theorem 4 — d = q Transition, Separations, & CRT
# =============================================================================

def run_part3():
    print("=" * 84)
    print("PART 3: THEOREMS 3 & 4 — d = q PHASE TRANSITION, SUMCHECK SEPARATIONS, & CRT")
    print("=" * 84)

    # 3A: Valuation-dropping counterexample over Z_8 (k=3, q=2, d=3, v0=1)
    # e(X) = 2X + X^2 - X^3 mod 8
    e_drop = [0, 2, 1, 7]
    e0 = poly_eval_mod(e_drop, 0, 8)
    e1 = poly_eval_mod(e_drop, 1, 8)
    assert (e0 + e1) % 8 == 2
    assert val_p(e0 + e1, 2, 3) == 1
    zeros = [r for r in range(8) if poly_eval_mod(e_drop, r, 8) == 0]
    assert zeros == [0, 2, 4, 6, 7]
    p_drop = Fraction(len(zeros), 8)
    assert p_drop == Fraction(5, 8)

    phi2_cap, _ = phi_dp_exact(2, 3, (Fraction(0), Fraction(0), Fraction(1)), 2, capped=True)
    assert phi2_cap == Fraction(1, 2)
    assert p_drop > phi2_cap

    # Also verify exact 1-round actual Sumcheck BF over Z_8 for d=3
    z8_1r_d3 = exact_1round_actual_sumcheck_bf(2, 3, 3, [Fraction(0), Fraction(0), Fraction(0), Fraction(1)])
    assert z8_1r_d3 == [Fraction(1, 2), Fraction(5, 8), Fraction(3, 4)]

    print("1. Valuation-Dropping Counterexample (d = 3 > q = 2 over Z_8):")
    print(f"   e(X) = 2X + X^2 - X^3 mod 8: e(0)+e(1) = {(e0+e1)%8} (v_0 = 1), v_2(e) = 0 < v_0")
    print(f"   Zero set in Z_8: {zeros} => Pr[e(r) = 0] = {p_drop} > Phi_2^cap(3, 1_zero; 2) = {phi2_cap}")
    print(f"   Exact 1-round actual Sumcheck (d=3, Z_8) by v_0 in {{0,1,2}}: {[str(x) for x in z8_1r_d3]}")

    # 3B: Actual Sumcheck Separations (Variable-Ordering & Adaptive-vs-Static & Capped-vs-Uncapped)
    z8_13_act, _ = exact_multi_round_actual_sumcheck_bf(2, 3, (1, 3), v0=0)
    z8_31_act, _ = exact_multi_round_actual_sumcheck_bf(2, 3, (3, 1), v0=0)
    z8_13_cap = multi_round_dp_exact(3, (1, 3), 2, v0=0, capped=True)
    z8_31_cap = multi_round_dp_exact(3, (3, 1), 2, v0=0, capped=True)
    assert z8_13_act == Fraction(5, 8)
    assert z8_13_cap == Fraction(9, 16)
    assert z8_31_act == Fraction(9, 16)
    assert z8_31_cap == Fraction(9, 16)
    assert z8_13_act > z8_13_cap and z8_13_act > z8_31_act

    z8_12_act, _ = exact_multi_round_actual_sumcheck_bf(2, 3, (1, 2), v0=0)
    z8_21_act, _ = exact_multi_round_actual_sumcheck_bf(2, 3, (2, 1), v0=0)
    z8_12_cap = multi_round_dp_exact(3, (1, 2), 2, v0=0, capped=True)
    z8_21_cap = multi_round_dp_exact(3, (2, 1), 2, v0=0, capped=True)
    z8_12_uncap = multi_round_dp_exact(3, (1, 2), 2, v0=0, capped=False)
    assert z8_12_act == z8_21_act == z8_12_cap == z8_21_cap == Fraction(9, 16)
    assert z8_12_uncap == Fraction(5, 8)

    z27_12_act, _ = exact_multi_round_actual_sumcheck_bf(3, 3, (1, 2), v0=0)
    z27_21_act, _ = exact_multi_round_actual_sumcheck_bf(3, 3, (2, 1), v0=0)
    z27_12_cap = multi_round_dp_exact(3, (1, 2), 3, v0=0, capped=True)
    z27_21_cap = multi_round_dp_exact(3, (2, 1), 3, v0=0, capped=True)
    assert z27_12_act == z27_12_cap == Fraction(25, 81)
    assert z27_21_act == z27_21_cap == Fraction(23, 81)
    assert z27_12_act > z27_21_act

    # Bidirectional Variable-Ordering Reversal on Z_27 (q=3, L=3, d_i <= q => Actual SC = W_cap)
    z27_23_cap = multi_round_dp_exact(3, (2, 3), 3, v0=0, capped=True)
    z27_32_cap = multi_round_dp_exact(3, (3, 2), 3, v0=0, capped=True)
    z27_23_uncap = multi_round_dp_exact(3, (2, 3), 3, v0=0, capped=False)
    z27_32_uncap = multi_round_dp_exact(3, (3, 2), 3, v0=0, capped=False)
    assert z27_23_cap == Fraction(42, 81) == Fraction(14, 27)
    assert z27_32_cap == Fraction(43, 81)
    assert z27_23_cap < z27_32_cap  # Ascending strictly beats decreasing on Z_27!
    assert z27_23_uncap == Fraction(5, 9) and z27_32_uncap == Fraction(43, 81)

    # Strict-Sub-q Uncapped Bidirectional Reversal on Z_25 (q=5, L=2, d_i < q => BF = W_cap = W_uncap)
    z25_12_act, _ = exact_multi_round_actual_sumcheck_bf(5, 2, (1, 2), v0=0)
    z25_21_act, _ = exact_multi_round_actual_sumcheck_bf(5, 2, (2, 1), v0=0)
    z25_23_act, _ = exact_multi_round_actual_sumcheck_bf(5, 2, (2, 3), v0=0)
    z25_32_act, _ = exact_multi_round_actual_sumcheck_bf(5, 2, (3, 2), v0=0)
    z25_12_cap = multi_round_dp_exact(2, (1, 2), 5, v0=0, capped=True)
    z25_21_cap = multi_round_dp_exact(2, (2, 1), 5, v0=0, capped=True)
    z25_23_cap = multi_round_dp_exact(2, (2, 3), 5, v0=0, capped=True)
    z25_32_cap = multi_round_dp_exact(2, (3, 2), 5, v0=0, capped=True)
    z25_12_uncap = multi_round_dp_exact(2, (1, 2), 5, v0=0, capped=False)
    z25_21_uncap = multi_round_dp_exact(2, (2, 1), 5, v0=0, capped=False)
    z25_23_uncap = multi_round_dp_exact(2, (2, 3), 5, v0=0, capped=False)
    z25_32_uncap = multi_round_dp_exact(2, (3, 2), 5, v0=0, capped=False)
    assert z25_12_act == z25_12_cap == z25_12_uncap == Fraction(33, 125)
    assert z25_21_act == z25_21_cap == z25_21_uncap == Fraction(29, 125)
    assert z25_23_act == z25_23_cap == z25_23_uncap == Fraction(52, 125)
    assert z25_32_act == z25_32_cap == z25_32_uncap == Fraction(53, 125)
    assert z25_21_act < z25_12_act and z25_23_act < z25_32_act

    # Also confirm strict-sub-q bidirectional reversal on Z_125 (q=5, L=3, d_i < q)
    z125_21 = multi_round_dp_exact(3, (2, 1), 5, v0=0, capped=True)
    z125_12 = multi_round_dp_exact(3, (1, 2), 5, v0=0, capped=True)
    z125_34 = multi_round_dp_exact(3, (3, 4), 5, v0=0, capped=True)
    z125_43 = multi_round_dp_exact(3, (4, 3), 5, v0=0, capped=True)
    assert z125_21 == multi_round_dp_exact(3, (2, 1), 5, v0=0, capped=False) == Fraction(69, 625)
    assert z125_12 == multi_round_dp_exact(3, (1, 2), 5, v0=0, capped=False) == Fraction(73, 625)
    assert z125_34 == multi_round_dp_exact(3, (3, 4), 5, v0=0, capped=False) == Fraction(249, 625)
    assert z125_43 == multi_round_dp_exact(3, (4, 3), 5, v0=0, capped=False) == Fraction(265, 625)
    assert z125_21 < z125_12 and z125_34 < z125_43

    z256_desc = multi_round_dp_exact(8, (2, 2, 1, 1), 2, v0=0, capped=True)
    z256_asc = multi_round_dp_exact(8, (1, 1, 2, 2), 2, v0=0, capped=True)
    assert z256_desc == Fraction(349, 1024)
    assert z256_asc == Fraction(391, 1024)
    assert z256_desc < z256_asc

    print("\n2. Actual Sumcheck Bidirectional Ordering Reversals & Adaptive-vs-Static Separations:")
    print(f"{'Ring':>8s} | {'Schedule':>11s} | {'d<=q?':>5s} | {'Actual SC':>10s} | "
          f"{'W_cap DP':>10s} | {'Uncap SZ':>10s} | {'Key Implication'}")
    print("-" * 84)
    rows = [
        ("Z_8", "(1, 3)", "No", str(z8_13_act), str(z8_13_cap),
         str(multi_round_dp_exact(3, (1, 3), 2, 0, False)), "Val-drop beats W_cap (5/8 > 9/16)"),
        ("Z_8", "(3, 1)", "No", str(z8_31_act), str(z8_31_cap),
         str(multi_round_dp_exact(3, (3, 1), 2, 0, False)), "Order asym; static <= 9/16 < 5/8"),
        ("Z_8", "(1, 2)", "Yes", str(z8_12_act), str(z8_12_cap),
         str(z8_12_uncap), "Actual SC = W_cap = 9/16 < 5/8 uncap"),
        ("Z_8", "(2, 1)", "Yes", str(z8_21_act), str(z8_21_cap),
         str(multi_round_dp_exact(3, (2, 1), 2, 0, False)), "Both orders = 9/16 (d <= q exact)"),
        ("Z_27", "(1, 2)", "Yes", str(z27_12_act), str(z27_12_cap),
         str(multi_round_dp_exact(3, (1, 2), 3, 0, False)), "Dec (2,1) beats asc (1,2): 23/81<25/81"),
        ("Z_27", "(2, 1)", "Yes", str(z27_21_act), str(z27_21_cap),
         str(multi_round_dp_exact(3, (2, 1), 3, 0, False)), "Static (1,2) <= 23/81 < 25/81 adapt."),
        ("Z_27", "(2, 3)", "Yes", "42/81*", str(z27_23_cap),
         str(z27_23_uncap), "REVERSAL: asc (2,3) beats (3,2) (42<43)"),
        ("Z_27", "(3, 2)", "Yes", "43/81*", str(z27_32_cap),
         str(z27_32_uncap), "Static (3,2) <= 42/81 < 43/81 adapt."),
        ("Z_25", "(1, 2)", "d<q", str(z25_12_act), str(z25_12_cap),
         str(z25_12_uncap), "Sub-q uncapped: dec (2,1) beats (1,2)"),
        ("Z_25", "(2, 1)", "d<q", str(z25_21_act), str(z25_21_cap),
         str(z25_21_uncap), "BF = W_cap = W_uncap = 29/125 < 33/125"),
        ("Z_25", "(2, 3)", "d<q", str(z25_23_act), str(z25_23_cap),
         str(z25_23_uncap), "SUB-Q REVERSAL: asc (2,3) < (3,2) (52<53)"),
        ("Z_25", "(3, 2)", "d<q", str(z25_32_act), str(z25_32_cap),
         str(z25_32_uncap), "Static (3,2) <= 52/125 < 53/125 adapt."),
        ("Z_2^8", "(2,2,1,1)", "Yes", "349/1024*", str(z256_desc),
         str(multi_round_dp_exact(8, (2, 2, 1, 1), 2, 0, False)), "4-round decreasing beats ascending"),
        ("Z_2^8", "(1,1,2,2)", "Yes", "391/1024*", str(z256_asc),
         str(multi_round_dp_exact(8, (1, 1, 2, 2), 2, 0, False)), "Ascending worse by 21/512"),
    ]
    for ring, sched, dq, act, wcap, uncap, note in rows:
        print(f"{ring:>8s} | {sched:>11s} | {dq:>5s} | {act:>10s} | {wcap:>10s} | {uncap:>10s} | {note}")
    print("   (*For Z_27 (2,3)/(3,2) and Z_2^8 with d_i <= q, Actual SC = W_cap by Theorem 3.)")
    print(f"   (Also verified sub-q reversal on Z_125: (2,1)={z125_21} < (1,2)={z125_12}, (3,4)={z125_34} < (4,3)={z125_43}.)")

    # 3C: Exact All-Degree DP (W_exact / PhiSum) Brute-Force Cross-Check (Mixed & Equal Characteristic!)
    alldeg_cases = [
        ("Z/4Z", exact_1round_actual_sumcheck_bf, 2, 2, 3),
        ("Z/8Z", exact_1round_actual_sumcheck_bf, 2, 3, 3),
        ("Z/8Z", exact_1round_actual_sumcheck_bf, 2, 3, 4),
        ("Z/9Z", exact_1round_actual_sumcheck_bf, 3, 2, 4),
        ("F_2[T]/(T^3)", exact_1round_actual_sumcheck_fpt_bf, 2, 3, 3),
        ("F_2[T]/(T^3)", exact_1round_actual_sumcheck_fpt_bf, 2, 3, 4),
        ("F_3[T]/(T^2)", exact_1round_actual_sumcheck_fpt_bf, 3, 2, 4),
    ]
    alldeg_checks = 0
    for label, bf_fn, p, k, d in alldeg_cases:
        for phi in [
            tuple(Fraction(1 if v == k else 0) for v in range(k + 1)),
            tuple(Fraction(v) for v in range(k + 1)),
            tuple(Fraction(v * v) for v in range(k + 1)),
        ]:
            bf_vals = bf_fn(p, k, d, list(phi))
            dp_vals = phi_sum_single_round_dp(p, k, d, phi)
            assert bf_vals == dp_vals, f"PhiSum mismatch on {label} d={d}: BF={bf_vals} vs DP={dp_vals}"
            alldeg_checks += k
    assert W_exact_dp(3, (1, 3), 2, 0) == z8_13_act == Fraction(5, 8)
    assert W_exact_dp(3, (3, 1), 2, 0) == z8_31_act == Fraction(9, 16)
    print(f"\n3. Exact All-Degree DP (PhiSum / W_exact) Verification (Mixed & Equal Char, d > q):")
    print(f"   PASSED {alldeg_checks}/{alldeg_checks} exact BF == PhiSum checks across Z/4Z, Z/8Z, Z/9Z, F_2[T]/(T^3), F_3[T]/(T^2)!")
    print(f"   2-round Z_8 / F_2[T]/(T^3): W_exact(1, 3) = {W_exact_dp(3, (1, 3), 2, 0)} (matches BF 5/8), "
          f"W_exact(3, 1) = {W_exact_dp(3, (3, 1), 2, 0)} (matches BF 9/16).")

    # 3D: Theorem C(4) — Exact CRT Factorization Verification over Z_12 = Z_4 x Z_3 (d = 2)
    z12_bf = exact_crt_1round_bf(12, 2)
    z4_bf = exact_1round_actual_sumcheck_bf(2, 2, 2, [Fraction(0), Fraction(0), Fraction(1)])
    z3_bf = exact_1round_actual_sumcheck_bf(3, 1, 2, [Fraction(0), Fraction(1)])

    for delta in range(1, 12):
        d4 = delta % 4
        d3 = delta % 3
        p4 = Fraction(1) if d4 == 0 else z4_bf[val_p(d4, 2, 2)]
        p3 = Fraction(1) if d3 == 0 else z3_bf[val_p(d3, 3, 1)]
        assert z12_bf[delta] == p4 * p3, (
            f"CRT mismatch at delta={delta}: {z12_bf[delta]} != {p4} * {p3}"
        )

    # Worst-case over all nonzero delta in Z_12 equals max(eps(Z_4), eps(Z_3))
    wc_z12 = max(z12_bf[1:])
    wc_comp = max(max(z4_bf), max(z3_bf))
    assert wc_z12 == wc_comp == Fraction(2, 3)

    print("\n4. Theorem C(4) — CRT Product Factorization over Z_12 ~= Z_4 x Z_3 (d = 2):")
    print(f"   Verified eps(Z_12, delta) == eps(Z_4, delta mod 4) * eps(Z_3, delta mod 3) for ALL 11 nonzero delta.")
    print(f"   Unit delta=1: eps(Z_12, 1) = {z12_bf[1]} = {z4_bf[0]} * {z3_bf[0]} | "
          f"Worst-case nonzero delta: {wc_z12} = max({max(z4_bf)}, {max(z3_bf)}).\n")


# =============================================================================
# PART 4: Concrete Z_{2^64} Modulus-Lifted SNARK Benchmarks & Soundness Cliff
# =============================================================================

def run_part4():
    print("=" * 84)
    print("PART 4: CONCRETE Z_{2^64} MODULUS-LIFTED SNARK BENCHMARKS (m = 20, v_0 <= 63)")
    print("=" * 84)

    m = 20
    v0 = 63
    baseline_bits = 64 * 134  # GR(2^64, 134) = 8,576 bits
    assert baseline_bits == 8576

    # Verify minimality of k for Theorem 2 >= 128-bit security in pure Z_{2^k}
    for d, k_min in [(1, 269), (2, 474), (3, 680)]:
        assert thm2_closed_form_bits(k_min - v0, m, d, 2) >= 128.0
        assert thm2_closed_form_bits((k_min - 1) - v0, m, d, 2) < 128.0

    # Verify exact NegBin match for Z_{2^263} (t=200 -> 129.05b) and strict threshold k=262 (t=199 -> 128.18b)
    nb_263 = negbin_exact_d1(263 - v0, m, 2)
    nb_262 = negbin_exact_d1(262 - v0, m, 2)
    nb_261 = negbin_exact_d1(261 - v0, m, 2)
    assert frac_to_sec_bits(nb_263) > 129.0
    assert frac_to_sec_bits(nb_262) >= 128.0 and frac_to_sec_bits(nb_261) < 128.0
    assert nb_263 == multi_round_dp_exact(263, (1,) * m, 2, v0=v0, capped=True)

    benchmarks = [
        ("d=1 Multilinear", 1, "Z_{2^263}", 263, 1),
        ("d=1 Multilinear", 1, "Z_{2^269} (Thm2)", 269, 1),
        ("d=1 Multilinear", 1, "GR(2^85, 8)", 85, 8),
        ("d=2 R1CS/GKR IP", 2, "Z_{2^474}", 474, 1),
        ("d=2 R1CS/GKR IP", 2, "GR(2^83, 16)", 83, 16),
        ("d=3 R1CS Zero-Chk", 3, "Z_{2^680}", 680, 1),
        ("d=3 R1CS Zero-Chk", 3, "GR(2^93, 16)", 93, 16),
    ]

    print(f"Baseline: GR(2^64, 134) = {baseline_bits:,d} bits/element | Target: >= 128-bit soundness")
    print("-" * 84)
    print(
        f"{'Workload':>17s} | {'Ring':>16s} | {'Bits':>5s} | {'vs Base':>7s} | "
        f"{'Exact DP':>9s} | {'Uncap DP':>9s} | {'Thm 2':>8s}"
    )
    print("-" * 84)

    saved_results = {}
    for workload, d, ring_label, k, r_ext in benchmarks:
        q = 2 ** r_ext
        t = k - v0
        bitwidth = k * r_ext
        ratio = baseline_bits / bitwidth

        uncap_frac = multi_round_dp_exact(k, (d,) * m, q, v0=v0, capped=False)
        uncap_bits = frac_to_sec_bits(uncap_frac)

        if d <= q:
            exact_frac = multi_round_dp_exact(k, (d,) * m, q, v0=v0, capped=True)
            if d == 1:
                assert exact_frac == negbin_exact_d1(t, m, q)
        else:
            exact_frac = W_exact_dp(k, (d,) * m, q, v0=v0)
        exact_bits = frac_to_sec_bits(exact_frac)
        exact_str = f"{exact_bits:8.2f}b"
        assert exact_bits >= uncap_bits - 1e-12

        thm2_bits = thm2_closed_form_bits(t, m, d, q)
        assert thm2_bits <= uncap_bits + 1e-12

        saved_results[(d, ring_label)] = (bitwidth, ratio, exact_bits, uncap_bits, thm2_bits)
        print(
            f"{workload:>17s} | {ring_label:>16s} | {bitwidth:>5d} | {ratio:>6.2f}x | "
            f"{exact_str:>9s} | {uncap_bits:>8.2f}b | {thm2_bits:>7.2f}b"
        )

    # Assert exact headline benchmark targets
    assert abs(saved_results[(1, "Z_{2^263}")][2] - 129.05) < 0.01
    assert abs(saved_results[(1, "Z_{2^263}")][1] - 32.61) < 0.02
    assert abs(saved_results[(1, "Z_{2^269} (Thm2)")][1] - 31.88) < 0.02
    assert saved_results[(1, "GR(2^85, 8)")][0] == 680
    assert saved_results[(2, "Z_{2^474}")][0] == 474
    assert abs(saved_results[(2, "Z_{2^474}")][1] - 18.09) < 0.02
    assert saved_results[(2, "GR(2^83, 16)")][0] == 1328
    assert abs(saved_results[(2, "GR(2^83, 16)")][4] - 132.45) < 0.01
    assert abs(saved_results[(2, "GR(2^83, 16)")][2] - 135.74) < 0.01
    assert saved_results[(3, "Z_{2^680}")][0] == 680
    assert saved_results[(3, "GR(2^93, 16)")][0] == 1488

    # End-to-End 2m-Round Batched R1CS Zero-Check Schedule (1^20, 3^20), v_0 <= 63
    # Total degree sum = 20*1 + 20*3 = 80 => tight Galois baseline GR(2^64, 135) = 8,640 bits
    baseline_40_bits = 64 * 135
    assert baseline_40_bits == 8640
    assert 80 / (2 ** 135) < 2 ** (-128) < 80 / (2 ** 134)
    sched_batched = (1,) * m + (3,) * m
    deg_counts_batched = [(1, m), (3, m)]

    # Verify exact minimality for pure Z/2^{64+ell}Z (q = 2)
    z_mgf_705 = product_mgf_best_bits(705 - v0, deg_counts_batched, 2)
    z_mgf_704 = product_mgf_best_bits(704 - v0, deg_counts_batched, 2)
    assert z_mgf_705 >= 128.0 and z_mgf_704 < 128.0
    z_dp_705 = frac_to_sec_bits(multi_round_dp_exact(705, sched_batched, 2, v0=v0, capped=False))
    z_ex_705 = frac_to_sec_bits(W_exact_dp(705, sched_batched, 2, v0=v0))
    z_dp_686 = frac_to_sec_bits(multi_round_dp_exact(686, sched_batched, 2, v0=v0, capped=False))
    z_ex_686 = frac_to_sec_bits(W_exact_dp(686, sched_batched, 2, v0=v0))
    z_dp_685 = frac_to_sec_bits(multi_round_dp_exact(685, sched_batched, 2, v0=v0, capped=False))
    z_ex_685 = frac_to_sec_bits(W_exact_dp(685, sched_batched, 2, v0=v0))
    assert z_dp_686 >= 128.0 and z_dp_685 < 128.0
    assert z_ex_686 >= 128.0 and z_ex_685 < 128.0
    assert z_mgf_705 <= z_dp_705 + 1e-12 <= z_ex_705 + 1e-12

    # Verify exact minimality for hybrid GR(2^{64+ell}, 16) (q = 2^16)
    gr_q = 2 ** 16
    gr_mgf_93 = product_mgf_best_bits(93 - v0, deg_counts_batched, gr_q)
    gr_mgf_92 = product_mgf_best_bits(92 - v0, deg_counts_batched, gr_q)
    assert gr_mgf_93 >= 128.0 and gr_mgf_92 < 128.0
    gr_cap_93 = frac_to_sec_bits(multi_round_dp_exact(93, sched_batched, gr_q, v0=v0, capped=True))
    gr_uncap_93 = frac_to_sec_bits(multi_round_dp_exact(93, sched_batched, gr_q, v0=v0, capped=False))
    gr_cap_91 = frac_to_sec_bits(multi_round_dp_exact(91, sched_batched, gr_q, v0=v0, capped=True))
    gr_cap_90 = frac_to_sec_bits(multi_round_dp_exact(90, sched_batched, gr_q, v0=v0, capped=True))
    assert gr_cap_91 >= 128.0 and gr_cap_90 < 128.0
    assert gr_mgf_93 <= gr_uncap_93 + 1e-12 <= gr_cap_93 + 1e-12

    print("-" * 84)
    print(f"End-to-End 2m-Round Batched R1CS Zero-Check (1^20, 3^20), deg sum = 80,")
    print(f"tight Galois baseline GR(2^64, 135) = {baseline_40_bits:,d} bits (vs GR(2^64, 134) = {baseline_bits:,d} bits):")
    print(
        f"  Z_{{2^705}} (Prod MGF min):   705b | {baseline_40_bits/705:.2f}x (135) / {baseline_bits/705:.2f}x (134) "
        f"| Exact DP = {z_ex_705:.2f}b | Uncap DP = {z_dp_705:.2f}b | Prod MGF = {z_mgf_705:.2f}b"
    )
    print(
        f"  Z_{{2^686}} (Exact/Uncap min):686b | {baseline_40_bits/686:.2f}x (135) / {baseline_bits/686:.2f}x (134) "
        f"| Exact DP = {z_ex_686:.2f}b (k=685: {z_ex_685:.2f}b) | Uncap DP = {z_dp_686:.2f}b"
    )
    print(
        f"  GR(2^93, 16) (Prod MGF min): 1488b | {baseline_40_bits/1488:.2f}x (135) / {baseline_bits/1488:.2f}x (134) "
        f"| Exact DP = {gr_cap_93:.2f}b | Prod MGF = {gr_mgf_93:.2f}b (k=92: {gr_mgf_92:.2f}b)"
    )
    print(
        f"  GR(2^91, 16) (Exact DP min): 1456b | {baseline_40_bits/1456:.2f}x (135) / {baseline_bits/1456:.2f}x (134) "
        f"| Exact DP = {gr_cap_91:.2f}b (k=90: {gr_cap_90:.2f}b)"
    )

    # Soundness Cliff Table over Z_{2^256} (m = 20, v_0 = 63, t = 193)
    print("\n" + "-" * 84)
    print("SOUNDNESS CLIFF TABLE OVER Z_{2^256} (m = 20, v_0 = 63, t = 193, q = 2)")
    print("-" * 84)
    print(f"{'Degree d':>10s} | {'t(q-1) >= md?':>14s} | {'Exact W_ex DP':>13s} | "
          f"{'Uncap DP':>10s} | {'Thm 2 Bound':>12s} | {'Exact Drop':>12s}")
    print("-" * 84)

    t_cliff = 256 - 63
    assert t_cliff == 193
    d1_ref = None
    cliff_vals = {}
    for d in [1, 2, 3, 4]:
        valid = (t_cliff * (2 - 1) >= m * d)
        assert valid
        uncap_frac = multi_round_dp_exact(256, (d,) * m, 2, v0=63, capped=False)
        uncap_b = frac_to_sec_bits(uncap_frac)
        if d <= 2:
            exact_frac = multi_round_dp_exact(256, (d,) * m, 2, v0=63, capped=True)
        else:
            exact_frac = W_exact_dp(256, (d,) * m, 2, v0=63)
        exact_b = frac_to_sec_bits(exact_frac)
        exact_str = f"{exact_b:12.2f}b"
        thm2_b = thm2_closed_form_bits(t_cliff, m, d, 2)
        assert thm2_b <= uncap_b + 1e-12 <= exact_b + 1e-12
        if d == 1:
            d1_ref = exact_b
        cliff_vals[d] = (exact_b, uncap_b, thm2_b)
        drop_str = "baseline" if d == 1 else f"-{d1_ref - exact_b:.2f}b"
        print(
            f"{d:>10d} | {'Yes (' + str(m*d) + '<=193)':>14s} | {exact_str:>13s} | "
            f"{uncap_b:>9.2f}b | {thm2_b:>11.2f}b | {drop_str:>12s}"
        )

    assert 122.0 < cliff_vals[1][0] < 124.0
    assert 43.0 < cliff_vals[2][0] < 44.0
    assert 21.0 < cliff_vals[3][0] < 22.0
    assert 11.0 < cliff_vals[4][0] < 12.0
    assert abs(saved_results[(3, "Z_{2^680}")][2] - 133.76) < 0.01
    print("-" * 84)


def main():
    t0 = time.perf_counter()
    run_part1()
    run_part2()
    run_part3()
    run_part4()
    elapsed = time.perf_counter() - t0
    print(f"\nALL ASSERTIONS PASSED (exit 0) in {elapsed:.3f}s.")


if __name__ == "__main__":
    main()
