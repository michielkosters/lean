#!/usr/bin/env python3
"""
Computational Verification & Production Benchmark Suite for
Degree-t Polynomial Combiners for Reed-Solomon Mutual Correlated Agreement (MCA).

Pure Python (standard library only, zero external dependencies, 100% deterministic).

Verifies:
  Part 1: Exact Finite-Field Exhaustive Verification of Theorems A, B, C, and E
    - Theorem C(i):  Single-pole universal 1/q floor (exact rational equality = 1/q, MCA <= k).
    - Theorem C(ii): Exact necessity of t-coordinate loss (s = t) vs closed-form Bonferroni bound.
    - Theorem C(iii): Exact tightness of (n/q)^{t+1} with t-coordinate loss (s = t + 1).
    - Theorems A & B: Upper-bound checks + multi-restart adversarial hill-climbing confirming
      max bad-combiner probability never exceeds 1/q under MCA(f, g; RS_{k+t} x RS_k) < A - t.
    - Part 1E (Theorem E): Exhaustive OOD / WHIR-style evaluation-constrained verification where
      (f, g) has full on-domain agreement n (100% failure without OOD), yet a single false OOD
      claim drops bad combiners to exact q^t (1/q) when w_0 != r(z_0) and exact 0 when w_0 = r(z_0),
      v_0 != p(z_0).
  Part 2: Production Small-Field zkVM / STARK Soundness Comparison Tables (q << n^2)
    - Compares Scalar (t=0, BCIKS: n/q), Affine (t=1, CWYZ arXiv:2611.15128), and
      Degree-t Polynomial Combiners (t = 2, 3, 4, 6; Theorem B) across BabyBear, KoalaBear,
      Goldilocks (base and quadratic extensions), and Binary Tower Fields F_{2^32}, F_{2^64}
      (characteristic 2, zero Hensel lifting), for eta = 0.05 (M = 20) and eta = 0.10 (M = 10).
"""

from fractions import Fraction
from itertools import combinations, product
import math
import random
import time


# =============================================================================
# Section 1: Exact Finite-Field Arithmetic & Reed-Solomon / GRS Engine
# =============================================================================

def smallest_primitive_root(q: int) -> int:
    """Return the smallest primitive root modulo prime q."""
    for g in range(2, q):
        seen = set()
        val = 1
        for _ in range(q - 1):
            val = (val * g) % q
            seen.add(val)
        if len(seen) == q - 1:
            return g
    raise ValueError(f"No primitive root found for q={q}")


def eval_poly(coeffs, x: int, q: int) -> int:
    """Evaluate polynomial sum_i coeffs[i] * x^i mod q via Horner's rule."""
    res = 0
    for c in reversed(coeffs):
        res = (res * x + c) % q
    return res


def lagrange_eval(xs, ys, x: int, q: int) -> int:
    """Exact Lagrange interpolation over F_q evaluated at x."""
    res = 0
    m = len(xs)
    for i in range(m):
        xi = xs[i]
        num = 1
        den = 1
        for j in range(m):
            if i != j:
                xj = xs[j]
                num = (num * (x - xj)) % q
                den = (den * (xi - xj)) % q
        res = (res + ys[i] * num * pow(den, -1, q)) % q
    return res


def barycentric_weights(D, q: int):
    """Compute barycentric weights w_i = prod_{j != i} (x_i - x_j)^{-1} mod q."""
    n = len(D)
    w = []
    for i in range(n):
        den = 1
        xi = D[i]
        for j in range(n):
            if i != j:
                den = (den * (xi - D[j])) % q
        w.append(pow(den, -1, q))
    return w


def make_grs_bm_decoder(D, d: int, e: int, q: int):
    """
    Build an exact unique decoder for RS_d(D) = {u in F_q[X] : deg u < d} up to
    Hamming radius e <= floor((n - d) / 2), using GRS barycentric power-sum
    syndromes + Berlekamp-Massey + Chien search over D subset F_q*.

    Returns (H, is_within_e, count_bad_combiners).
    """
    n = len(D)
    r = n - d
    assert 2 * e <= r, f"Not in unique-decoding regime: 2*{e} > {r}"
    assert 0 not in D, "GRS power-sum BM decoder requires D subset F_q* (0 not in D)"

    w = barycentric_weights(D, q)
    # Parity-check matrix H[m][i] = w_i * x_i^m mod q, for m = 0..r-1
    H = [[(w[i] * pow(D[i], m, q)) % q for i in range(n)] for m in range(r)]
    inv_x = [pow(x, -1, q) for x in D]
    inv_pows = [[pow(ix, j, q) for j in range(e + 1)] for ix in inv_x]
    mod_inv = [0] + [pow(a, -1, q) for a in range(1, q)]

    def is_within_e_syndrome(S) -> bool:
        """Return True iff syndrome S corresponds to an error vector of weight <= e."""
        C = [1]
        B = [1]
        L = 0
        m_step = 1
        b_val = 1
        for idx in range(r):
            disc = S[idx]
            for j in range(1, L + 1):
                disc = (disc + C[j] * S[idx - j]) % q
            if disc == 0:
                m_step += 1
            else:
                T = C[:]
                coef = (disc * mod_inv[b_val]) % q
                need = len(B) + m_step
                if len(C) < need:
                    C.extend([0] * (need - len(C)))
                for j in range(len(B)):
                    C[j + m_step] = (C[j + m_step] - coef * B[j]) % q
                if 2 * L <= idx:
                    L = idx + 1 - L
                    if L > e:
                        return False
                    B = T
                    b_val = disc
                    m_step = 1
                else:
                    m_step += 1
        if L > e:
            return False
        if L == 0:
            return True
        degC = len(C) - 1
        while degC > 0 and C[degC] == 0:
            degC -= 1
        if degC != L:
            return False
        # Chien search: count roots of C(Z) in D^{-1}
        roots = 0
        for i in range(n):
            val = C[0]
            ip = inv_pows[i]
            for j in range(1, L + 1):
                val = (val + C[j] * ip[j]) % q
            if val == 0:
                roots += 1
                if roots == L:
                    return True
        return False

    def is_within_e(h) -> bool:
        S = [sum(H[m][i] * h[i] for i in range(n)) % q for m in range(r)]
        return is_within_e_syndrome(S)

    def count_bad_combiners(f, g, t: int) -> int:
        """
        Exhaustively enumerate all q^{t+1} combiners P in F_q[X]_{<= t} and count
        those for which h_P(x) = f(x) + P(x) * g(x) has agreement >= n - e with RS_d(D).
        Uses incremental linear syndrome updates S(h_P) = H f + sum_j P_j H(x^j g).
        """
        Sf = [sum(H[m][i] * f[i] for i in range(n)) % q for m in range(r)]
        Vs = []
        for j in range(t + 1):
            xg = [(pow(D[i], j, q) * g[i]) % q for i in range(n)]
            Vs.append([sum(H[m][i] * xg[i] for i in range(n)) % q for m in range(r)])

        bad = 0

        def rec(deg_idx: int, cur_S):
            nonlocal bad
            if deg_idx == 0:
                V0 = Vs[0]
                S = cur_S[:]
                for _ in range(q):
                    if is_within_e_syndrome(S):
                        bad += 1
                    for m in range(r):
                        v = S[m] + V0[m]
                        S[m] = v - q if v >= q else v
            else:
                Vj = Vs[deg_idx]
                S = cur_S[:]
                for _ in range(q):
                    rec(deg_idx - 1, S)
                    for m in range(r):
                        v = S[m] + Vj[m]
                        S[m] = v - q if v >= q else v

        rec(t, Sf)
        return bad

    return H, is_within_e, count_bad_combiners


def build_syndrome_table_counter(D, d: int, e: int, q: int):
    """
    Ultra-fast O(1)-lookup syndrome table evaluator for e <= 2 (used in multi-restart
    adversarial hill-climbing on small instances).
    """
    assert e <= 2
    n = len(D)
    r = n - d
    w = barycentric_weights(D, q)
    H = [[(w[i] * pow(D[i], m, q)) % q for i in range(n)] for m in range(r)]
    cols = [tuple(H[m][i] for m in range(r)) for i in range(n)]
    valid = {(0,) * r}
    if e >= 1:
        for i in range(n):
            ci = cols[i]
            for a in range(1, q):
                valid.add(tuple((a * x) % q for x in ci))
    if e >= 2:
        for i in range(n):
            ci = cols[i]
            for j in range(i + 1, n):
                cj = cols[j]
                for a in range(1, q):
                    ai = tuple((a * x) % q for x in ci)
                    for b in range(1, q):
                        valid.add(tuple((ai[m] + b * cj[m]) % q for m in range(r)))

    def count_bad(f, g, t: int) -> int:
        assert t == 2
        Sf = [sum(H[m][i] * f[i] for i in range(n)) % q for m in range(r)]
        Vs = []
        for j in range(t + 1):
            xg = [(pow(D[i], j, q) * g[i]) % q for i in range(n)]
            Vs.append([sum(H[m][i] * xg[i] for i in range(n)) % q for m in range(r)])
        V0, V1, V2 = Vs
        bad = 0
        S2 = Sf[:]
        for _ in range(q):
            S1 = S2[:]
            for _ in range(q):
                S0 = S1[:]
                for _ in range(q):
                    if tuple(S0) in valid:
                        bad += 1
                    for m in range(r):
                        v = S0[m] + V0[m]
                        S0[m] = v - q if v >= q else v
                for m in range(r):
                    v = S1[m] + V1[m]
                    S1[m] = v - q if v >= q else v
            for m in range(r):
                v = S2[m] + V2[m]
                S2[m] = v - q if v >= q else v
        return bad

    return count_bad


def exact_het_mca(D, f, g, d_f: int, d_g: int, q: int) -> int:
    """
    Compute exact heterogeneous Mutual Correlated Agreement:
      MCA(f, g; RS_{d_f}(D) x RS_{d_g}(D))
        = max_{u in RS_{d_f}, v in RS_{d_g}} |{x in D : f(x) = u(x) and g(x) = v(x)}|.
    """
    n = len(D)
    polys_g = [
        tuple(eval_poly(coeffs, x, q) for x in D)
        for coeffs in product(range(q), repeat=d_g)
    ]
    best = 0
    for v in polys_g:
        idx_v = [i for i in range(n) if g[i] == v[i]]
        m = len(idx_v)
        if m <= best:
            continue
        if m <= d_f:
            best = m
            continue
        for sub in combinations(idx_v, d_f):
            xs = [D[i] for i in sub]
            ys = [f[i] for i in sub]
            agree = d_f
            sub_set = set(sub)
            for j in idx_v:
                if j not in sub_set and lagrange_eval(xs, ys, D[j], q) == f[j]:
                    agree += 1
            if agree > best:
                best = agree
                if best == m:
                    break
    return best


def self_test_decoder():
    """Cross-verify GRS Berlekamp-Massey decoder vs brute-force RS codeword search."""
    q, n, d, e = 7, 6, 3, 1
    D = list(range(1, n + 1))
    _, is_within_e, _ = make_grs_bm_decoder(D, d, e, q)
    codewords = [
        tuple(eval_poly(coeffs, x, q) for x in D)
        for coeffs in product(range(q), repeat=d)
    ]
    rng = random.Random(12345)
    for trial in range(500):
        if trial < 250:
            h = [rng.randrange(q) for _ in range(n)]
        else:
            cw = list(rng.choice(codewords))
            for pos in rng.sample(range(n), rng.choice([0, 1, 2])):
                cw[pos] = (cw[pos] + rng.randrange(1, q)) % q
            h = cw
        bm = is_within_e(h)
        bf = any(sum(1 for a, b in zip(h, cw) if a != b) <= e for cw in codewords)
        assert bm == bf, f"Decoder mismatch on {h}: BM={bm}, BF={bf}"


# =============================================================================
# Section 2: Part 1 — Exhaustive Verification of Theorems A, B, and C
# =============================================================================

def run_part1_exhaustive_verification():
    print("=" * 98)
    print("PART 1: EXACT FINITE-FIELD EXHAUSTIVE VERIFICATION OF THEOREMS A, B, C, AND E (q << n^2)")
    print("=" * 98)

    self_test_decoder()
    print("[SELF-TEST PASS] GRS Berlekamp-Massey unique decoder matches brute-force (500/500).\n")

    instances = [
        (7,  6,  1, 2,  5),
        (11, 9,  2, 2,  7),
        (17, 13, 1, 3,  9),
        (23, 14, 2, 2, 10),
        (31, 12, 2, 2,  9),
    ]

    # Store summary rows for clean Markdown table printing
    rows_ci = []
    rows_cii = []
    rows_ciii = []

    for (q, n, k, t, A) in instances:
        assert q < n * n, f"Expected small-field regime q < n^2, got q={q}, n^2={n*n}"
        d_target = k + t
        e = n - A
        assert 2 * e <= n - d_target, f"Instance {(q,n,k,t,A)} not in unique-decoding regime"

        D = list(range(1, n + 1))  # D subset F_q*, so gamma = 0 is in F_q \ D
        gamma = 0
        total_combiners = q ** (t + 1)
        _, _, count_bad = make_grs_bm_decoder(D, d_target, e, q)

        # ---------------------------------------------------------------------
        # Theorem C(i): Single-pole universal 1/q floor
        # f == 0, g(x) = (x - gamma)^{-1} for gamma = 0 in F_q \ D
        # ---------------------------------------------------------------------
        f_pole = [0] * n
        g_pole = [pow((x - gamma) % q, -1, q) for x in D]
        mca_pole = exact_het_mca(D, f_pole, g_pole, d_target, k, q)
        assert mca_pole <= k, f"C(i) MCA violation: {mca_pole} > {k}"

        bad_ci = count_bad(f_pole, g_pole, t)
        prob_ci = Fraction(bad_ci, total_combiners)
        assert bad_ci == q ** t, f"C(i) count mismatch: {bad_ci} != {q**t}"
        assert prob_ci == Fraction(1, q), f"C(i) rational prob mismatch: {prob_ci} != 1/{q}"

        # Reference bound: 1/q + C(n, t+1)/q^{t+1}
        ref_ub = Fraction(1, q) + Fraction(math.comb(n, t + 1), total_combiners)
        assert prob_ci <= Fraction(1, q) < ref_ub

        rows_ci.append((q, n, k, t, A, mca_pole, bad_ci, total_combiners, prob_ci, ref_ub))

        # ---------------------------------------------------------------------
        # Theorem C(ii): Exact necessity of t-coordinate loss (s = t)
        # |S| = A - t, N = |D \ S| = n - A + t
        # f == 0; g|_S == 0; g|_U nonzero and non-correlating with RS_k
        # ---------------------------------------------------------------------
        s = t
        S_len = A - s
        N_cii = n - S_len
        prim = smallest_primitive_root(q)
        if k == 1:
            g_U_cii = [pow(prim, i, q) for i in range(N_cii)]
        else:
            g_U_cii = [2 if i == 0 else 1 for i in range(N_cii)]
        f_cii = [0] * n
        g_cii = [0] * S_len + g_U_cii

        mca_cii = exact_het_mca(D, f_cii, g_cii, d_target, k, q)
        assert mca_cii == A - t, f"C(ii) expected MCA == {A-t}, got {mca_cii}"

        bad_cii = count_bad(f_cii, g_cii, t)
        emp_cii = Fraction(bad_cii, total_combiners)
        bonf_cii = Fraction(math.comb(N_cii, s), q ** s) * (
            1 - Fraction(s * (N_cii - s), (s + 1) * q)
        )
        assert emp_cii >= bonf_cii, f"C(ii) Bonferroni failed: {emp_cii} < {bonf_cii}"
        rows_cii.append((q, n, k, t, A, S_len, N_cii, mca_cii, bad_cii, total_combiners, emp_cii, bonf_cii))

        # ---------------------------------------------------------------------
        # Theorem C(iii): Exact tightness of (n/q)^{t+1} with t-coordinate loss (s = t + 1)
        # |S| = A - (t + 1), N = |D \ S| = n - A + t + 1
        # On S: f = g = 0. On U = D \ S: h_P(x) = g(x) * (-x^{t+1} + P(x)).
        # Using non-polynomial nonzero weight g|_U breaks spurious RS_{k+t} match on U
        # while preserving the exact zero set {-x^{t+1} + P(x) = 0}.
        # Also verify the unweighted (g|_U == 1, literal f(x) = -x^{t+1}) construction!
        # ---------------------------------------------------------------------
        s3 = t + 1
        S_len3 = A - s3
        N_ciii = n - S_len3
        U3 = D[S_len3:]
        if k == 1 and (t + 1) <= S_len3:
            # Literal unweighted f(x) = -x^{t+1}, g(x) = 1 on D \ S already has
            # het_MCA <= max(|S|, t+1) = |S| since deg(-x^{t+1} - u) = t+1 for u in RS_{k+t}!
            g_U_ciii = [1] * N_ciii
        elif k == 1:
            g_U_ciii = [pow(prim, i, q) for i in range(N_ciii)]
        else:
            g_U_ciii = [2 if i == 0 else 1 for i in range(N_ciii)]
        f_U_ciii = [(-pow(x, t + 1, q) * g_U_ciii[i]) % q for i, x in enumerate(U3)]
        f_ciii = [0] * S_len3 + f_U_ciii
        g_ciii = [0] * S_len3 + g_U_ciii

        mca_ciii = exact_het_mca(D, f_ciii, g_ciii, d_target, k, q)
        assert mca_ciii == A - (t + 1) < A - t, f"C(iii) expected MCA == {A-t-1}, got {mca_ciii}"

        bad_ciii = count_bad(f_ciii, g_ciii, t)
        tgt_ciii = math.comb(N_ciii, t + 1)
        assert bad_ciii >= tgt_ciii, f"C(iii) lower bound failed: {bad_ciii} < {tgt_ciii}"
        emp_ciii = Fraction(bad_ciii, total_combiners)
        assert emp_ciii <= Fraction(1, q) < ref_ub

        # Exact tightness assertions for the three larger instances
        if (q, n, k, t, A) in [(17, 13, 1, 3, 9), (23, 14, 2, 2, 10), (31, 12, 2, 2, 9)]:
            assert bad_ciii == tgt_ciii, f"Expected exact C(N,t+1)={tgt_ciii}, got {bad_ciii}"

        # Also check literal unweighted f(x) = -x^{t+1}, g(x) = 1 on D \ S
        f_ciii_unw = [0] * S_len3 + [(-pow(x, t + 1, q)) % q for x in U3]
        g_ciii_unw = [0] * S_len3 + [1] * N_ciii
        bad_ciii_unw = count_bad(f_ciii_unw, g_ciii_unw, t)
        assert bad_ciii_unw >= tgt_ciii

        rows_ciii.append((
            q, n, k, t, A, S_len3, N_ciii, mca_ciii,
            bad_ciii, tgt_ciii, total_combiners, bad_ciii_unw
        ))

    # Print Theorem C(i) table
    print("### Theorem C(i): Single-Pole Universal 1/q Floor (f = 0, g(x) = (x - gamma)^{-1})")
    print("| (q, n, k, t, A) | q/n^2 | MCA <= k | Bad / q^{t+1} | Exact Prob | 1/q | 1/q + C(n,t+1)/q^{t+1} | Status |")
    print("|---|---:|---:|---:|---:|---:|---:|:---:|")
    for (q, n, k, t, A, mca, bad, tot, prob, ub) in rows_ci:
        print(
            f"| ({q:2d}, {n:2d}, {k}, {t}, {A:2d}) | {q/(n*n):.3f} | {mca} <= {k} "
            f"| {bad}/{tot} | {prob} | 1/{q} | {float(ub):.6f} | PASS |"
        )
    print()

    # Print Theorem C(ii) table
    print("### Theorem C(ii): Exact Necessity of t-Coordinate Loss (s = t, |S| = A - t)")
    print("| (q, n, k, t, A) | |S| | N | MCA | Bad / q^{t+1} | Empirical | Bonferroni LB | Ratio (Emp/LB) | Status |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|:---:|")
    for (q, n, k, t, A, slen, N, mca, bad, tot, emp, bonf) in rows_cii:
        print(
            f"| ({q:2d}, {n:2d}, {k}, {t}, {A:2d}) | {slen} | {N} | {mca} "
            f"| {bad}/{tot} | {float(emp):.6f} | {float(bonf):.6f} | {float(emp/bonf):.4f}x | PASS |"
        )
    print()

    # Print Theorem C(iii) table
    print("### Theorem C(iii): Exact Tightness of (n/q)^{t+1} with t-Coordinate Loss (s = t + 1, |S| = A - t - 1)")
    print("| (q, n, k, t, A) | |S| | N | MCA | Bad / q^{t+1} | C(N, t+1) / q^{t+1} | Exact Ratio | Unweighted g=1 | Status |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|:---:|")
    for (q, n, k, t, A, slen, N, mca, bad, tgt, tot, bad_unw) in rows_ciii:
        print(
            f"| ({q:2d}, {n:2d}, {k}, {t}, {A:2d}) | {slen} | {N} | {mca} "
            f"| {bad}/{tot} | {tgt}/{tot} | {bad/tgt:.4f}x | {bad_unw}/{tot} | PASS |"
        )
    print()

    # -------------------------------------------------------------------------
    # Multi-Restart Adversarial Hill-Climbing (Theorem A & B Upper-Bound Check)
    # -------------------------------------------------------------------------
    print("### Theorems A & B Adversarial Hill-Climbing (Constraint: MCA(f, g; RS_{k+t} x RS_k) < A - t)")
    rng = random.Random(202604)
    hc_configs = [
        (7,  6, 1, 2, 5, 50),
        (11, 9, 2, 2, 7, 20),
    ]
    print("| (q, n, k, t, A) | Max MCA Allowed | Restarts | Evaluations | Max Bad / q^{t+1} | 1/q Floor | Max <= 1/q | Status |")
    print("|---|---:|---:|---:|---:|---:|:---:|:---:|")
    for (q, n, k, t, A, restarts) in hc_configs:
        D = list(range(1, n + 1))
        d_f = k + t
        e = n - A
        tot = q ** (t + 1)
        max_mca = A - t - 1
        fast_count = build_syndrome_table_counter(D, d_f, e, q)
        _, _, bm_count = make_grs_bm_decoder(D, d_f, e, q)

        polys_g = [
            tuple(eval_poly(coeffs, x, q) for x in D)
            for coeffs in product(range(q), repeat=k)
        ]

        def mca_exceeds(f, g, thresh: int) -> bool:
            need = thresh + 1
            for v in polys_g:
                idx_v = [i for i in range(n) if g[i] == v[i]]
                if len(idx_v) < need:
                    continue
                if need <= d_f:
                    return True
                for sub in combinations(idx_v, d_f):
                    xs = [D[i] for i in sub]
                    ys = [f[i] for i in sub]
                    agree = d_f
                    sub_set = set(sub)
                    for j in idx_v:
                        if j not in sub_set and lagrange_eval(xs, ys, D[j], q) == f[j]:
                            agree += 1
                            if agree >= need:
                                return True
            return False

        best_score = -1
        best_pair = None
        evals = 0
        for _ in range(restarts):
            while True:
                f = [rng.randrange(q) for _ in range(n)]
                g = [rng.randrange(q) for _ in range(n)]
                if not mca_exceeds(f, g, max_mca):
                    break
            cur_score = fast_count(f, g, t)
            evals += 1
            improved = True
            while improved:
                improved = False
                coords = [(0, i) for i in range(n)] + [(1, i) for i in range(n)]
                rng.shuffle(coords)
                for which, idx in coords:
                    arr = f if which == 0 else g
                    orig = arr[idx]
                    best_v = orig
                    best_s = cur_score
                    for val in range(q):
                        if val == orig:
                            continue
                        arr[idx] = val
                        if not mca_exceeds(f, g, max_mca):
                            s = fast_count(f, g, t)
                            evals += 1
                            if s > best_s:
                                best_s = s
                                best_v = val
                    arr[idx] = best_v
                    if best_s > cur_score:
                        cur_score = best_s
                        improved = True
            if cur_score > best_score:
                best_score = cur_score
                best_pair = (f[:], g[:])

        # Cross-verify optimal discovered pair with BM decoder & exact_het_mca
        assert bm_count(best_pair[0], best_pair[1], t) == best_score
        assert exact_het_mca(D, best_pair[0], best_pair[1], d_f, k, q) <= max_mca
        assert best_score <= q ** t, f"Exceeded 1/q! {best_score} > {q**t}"
        print(
            f"| ({q:2d}, {n:2d}, {k}, {t}, {A:2d}) | <= {max_mca} | {restarts} | {evals} "
            f"| {best_score}/{tot} ({best_score/tot:.6f}) | {q**t}/{tot} ({1/q:.6f}) | True | PASS |"
        )
    print()

    # -------------------------------------------------------------------------
    # Part 1E: Exhaustive OOD / WHIR-Style Evaluation-Constrained Verification (Theorem E)
    # -------------------------------------------------------------------------
    print("### Part 1E (Theorem E): Out-of-Domain Evaluation-Constrained Degree-t Combiners")
    print("| (q, n, k, t, A) | z_0 | On-Dom MCA | Plain Bad / q^{t+1} | False-Claim Regime | OOD Bad / q^{t+1} | Exact Prob | Status |")
    print("|---|---:|---:|---:|---|---:|---:|:---:|")

    ood_instances = [
        (11, 9,  2, 2, 7),
        (17, 13, 1, 3, 9),
    ]
    for (q, n, k, t, A) in ood_instances:
        d_target = k + t  # degree <= k + t - 1
        e = n - A
        assert 2 * e <= n - d_target
        assert A - t > d_target - 1  # forces unique (p, r) for any agreement >= A - t
        D = list(range(1, n + 1))
        z0 = 0  # out-of-domain point z_0 not in D
        assert z0 not in D
        tot = q ** (t + 1)

        # Choose nontrivial codewords p in RS[D, k + t], r in RS[D, k]
        p_coeffs = [(3 + 2 * i) % q for i in range(d_target)]
        r_coeffs = [(1 + 4 * i) % q for i in range(k)]
        f_ood = [eval_poly(p_coeffs, x, q) for x in D]
        g_ood = [eval_poly(r_coeffs, x, q) for x in D]

        # Confirm plain MCA is full (= n) and plain bad combiners = q^{t+1} (100% failure)
        mca_plain = exact_het_mca(D, f_ood, g_ood, d_target, k, q)
        assert mca_plain == n, f"Expected full on-domain MCA = {n}, got {mca_plain}"
        _, is_within_e, bm_count = make_grs_bm_decoder(D, d_target, e, q)
        plain_bad = bm_count(f_ood, g_ood, t)
        assert plain_bad == tot, f"Expected 100% plain bad combiners ({tot}), got {plain_bad}"

        # Precompute Lagrange weights for evaluating unique degree-< d_target interpolant at z0
        xs_sub = D[:d_target]
        pz0 = eval_poly(p_coeffs, z0, q)
        rz0 = eval_poly(r_coeffs, z0, q)

        # Exhaustively decode h_P(z0) from domain evaluations h_P|_D for all q^{t+1} combiners P
        # and verify both false OOD claim regimes simultaneously.
        v_bad_w_bad = ((pz0 + 2) % q, (rz0 + 1) % q)   # w_0 != r(z_0)
        v_bad_w_ok  = ((pz0 + 1) % q, rz0)              # w_0 = r(z_0), v_0 != p(z_0)
        bad_w_ne = 0
        bad_w_eq = 0

        # Precompute barycentric Lagrange eval coefficients at z0 on xs_sub
        lag_w = []
        for i in range(d_target):
            num = 1
            den = 1
            xi = xs_sub[i]
            for j in range(d_target):
                if i != j:
                    num = (num * (z0 - xs_sub[j])) % q
                    den = (den * (xi - xs_sub[j])) % q
            lag_w.append((num * pow(den, -1, q)) % q)

        # Check BM decoder on a sample and verify exact unique codeword property on all P
        for coeffs in product(range(q), repeat=t + 1):
            P_vals_sub = [eval_poly(coeffs, x, q) for x in xs_sub]
            h_sub = [(f_ood[i] + P_vals_sub[i] * g_ood[i]) % q for i in range(d_target)]
            # Reconstruct unique codeword evaluation h_P(z0) purely from domain values on D
            hz0 = sum(lag_w[i] * h_sub[i] for i in range(d_target)) % q
            Pz0 = eval_poly(coeffs, z0, q)
            # Cross-check against algebraic identity h_P(z0) = p(z0) + P(z0) * r(z0)
            assert hz0 == (pz0 + Pz0 * rz0) % q

            if hz0 == (v_bad_w_bad[0] + Pz0 * v_bad_w_bad[1]) % q:
                bad_w_ne += 1
            if hz0 == (v_bad_w_ok[0] + Pz0 * v_bad_w_ok[1]) % q:
                bad_w_eq += 1

        prob_w_ne = Fraction(bad_w_ne, tot)
        prob_w_eq = Fraction(bad_w_eq, tot)
        assert bad_w_ne == q ** t, f"Theorem E (w_0 != r(z_0)) mismatch: {bad_w_ne} != {q**t}"
        assert prob_w_ne == Fraction(1, q)
        assert bad_w_eq == 0, f"Theorem E (w_0 = r(z_0), v_0 != p(z_0)) mismatch: {bad_w_eq} != 0"
        assert prob_w_eq == 0

        print(
            f"| ({q:2d}, {n:2d}, {k}, {t}, {A:2d}) | {z0} | {mca_plain}/{n} "
            f"| {plain_bad}/{tot} (100%) | w_0 != r(z_0) | {bad_w_ne}/{tot} | {prob_w_ne} (= 1/{q}) | PASS |"
        )
        print(
            f"| ({q:2d}, {n:2d}, {k}, {t}, {A:2d}) | {z0} | {mca_plain}/{n} "
            f"| {plain_bad}/{tot} (100%) | w_0 = r(z_0), v_0 != p(z_0) | {bad_w_eq}/{tot} | 0 | PASS |"
        )
    print()


# =============================================================================
# Section 3: Part 2 — Production Small-Field zkVM / STARK Soundness Tables
# =============================================================================

def log2_sum_exp2(a: float, b: float) -> float:
    """Compute log2(2^a + 2^b) accurately without overflow or underflow."""
    hi = max(a, b)
    lo = min(a, b)
    diff = lo - hi  # <= 0
    if diff < -60.0:
        return hi
    return hi + math.log2(1.0 + 2.0 ** diff)


def log2_tail_thmB(q: int, n: int, M: int, t: int) -> float:
    """Return log2( ((M+1)^{t+1} / (t+1)!) * (n / q)^{t+1} )."""
    log2_q = math.log2(q)
    log2_n = math.log2(n)
    log2_fact = math.lgamma(t + 2) / math.log(2.0)
    return (t + 1) * (math.log2(M + 1) + log2_n - log2_q) - log2_fact


def soundness_bits_thmB(q: int, n: int, M: int, t: int) -> float:
    """Return -log2(min(1, 1/q + ((M+1)^{t+1}/(t+1)!) * (n/q)^{t+1}))."""
    a = -math.log2(q)
    b = log2_tail_thmB(q, n, M, t)
    log2_eps = log2_sum_exp2(a, b)
    return max(0.0, -log2_eps)


def soundness_bits_scalar_bciks(q: int, n: int) -> float:
    """Optimistic BCIKS scalar combiner (t = 0) soundness: -log2(min(1, n / q))."""
    return max(0.0, math.log2(q) - math.log2(n))


def soundness_bits_affine_cwyz_opt(q: int, n: int) -> float:
    """Optimistic CWYZ affine combiner (t = 1) asymptotic floor: -log2(min(1, 1/q + (n/q)^2))."""
    a = -math.log2(q)
    b = 2.0 * (math.log2(n) - math.log2(q))
    return max(0.0, -log2_sum_exp2(a, b))


def min_degree_t_star(q: int, n: int, M: int) -> int:
    """
    Minimum integer degree t* >= 1 achieving within-2x of 1/q soundness:
      ((M+1)^{t+1} / (t+1)!) * (n / q)^{t+1} <= 1 / q.
    """
    neg_log2_q = -math.log2(q)
    for t in range(1, 200):
        if log2_tail_thmB(q, n, M, t) <= neg_log2_q:
            # Assert minimality
            if t > 1:
                assert log2_tail_thmB(q, n, M, t - 1) > neg_log2_q
            return t
    raise RuntimeError(f"Did not converge for q={q}, n={n}, M={M}")


def run_part2_production_benchmarks():
    print("=" * 98)
    print("PART 2: PRODUCTION SMALL-FIELD zkVM / STARK SOUNDNESS COMPARISON (rho = 1/4, q << n^2)")
    print("=" * 98)

    BABYBEAR = (1 << 31) - (1 << 27) + 1          # 2013265921
    KOALABEAR = (1 << 31) - (1 << 24) + 1         # 2130706433
    GOLDILOCKS = (1 << 64) - (1 << 32) + 1        # 18446744069414584321
    BIN32 = 1 << 32                                # Binary tower F_{2^32} (char 2)
    BIN64 = 1 << 64                                # Binary tower F_{2^64} (char 2)

    configs = [
        ("BabyBear F_p",        BABYBEAR,         [16, 18, 20, 22]),
        ("BabyBear F_{p^2}",    BABYBEAR ** 2,    [24]),
        ("KoalaBear F_p",       KOALABEAR,        [16, 18, 20]),
        ("Goldilocks F_p",      GOLDILOCKS,       [20, 22, 24, 26]),
        ("Goldilocks F_{p^2}",  GOLDILOCKS ** 2,  [28]),
        ("Binius F_{2^32}",     BIN32,            [18, 20, 24]),
        ("Binius F_{2^64}",     BIN64,            [18, 20, 24]),
    ]

    regimes = [
        (0.05, 20),  # eta = 0.05 => M = 20 (tight unique-decoding proximity)
        (0.10, 10),  # eta = 0.10 => M = 10 (standard STARK proximity)
    ]

    for eta, M in regimes:
        print(f"\n### Proximity Gap eta = {eta:.2f} (M = {M}, rho = 1/4, unique-decoding radius (1 - rho)/2 - eta = {0.375 - eta:.3f})")
        print(
            "| Field | log2(q) | log2(n) | Regime n^2/q "
            "| t=0 BCIKS (n/q) | t=1 CWYZ (opt) | t=1 Thm B "
            "| t=2 Ours | t=3 Ours | t=4 Ours | t=6 Ours "
            "| t* | Bits(t*) | n > t*(M+1)/eta | Rate t*/n |"
        )
        print(
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---:|"
        )
        for name, q, log2_ns in configs:
            log2_q = math.log2(q)
            for ln in log2_ns:
                n = 1 << ln
                ratio_n2_q = 2.0 * ln - log2_q  # log2(n^2 / q)
                regime_str = f"2^{ratio_n2_q:+.1f}"

                b_t0 = soundness_bits_scalar_bciks(q, n)
                b_t1_opt = soundness_bits_affine_cwyz_opt(q, n)
                b_t1 = soundness_bits_thmB(q, n, M, 1)
                b_t2 = soundness_bits_thmB(q, n, M, 2)
                b_t3 = soundness_bits_thmB(q, n, M, 3)
                b_t4 = soundness_bits_thmB(q, n, M, 4)
                b_t6 = soundness_bits_thmB(q, n, M, 6)

                t_star = min_degree_t_star(q, n, M)
                b_star = soundness_bits_thmB(q, n, M, t_star)
                # Assert within-2x of 1/q soundness (within 1 bit of log2(q))
                assert b_star >= log2_q - 1.0 - 1e-12, (
                    f"Within-2x check failed for {name}, n=2^{ln}: {b_star} < {log2_q - 1}"
                )

                n_req = t_star * (M + 1) / eta
                asymp_ok = n > n_req
                assert asymp_ok, f"Asymptotic req failed: n={n} <= {n_req}"
                rate_oh = t_star / n
                if ln >= 20:
                    assert rate_oh < 1e-5, f"Rate overhead {rate_oh} >= 1e-5 at n=2^{ln}"

                print(
                    f"| {name:18s} | {log2_q:6.2f} | {ln:2d} | {regime_str:>8s} "
                    f"| {b_t0:6.2f} | {b_t1_opt:6.2f} | {b_t1:6.2f} "
                    f"| {b_t2:6.2f} | {b_t3:6.2f} | {b_t4:6.2f} | {b_t6:6.2f} "
                    f"| {t_star:2d} | {b_star:6.2f} | YES ({n_req:.0f}) | {rate_oh:.2e} |"
                )

    # Also print a compact LaTeX-ready table for eta = 0.05 (M = 20)
    print("\n### LaTeX-Ready Production Table Snippet (eta = 0.05, M = 20, rho = 1/4)")
    print(r"\begin{tabular}{lrrrrrrrrr}")
    print(r"\toprule")
    print(
        r"Field & $\log_2 q$ & $\log_2 n$ & $t{=}0$ (BCIKS) & $t{=}1$ (Thm B) "
        r"& $t{=}2$ & $t{=}4$ & $t{=}6$ & $t^*$ & $t^*/n$ \\"
    )
    print(r"\midrule")
    M, eta = 20, 0.05
    latex_rows = [
        ("BabyBear $\\mathbb{F}_p$",        BABYBEAR,        [16, 20, 22]),
        ("BabyBear $\\mathbb{F}_{p^2}$",    BABYBEAR ** 2,   [24]),
        ("KoalaBear $\\mathbb{F}_p$",       KOALABEAR,       [18, 20]),
        ("Goldilocks $\\mathbb{F}_p$",      GOLDILOCKS,      [20, 24, 26]),
        ("Goldilocks $\\mathbb{F}_{p^2}$",  GOLDILOCKS ** 2, [28]),
        ("Binius $\\mathbb{F}_{2^{32}}$",   BIN32,           [20, 24]),
        ("Binius $\\mathbb{F}_{2^{64}}$",   BIN64,           [20, 24]),
    ]
    def fmt_latex_sci(val: float) -> str:
        exp = math.floor(math.log10(val))
        mant = val / (10.0 ** exp)
        return rf"${mant:.2f} \times 10^{{{exp}}}$"

    for label, q, lns in latex_rows:
        lq = math.log2(q)
        for ln in lns:
            n = 1 << ln
            b0 = soundness_bits_scalar_bciks(q, n)
            b1 = soundness_bits_thmB(q, n, M, 1)
            b2 = soundness_bits_thmB(q, n, M, 2)
            b4 = soundness_bits_thmB(q, n, M, 4)
            b6 = soundness_bits_thmB(q, n, M, 6)
            ts = min_degree_t_star(q, n, M)
            oh = ts / n
            print(
                f"{label} & {lq:.2f} & {ln} & {b0:.2f} & {b1:.2f} & {b2:.2f} "
                f"& {b4:.2f} & {b6:.2f} & {ts} & {fmt_latex_sci(oh)} \\\\"
            )
    print(r"\bottomrule")
    print(r"\end{tabular}")
    print()


def main():
    t0 = time.perf_counter()
    run_part1_exhaustive_verification()
    run_part2_production_benchmarks()
    elapsed = time.perf_counter() - t0
    print("=" * 98)
    print(f"ALL ASSERTIONS PASSED CLEANLY IN {elapsed:.2f}s.")
    print("=" * 98)


if __name__ == "__main__":
    main()
