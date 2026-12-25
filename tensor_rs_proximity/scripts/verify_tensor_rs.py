#!/usr/bin/env python3
"""
Computational Verification & Benchmark Suite for Full Unique-Decoding
Proximity Gaps for Reed-Solomon Tensor Codes.

Self-contained, deterministic, standard-library-only verification script covering:
  1. Exact Finite-Field (F_257) 5-Step Forney-GMD Layer-Cake Verification Suite:
     - All 6 boundary parities: (d1, d2) in {(5,5), (5,6), (6,5), (6,6),
       (5,4) with k1=1, (4,1) with d2=1} at maximum unique-decoding radius
       e = (d1*d2 - 1) // 2 under both row-concentrated and adversarial
       inner-misdecoding/failure error patterns.
     - Exact sharpness witnesses:
       (a) Uniqueness counterexample at e = d1*d2/2 (even d1*d2) with two
           distinct correlated-agreement pairs (C*, 0) and (0, C*) and two
           equidistant codewords for every alpha not in {0, 1}.
       (b) Adversarial |E| = e + 1 cancellation witness achieving exact
           |G| = e + 1 close points, proving M >= e + 1 is strictly necessary.
  2. Exact Threshold Recurrence & Zero-Exponential-Blowup Benchmark (m = 2..10):
     - Exact sharpened recurrence with ceil(D_{r-1}/2) parity factor and
       mandatory Step-5 fix max(n_r, floor((D_r + 1)/2)).
     - Closed-form bound verification M_m <= m * N_m * max(1, D_m / d_max)
       across balanced, unbalanced, and randomized stress-test tensors.
     - Exact parity-sharpening gain vs naive D_{r-1}.
  3. Cryptographic Application Comparison Table:
     - General-linear d/3 proximity gaps vs full unique-decoding d/2 RS tensor
       proximity gaps on 2D/3D/4D/10D deployments (PeerDAS/Ethereum DAS,
       Ligero/Brakedown-style RS tensor, 3D/4D hypercube, m=10 tensor).
     - Exact 1.5x proximity radius gain, soundness error (lines, s-dimensional
       subspaces, log-randomness tensor batching), and query-complexity reduction.
"""

from __future__ import annotations

import math
import random
import time
from typing import Dict, List, Optional, Sequence, Tuple

# =============================================================================
# Section 0: Exact Finite-Field Arithmetic over F_257 and Reed-Solomon Primitives
# =============================================================================

Q = 257  # Prime field F_257
INV = [0] + [pow(a, Q - 2, Q) for a in range(1, Q)]


def poly_eval(coeffs: Sequence[int], x: int) -> int:
    """Evaluate polynomial sum_i coeffs[i] * x^i in F_257 via Horner's rule."""
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % Q
    return acc


def poly_mul(a: Sequence[int], b: Sequence[int]) -> List[int]:
    """Multiply two polynomials over F_257."""
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % Q
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_divmod(num: Sequence[int], den: Sequence[int]) -> Tuple[List[int], List[int]]:
    """Exact polynomial division over F_257 returning (quotient, remainder)."""
    rem = list(num)
    while rem and rem[-1] == 0:
        rem.pop()
    d = list(den)
    while d and d[-1] == 0:
        d.pop()
    if not d:
        raise ZeroDivisionError("Polynomial division by zero")
    deg_d = len(d) - 1
    inv_lead = INV[d[-1]]
    if len(rem) - 1 < deg_d:
        return [], rem
    quot = [0] * (len(rem) - deg_d)
    while rem and len(rem) - 1 >= deg_d:
        shift = len(rem) - 1 - deg_d
        coef = (rem[-1] * inv_lead) % Q
        quot[shift] = coef
        for i in range(deg_d + 1):
            rem[shift + i] = (rem[shift + i] - coef * d[i]) % Q
        while rem and rem[-1] == 0:
            rem.pop()
    while quot and quot[-1] == 0:
        quot.pop()
    return quot, rem


def nullspace_vector(matrix: List[List[int]]) -> Optional[List[int]]:
    """Find a nonzero vector v in F_257^cols with matrix * v = 0, or None."""
    if not matrix:
        return None
    rows = len(matrix)
    cols = len(matrix[0])
    A = [row[:] for row in matrix]
    pivot_cols: List[int] = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = -1
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = INV[A[r][c]]
        row_r = A[r]
        for j in range(c, cols):
            row_r[j] = (row_r[j] * inv_p) % Q
        for i in range(rows):
            if i != r and A[i][c] != 0:
                factor = A[i][c]
                row_i = A[i]
                for j in range(c, cols):
                    row_i[j] = (row_i[j] - factor * row_r[j]) % Q
        pivot_cols.append(c)
        r += 1
    if len(pivot_cols) == cols:
        return None
    piv_set = set(pivot_cols)
    free_col = next(c for c in range(cols) if c not in piv_set)
    v = [0] * cols
    v[free_col] = 1
    for i, pc in enumerate(pivot_cols):
        v[pc] = (-A[i][free_col]) % Q
    return v


def lagrange_interpolate(xs: Sequence[int], ys: Sequence[int]) -> List[int]:
    """Interpolate the unique polynomial of degree < len(xs) over F_257."""
    k = len(xs)
    res = [0] * k
    for i in range(k):
        basis = [1]
        denom = 1
        xi = xs[i]
        for j in range(k):
            if i == j:
                continue
            basis = poly_mul(basis, [(-xs[j]) % Q, 1])
            denom = (denom * (xi - xs[j])) % Q
        scale = (ys[i] * INV[denom]) % Q
        for idx, c in enumerate(basis):
            res[idx] = (res[idx] + scale * c) % Q
    while res and res[-1] == 0:
        res.pop()
    return res


def rs_encode(coeffs: Sequence[int], domain: Sequence[int]) -> List[int]:
    """Encode polynomial coefficients of degree < k on evaluation domain."""
    return [poly_eval(coeffs, x) for x in domain]


def rs_min_weight_codeword(domain: Sequence[int], k: int) -> List[int]:
    """Construct a minimum-weight codeword (weight d = n - k + 1) in RS[domain, k]."""
    poly = [1]
    for r in range(k - 1):
        poly = poly_mul(poly, [(-domain[r]) % Q, 1])
    cw = rs_encode(poly, domain)
    assert sum(1 for v in cw if v != 0) == len(domain) - k + 1
    return cw


def rs_decode_errors_erasures(
    word: Sequence[int],
    domain: Sequence[int],
    k: int,
    erasures: Sequence[int] = (),
) -> Optional[Tuple[List[int], List[int], int]]:
    """
    Exact Berlekamp-Welch error-and-erasure unique decoder for RS[domain, k].
    Corrects any pattern with 2*E + S <= d - 1 = n - k.

    Returns (full_codeword, poly_coeffs, num_non_erased_errors) or None.
    """
    n = len(domain)
    erasure_set = set(erasures)
    active = [j for j in range(n) if j not in erasure_set]
    n_act = len(active)
    if n_act < k:
        return None

    e_max = (n_act - k) // 2
    if e_max == 0:
        # Pure erasure decoding: interpolate from first k active points and check all active
        xs = [domain[j] for j in active[:k]]
        ys = [word[j] for j in active[:k]]
        f = lagrange_interpolate(xs, ys)
        cw = rs_encode(f, domain)
        errs = sum(1 for j in active if cw[j] != word[j])
        if errs == 0:
            return cw, f, 0
        return None

    # Berlekamp-Welch linear system on active positions:
    # Q(x_j) - y_j * E(x_j) = 0, deg Q < k + e_max, deg E <= e_max
    num_q = k + e_max
    num_e = e_max + 1
    mat: List[List[int]] = []
    for j in active:
        x = domain[j]
        y = word[j]
        row = [0] * (num_q + num_e)
        xp = 1
        for t in range(num_q):
            row[t] = xp
            xp = (xp * x) % Q
        xp = 1
        neg_y = (-y) % Q
        for t in range(num_e):
            row[num_q + t] = (neg_y * xp) % Q
            xp = (xp * x) % Q
        mat.append(row)

    sol = nullspace_vector(mat)
    if sol is None:
        return None
    q_poly = sol[:num_q]
    e_poly = sol[num_q:]
    if not any(e_poly):
        return None
    f_poly, rem = poly_divmod(q_poly, e_poly)
    if rem or len(f_poly) > k:
        return None
    cw = rs_encode(f_poly, domain)
    errs = sum(1 for j in active if cw[j] != word[j])
    if errs <= e_max:
        return cw, f_poly, errs
    return None


def rs_is_codeword(word: Sequence[int], domain: Sequence[int], k: int) -> bool:
    """Check whether word lies in RS[domain, k]."""
    f = lagrange_interpolate(domain[:k], word[:k])
    return rs_encode(f, domain) == list(word)


def tensor_encode(
    msg: List[List[int]], D1: Sequence[int], D2: Sequence[int]
) -> List[List[int]]:
    """Encode k1 x k2 message matrix into RS[D1, k1] (x) RS[D2, k2] (n1 x n2)."""
    k1 = len(msg)
    n1, n2 = len(D1), len(D2)
    # Encode rows first (into C2), then columns (into C1)
    row_enc = [rs_encode(msg[r], D2) for r in range(k1)]
    out = [[0] * n2 for _ in range(n1)]
    for j in range(n2):
        col_coeffs = [row_enc[r][j] for r in range(k1)]
        col_cw = rs_encode(col_coeffs, D1)
        for i in range(n1):
            out[i][j] = col_cw[i]
    return out


def tensor_is_codeword(
    M: List[List[int]], D1: Sequence[int], k1: int, D2: Sequence[int], k2: int
) -> bool:
    """Verify M in RS[D1, k1] (x) RS[D2, k2]: all columns in C1 and all rows in C2."""
    n1, n2 = len(D1), len(D2)
    for i in range(n1):
        if not rs_is_codeword(M[i], D2, k2):
            return False
    for j in range(n2):
        col = [M[i][j] for i in range(n1)]
        if not rs_is_codeword(col, D1, k1):
            return False
    return True


def mat_hamming(A: List[List[int]], B: List[List[int]]) -> int:
    return sum(
        1
        for i in range(len(A))
        for j in range(len(A[0]))
        if A[i][j] != B[i][j]
    )


def mat_lincomb(A: List[List[int]], alpha: int, B: List[List[int]]) -> List[List[int]]:
    return [
        [(A[i][j] + alpha * B[i][j]) % Q for j in range(len(A[0]))]
        for i in range(len(A))
    ]


def mat_sub(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    return [
        [(A[i][j] - B[i][j]) % Q for j in range(len(A[0]))]
        for i in range(len(A))
    ]


def tensor_rs_gmd_decode(
    U: List[List[int]], D1: Sequence[int], k1: int, D2: Sequence[int], k2: int
) -> Optional[Tuple[List[List[int]], int]]:
    """
    Complete Forney-GMD layer-cake unique decoder for RS[D1, k1] (x) RS[D2, k2]
    up to maximum unique-decoding radius e = (d1 * d2 - 1) // 2.

    Returns (codeword, winning_layer) or None if no codeword lies within e.
    """
    n1, n2 = len(D1), len(D2)
    d1 = n1 - k1 + 1
    d2 = n2 - k2 + 1
    e_max = (d1 * d2 - 1) // 2
    num_layers = (d1 + 1) // 2  # ceil(d1 / 2)

    col_decoded: List[Optional[List[int]]] = []
    col_weights: List[int] = []
    for j in range(n2):
        col = [U[i][j] for i in range(n1)]
        res = rs_decode_errors_erasures(col, D1, k1)
        if res is None:
            col_decoded.append(None)
            col_weights.append(d1)  # sentinel > all layers
        else:
            cw, _, wt = res
            col_decoded.append(cw)
            col_weights.append(wt)

    for t in range(num_layers):
        erasures = [j for j in range(n2) if col_weights[j] > t]
        if len(erasures) >= d2:
            continue
        candidate: List[List[int]] = []
        ok = True
        for i in range(n1):
            row_in = [
                0 if col_decoded[j] is None else col_decoded[j][i]
                for j in range(n2)
            ]
            r_res = rs_decode_errors_erasures(row_in, D2, k2, erasures)
            if r_res is None:
                ok = False
                break
            candidate.append(r_res[0])
        if ok and tensor_is_codeword(candidate, D1, k1, D2, k2):
            if mat_hamming(U, candidate) <= e_max:
                return candidate, t
    return None


# =============================================================================
# Section 1: 5-Step Forney-GMD Layer-Cake Verification & Sharpness Witnesses
# =============================================================================


def rs_1d_line_proximity_gap(
    u0: Sequence[int], u1: Sequence[int], domain: Sequence[int], k: int
) -> Optional[Tuple[List[int], List[int], List[int]]]:
    """
    1D RS unique-decoding proximity gap on line u_alpha = u0 + alpha * u1 over F_257.
    Threshold M_1 = n. If > n points alpha decode within e = (d - 1) // 2,
    returns (c0, c1, joint_error_support) with |joint_error_support| <= e;
    otherwise returns None (bad slice).
    """
    n = len(domain)
    d = n - k + 1
    e1 = (d - 1) // 2
    decoded: List[Tuple[int, List[int]]] = []
    for alpha in range(Q):
        u_a = [(u0[i] + alpha * u1[i]) % Q for i in range(n)]
        res = rs_decode_errors_erasures(u_a, domain, k)
        if res is not None:
            decoded.append((alpha, res[0]))
    if len(decoded) <= n:
        return None

    # Recover affine pair (c0, c1) from the first two decoded points and verify
    # joint support <= e1 (guaranteed by 1D RS proximity gap since |decoded| > n).
    # In general, find the dominant affine line across decoded points via pairwise check
    # (here > n points lie on a single affine line, so checking consecutive pairs finds it).
    a0, cw0 = decoded[0]
    a1, cw1 = decoded[1]
    inv_da = INV[(a1 - a0) % Q]
    c1 = [((cw1[i] - cw0[i]) * inv_da) % Q for i in range(n)]
    c0 = [(cw0[i] - a0 * c1[i]) % Q for i in range(n)]
    supp = [i for i in range(n) if u0[i] != c0[i] or u1[i] != c1[i]]
    if len(supp) <= e1 and rs_is_codeword(c0, domain, k) and rs_is_codeword(c1, domain, k):
        return c0, c1, supp

    # Fallback: search all pairs in first e1 + 2 decoded points (pigeonhole guarantees a match)
    limit = min(len(decoded), n + 1)
    for idx1 in range(limit):
        a0, cw0 = decoded[idx1]
        for idx2 in range(idx1 + 1, limit):
            a1, cw1 = decoded[idx2]
            inv_da = INV[(a1 - a0) % Q]
            c1 = [((cw1[i] - cw0[i]) * inv_da) % Q for i in range(n)]
            c0 = [(cw0[i] - a0 * c1[i]) % Q for i in range(n)]
            supp = [i for i in range(n) if u0[i] != c0[i] or u1[i] != c1[i]]
            if len(supp) <= e1 and rs_is_codeword(c0, domain, k) and rs_is_codeword(c1, domain, k):
                return c0, c1, supp
    raise AssertionError("1D RS proximity gap failed despite > n close points!")


def build_adversarial_error_matrices(
    D1: Sequence[int],
    k1: int,
    D2: Sequence[int],
    k2: int,
    pattern: str,
    rng: random.Random,
) -> Tuple[List[List[int]], List[List[int]], int, Dict[str, int]]:
    """
    Construct adversarial error matrices (E0, E1) with joint support size
    exact e = (d1*d2 - 1) // 2.
    - 'row_concentrated': packs all e errors into minimum number of rows.
    - 'hybrid_misdecode': plants an inner-misdecoding attack (d1 - e1 errors
      matching a min-weight codeword of C1 in col 0), an inner-failure attack
      (e1 + 1 errors in col 1), and packs remaining errors into row 0/1.
    """
    n1, n2 = len(D1), len(D2)
    d1 = n1 - k1 + 1
    d2 = n2 - k2 + 1
    e = (d1 * d2 - 1) // 2
    e1 = (d1 - 1) // 2

    E0 = [[0] * n2 for _ in range(n1)]
    E1 = [[0] * n2 for _ in range(n1)]
    used = set()
    meta = {"misdecode_cols": 0, "fail_cols": 0}

    if pattern == "hybrid_misdecode" and e >= d1 - e1 and n2 >= 2:
        # Column 0: exact inner-misdecoding attack!
        # Take min-weight codeword c* of C1 (weight d1). Place d1 - e1 errors
        # matching beta * c* on supp(c*), so col 0 is at distance e1 from
        # P_alpha[:, 0] + (b0 + alpha*b1)*c* != P_alpha[:, 0] for almost all alpha!
        c_star = rs_min_weight_codeword(D1, k1)
        nz_rows = [i for i in range(n1) if c_star[i] != 0]
        assert len(nz_rows) == d1
        b0 = rng.randrange(1, Q)
        b1 = rng.randrange(1, Q)
        for i in nz_rows[: d1 - e1]:
            E0[i][0] = (b0 * c_star[i]) % Q
            E1[i][0] = (b1 * c_star[i]) % Q
            used.add((i, 0))
        meta["misdecode_cols"] = 1

        # Column 1: inner-failure (bad slice) attack if budget allows
        if len(used) + (e1 + 1) <= e and e1 + 1 <= n1:
            # Choose e1 + 1 errors in col 1 that do NOT lie within e1 of any codeword
            # by making them generic random (and verifying col 1 fails decoding at alpha=0)
            for attempt in range(50):
                cand0 = [0] * n1
                cand1 = [0] * n1
                for i in range(e1 + 1):
                    cand0[i] = rng.randrange(1, Q)
                    cand1[i] = rng.randrange(1, Q)
                if rs_decode_errors_erasures(cand0, D1, k1) is None:
                    for i in range(e1 + 1):
                        E0[i][1] = cand0[i]
                        E1[i][1] = cand1[i]
                        used.add((i, 1))
                    meta["fail_cols"] = 1
                    break

    # Pack all remaining errors row-by-row (row-concentrated!), avoiding
    # already-targeted attack columns in hybrid_misdecode so col 0 stays a pure
    # inner-misdecoding column and col 1 stays a pure inner-failure column.
    protected_cols = set()
    if meta["misdecode_cols"] > 0:
        protected_cols.add(0)
    if meta["fail_cols"] > 0:
        protected_cols.add(1)

    rem = e - len(used)
    for pass_idx in range(2):
        for i in range(n1):
            for j in range(n2):
                if rem == 0:
                    break
                if (i, j) in used:
                    continue
                if pass_idx == 0 and j in protected_cols:
                    continue
                E0[i][j] = rng.randrange(1, Q)
                E1[i][j] = rng.randrange(1, Q)
                used.add((i, j))
                rem -= 1
            if rem == 0:
                break
        if rem == 0:
            break

    assert len(used) == e
    return E0, E1, e, meta


def verify_five_step_layer_cake(
    n1: int,
    k1: int,
    n2: int,
    k2: int,
    pattern: str,
    rng: random.Random,
) -> Dict[str, object]:
    """
    Execute and assert EVERY step of the 5-step Forney-GMD Layer-Cake proof
    over F_257 for RS[D1, k1] (x) RS[D2, k2] at radius e = (d1*d2 - 1) // 2.
    """
    D1 = list(range(1, n1 + 1))
    D2 = list(range(1, n2 + 1))
    d1 = n1 - k1 + 1
    d2 = n2 - k2 + 1
    D = d1 * d2
    e = (D - 1) // 2
    e1 = (d1 - 1) // 2
    T = (d1 + 1) // 2  # ceil(d1 / 2)
    M1 = n1
    M2 = n2 * M1 + T * max(n2, (D + 1) // 2)
    assert M2 < Q, f"Need M2 < Q=257 for full-field test, got M2={M2}"

    # Sample two random codewords P0_true, P1_true in RS[D1, k1] (x) RS[D2, k2]
    msg0 = [[rng.randrange(Q) for _ in range(k2)] for _ in range(k1)]
    msg1 = [[rng.randrange(Q) for _ in range(k2)] for _ in range(k1)]
    P0_true = tensor_encode(msg0, D1, D2)
    P1_true = tensor_encode(msg1, D1, D2)
    assert tensor_is_codeword(P0_true, D1, k1, D2, k2)
    assert tensor_is_codeword(P1_true, D1, k1, D2, k2)

    # Plant adversarial errors at exact radius e
    E0, E1, planted_e, meta = build_adversarial_error_matrices(D1, k1, D2, k2, pattern, rng)
    U0 = mat_lincomb(P0_true, 1, E0)
    U1 = mat_lincomb(P1_true, 1, E1)

    # Compute P_alpha across ALL alpha in F_257 via our complete 2D GMD decoder
    G: List[int] = []
    P_map: Dict[int, List[List[int]]] = {}
    for alpha in range(Q):
        U_a = mat_lincomb(U0, alpha, U1)
        dec = tensor_rs_gmd_decode(U_a, D1, k1, D2, k2)
        assert dec is not None, f"GMD decoder failed at alpha={alpha} with error <= {e}"
        P_a, _ = dec
        assert mat_hamming(U_a, P_a) <= e
        G.append(alpha)
        P_map[alpha] = P_a
    assert len(G) == Q > M2

    # -------------------------------------------------------------------------
    # STEP 1: Slice Classification & Static Weight Stabilization (IH on C1)
    # -------------------------------------------------------------------------
    good_slices: Dict[int, Tuple[List[int], List[int], List[int]]] = {}
    bad_slices: List[int] = []
    excluded_alphas = set()

    for j in range(n2):
        u0_col = [U0[i][j] for i in range(n1)]
        u1_col = [U1[i][j] for i in range(n1)]
        gap = rs_1d_line_proximity_gap(u0_col, u1_col, D1, k1)
        if gap is None:
            bad_slices.append(j)
            spurious = []
            for alpha in G:
                ua_col = [(u0_col[i] + alpha * u1_col[i]) % Q for i in range(n1)]
                if rs_decode_errors_erasures(ua_col, D1, k1) is not None:
                    spurious.append(alpha)
            assert len(spurious) <= M1, f"Bad slice decoded {len(spurious)} > M1={M1} times"
            excluded_alphas.update(spurious)
        else:
            c0, c1, supp = gap
            good_slices[j] = (c0, c1, supp)
            # Discard <= |supp| <= e1 <= M1 cancellation points where w_hat_j(alpha) < |supp|
            cancellations = []
            for alpha in G:
                ua_col = [(u0_col[i] + alpha * u1_col[i]) % Q for i in range(n1)]
                ca_col = [(c0[i] + alpha * c1[i]) % Q for i in range(n1)]
                wt = sum(1 for i in range(n1) if ua_col[i] != ca_col[i])
                if wt < len(supp):
                    cancellations.append(alpha)
            assert len(cancellations) <= len(supp) <= e1 <= M1
            excluded_alphas.update(cancellations)

    assert len(excluded_alphas) <= n2 * M1
    G_prime = [a for a in G if a not in excluded_alphas]
    assert len(G_prime) > T * max(n2, (D + 1) // 2)

    # -------------------------------------------------------------------------
    # STEP 2: Static Forney-GMD Layer-Cake Identity & Layer Pigeonholing
    # -------------------------------------------------------------------------
    # Layer weights: 2 for t < T - 1; 2 if d1 even else 1 for t = T - 1 (sum = d1)
    lam = [2] * (T - 1) + ([2] if d1 % 2 == 0 else [1])
    assert sum(lam) == d1

    J_layers = [
        [j for j in range(n2) if j in good_slices and len(good_slices[j][2]) <= t]
        for t in range(T)
    ]
    S_layers = [n2 - len(J_layers[t]) for t in range(T)]
    layer_hits: List[List[int]] = [[] for _ in range(T)]

    max_observed_misdecodes = 0
    for alpha in G_prime:
        P_a = P_map[alpha]
        U_a = mat_lincomb(U0, alpha, U1)
        weighted_sum = 0
        found_layer = False
        for t in range(T):
            E_t = 0
            for j in J_layers[t]:
                c0, c1, _ = good_slices[j]
                ca = [(c0[i] + alpha * c1[i]) % Q for i in range(n1)]
                pa = [P_a[i][j] for i in range(n1)]
                if ca != pa:
                    E_t += 1
            if E_t > max_observed_misdecodes:
                max_observed_misdecodes = E_t
            score = 2 * E_t + S_layers[t]
            weighted_sum += lam[t] * score
            if score <= d2 - 1:
                layer_hits[t].append(alpha)
                found_layer = True
        # Assert the exact weighted Forney-GMD Layer-Cake inequality
        assert weighted_sum <= 2 * mat_hamming(U_a, P_a) <= 2 * e < d1 * d2
        assert found_layer, f"No winning layer at alpha={alpha}"

    # Confirm hybrid_misdecode genuinely triggered active inner-code misdecoding
    if meta["misdecode_cols"] > 0:
        assert max_observed_misdecodes >= 1, "Expected active inner misdecoding in hybrid test"

    # Pigeonhole winning layer t*
    t_star = max(range(T), key=lambda t: len(layer_hits[t]))
    G_tstar = layer_hits[t_star]
    assert len(G_tstar) > max(n2, (D + 1) // 2)

    # -------------------------------------------------------------------------
    # STEP 3 & STEP 4: Punctured Outer RS Recovery on J_{t*} & Exact Lifting
    # -------------------------------------------------------------------------
    J_star = J_layers[t_star]
    D2_punct = [D2[j] for j in J_star]
    assert len(J_star) >= k2, "Active column count must be >= k2 for unique lifting"

    P0_rec = [[0] * n2 for _ in range(n1)]
    P1_rec = [[0] * n2 for _ in range(n1)]
    for i in range(n1):
        v0_row = [good_slices[j][0][i] for j in J_star]
        v1_row = [good_slices[j][1][i] for j in J_star]
        # Punctured 1D RS proximity gap on G_{t*} (|G_{t*}| > n2 >= |J_star|)
        e_punct = (len(J_star) - k2) // 2
        row_decoded: List[Tuple[int, List[int]]] = []
        for alpha in G_tstar:
            va = [(v0_row[idx] + alpha * v1_row[idx]) % Q for idx in range(len(J_star))]
            res = rs_decode_errors_erasures(va, D2_punct, k2)
            assert res is not None and res[2] <= e_punct
            row_decoded.append((alpha, res[1]))  # polynomial coefficients of deg < k2
        # Recover affine polynomial pair (f0, f1) and lift to full domain D2
        a0, f0_a0 = row_decoded[0]
        a1, f0_a1 = row_decoded[1]
        inv_da = INV[(a1 - a0) % Q]
        f0_a0 = f0_a0 + [0] * (k2 - len(f0_a0))
        f0_a1 = f0_a1 + [0] * (k2 - len(f0_a1))
        poly1 = [((f0_a1[m] - f0_a0[m]) * inv_da) % Q for m in range(k2)]
        poly0 = [(f0_a0[m] - a0 * poly1[m]) % Q for m in range(k2)]
        P0_rec[i] = rs_encode(poly0, D2)
        P1_rec[i] = rs_encode(poly1, D2)

    assert tensor_is_codeword(P0_rec, D1, k1, D2, k2)
    assert tensor_is_codeword(P1_rec, D1, k1, D2, k2)

    # Verify exact affine recovery P_alpha == P0_rec + alpha * P1_rec across ALL alpha in F_257!
    for alpha in range(Q):
        P_lin = mat_lincomb(P0_rec, alpha, P1_rec)
        assert P_lin == P_map[alpha], f"Affine mismatch at alpha={alpha}"
    assert P0_rec == P0_true and P1_rec == P1_true

    # -------------------------------------------------------------------------
    # STEP 5: Mandatory Joint Error Support Bound |E| <= e
    # -------------------------------------------------------------------------
    diff0 = mat_sub(U0, P0_rec)
    diff1 = mat_sub(U1, P1_rec)
    joint_supp = [
        (i, j)
        for i in range(n1)
        for j in range(n2)
        if diff0[i][j] != 0 or diff1[i][j] != 0
    ]
    assert len(joint_supp) == planted_e <= e
    # Witness alpha* in G_{t*} with zero cancellations on joint_supp
    alpha_star = next(
        a
        for a in G_tstar
        if all((diff0[i][j] + a * diff1[i][j]) % Q != 0 for i, j in joint_supp)
    )
    assert mat_hamming(mat_lincomb(U0, alpha_star, U1), P_map[alpha_star]) == len(joint_supp)

    return {
        "n1": n1,
        "k1": k1,
        "d1": d1,
        "n2": n2,
        "k2": k2,
        "d2": d2,
        "e": e,
        "M2": M2,
        "pattern": pattern,
        "good_cols": len(good_slices),
        "bad_cols": len(bad_slices),
        "max_misdec": max_observed_misdecodes,
        "G_prime": len(G_prime),
        "t_star": t_star,
        "G_tstar": len(G_tstar),
        "joint_e": len(joint_supp),
    }


def verify_sharpness_uniqueness_counterexample(
    n1: int, k1: int, n2: int, k2: int
) -> Dict[str, int]:
    """
    Sharpness Witness (a): Exact uniqueness counterexample at e_crit = d1*d2 / 2
    for even d1*d2.
    Constructs rank-1 minimum-weight codeword C* = c1 (x) c2, splits supp(C*) = A U B
    with |A| = |B| = e_crit, sets U0 = C*|_A, U1 = C*|_B, and verifies:
      1. TWO distinct correlated-agreement pairs (C*, 0) and (0, C*) at joint error e_crit.
      2. For EVERY alpha not in {0, 1} (and also alpha = 0), P_alpha = C* and
         P'_alpha = alpha * C* are TWO distinct codewords BOTH at exact distance e_crit.
    """
    D1 = list(range(1, n1 + 1))
    D2 = list(range(1, n2 + 1))
    d1, d2 = n1 - k1 + 1, n2 - k2 + 1
    D = d1 * d2
    assert D % 2 == 0, "Need even d1 * d2 for uniqueness counterexample"
    e_crit = D // 2

    c1 = rs_min_weight_codeword(D1, k1)
    c2 = rs_min_weight_codeword(D2, k2)
    C_star = [[(c1[i] * c2[j]) % Q for j in range(n2)] for i in range(n1)]
    assert tensor_is_codeword(C_star, D1, k1, D2, k2)

    supp = [(i, j) for i in range(n1) for j in range(n2) if C_star[i][j] != 0]
    assert len(supp) == D
    A = set(supp[:e_crit])
    B = set(supp[e_crit:])
    assert len(A) == e_crit and len(B) == e_crit and A.isdisjoint(B)

    zero_mat = [[0] * n2 for _ in range(n1)]
    U0 = [[C_star[i][j] if (i, j) in A else 0 for j in range(n2)] for i in range(n1)]
    U1 = [[C_star[i][j] if (i, j) in B else 0 for j in range(n2)] for i in range(n1)]

    # Check Pair 1: (C*, 0) -> joint error support is B of size e_crit
    supp_pair1 = {
        (i, j)
        for i in range(n1)
        for j in range(n2)
        if U0[i][j] != C_star[i][j] or U1[i][j] != 0
    }
    assert supp_pair1 == B and len(supp_pair1) == e_crit

    # Check Pair 2: (0, C*) -> joint error support is A of size e_crit
    supp_pair2 = {
        (i, j)
        for i in range(n1)
        for j in range(n2)
        if U0[i][j] != 0 or U1[i][j] != C_star[i][j]
    }
    assert supp_pair2 == A and len(supp_pair2) == e_crit

    # Verify two distinct equidistant codewords at distance e_crit for every alpha != 1
    equidistant_count = 0
    for alpha in range(Q):
        U_a = mat_lincomb(U0, alpha, U1)
        P_a = C_star
        Q_a = mat_lincomb(zero_mat, alpha, C_star)
        if alpha == 1:
            assert U_a == C_star and P_a == Q_a
            assert mat_hamming(U_a, P_a) == 0
        else:
            assert P_a != Q_a
            assert mat_hamming(U_a, P_a) == e_crit
            assert mat_hamming(U_a, Q_a) == e_crit
            if alpha != 0:
                equidistant_count += 1
    assert equidistant_count == Q - 2

    return {
        "d1": d1,
        "d2": d2,
        "D": D,
        "e_crit": e_crit,
        "pairs": 2,
        "equidistant_alphas_excl_01": equidistant_count,
    }


def verify_sharpness_cancellation_witness(
    n1: int, k1: int, n2: int, k2: int
) -> Dict[str, int]:
    """
    Sharpness Witness (b): Adversarial |E| = e + 1 cancellation witness achieving
    EXACT |G| = e + 1 close points, proving M >= e + 1 is strictly necessary.
    """
    D1 = list(range(1, n1 + 1))
    D2 = list(range(1, n2 + 1))
    d1, d2 = n1 - k1 + 1, n2 - k2 + 1
    D = d1 * d2
    e = (D - 1) // 2

    # Choose e + 1 coordinates E and e + 1 distinct cancellation roots alpha_r = r
    coords = [(r // n2, r % n2) for r in range(e + 1)]
    U0 = [[0] * n2 for _ in range(n1)]
    U1 = [[0] * n2 for _ in range(n1)]
    for r, (i, j) in enumerate(coords):
        U0[i][j] = (-r) % Q
        U1[i][j] = 1

    zero_mat = [[0] * n2 for _ in range(n1)]
    close_alphas: List[int] = []
    for alpha in range(Q):
        U_a = mat_lincomb(U0, alpha, U1)
        dec = tensor_rs_gmd_decode(U_a, D1, k1, D2, k2)
        if dec is not None:
            cw, _ = dec
            assert mat_hamming(U_a, cw) <= e
            assert cw == zero_mat, f"Unexpected nonzero close codeword at alpha={alpha}"
            close_alphas.append(alpha)

    # Exact set of close points is {0, 1, ..., e} of cardinality e + 1
    assert close_alphas == list(range(e + 1))
    assert len(close_alphas) == e + 1

    # Joint error to (0, 0) is e + 1 > e, and no other affine pair can have joint
    # error <= e because that would force all Q = 257 points into G.
    joint_err_zero = sum(
        1 for i in range(n1) for j in range(n2) if U0[i][j] != 0 or U1[i][j] != 0
    )
    assert joint_err_zero == e + 1

    return {
        "d1": d1,
        "d2": d2,
        "e": e,
        "planted_E": e + 1,
        "exact_G": len(close_alphas),
    }


# =============================================================================
# Section 2: Exact Threshold Recurrence & Zero-Exponential-Blowup Benchmark
# =============================================================================


def compute_threshold_recurrence(
    axes: Sequence[Tuple[int, int]],
    enforce_sorted: bool = True,
) -> Dict[str, object]:
    """
    Compute exact sharpened threshold M_m and naive threshold M_m_naive for
    tensor product of RS codes with axis parameters (n_i, k_i).

    Axes are sorted by d_i = n_i - k_i + 1 non-decreasing when enforce_sorted=True.
    Recurrence:
      M_1 = n_1
      M_r = n_r * M_{r-1} + ceil(D_{r-1} / 2) * max(n_r, floor((D_r + 1) / 2))
    Naive recurrence (without ceil(D_{r-1}/2) parity sharpening):
      M_1_naive = n_1
      M_r_naive = n_r * M_{r-1}_naive + D_{r-1} * max(n_r, floor((D_r + 1) / 2))
    """
    items = [(n, k, n - k + 1) for n, k in axes]
    for n, k, d in items:
        assert 1 <= k <= n and d == n - k + 1
    if enforce_sorted:
        items.sort(key=lambda t: (t[2], t[0]))

    m = len(items)
    n1, _, d1 = items[0]
    N_r = n1
    D_r = d1
    M_r = n1
    M_r_naive = n1

    for r in range(1, m):
        nr, _, dr = items[r]
        D_prev = D_r
        N_r *= nr
        D_r *= dr
        step5_factor = max(nr, (D_r + 1) // 2)  # max(n_r, e_r + 1)
        parity_factor = (D_prev + 1) // 2       # ceil(D_{r-1} / 2)
        M_r = nr * M_r + parity_factor * step5_factor
        M_r_naive = nr * M_r_naive + D_prev * step5_factor

    d_max = max(d for _, _, d in items)
    closed_bound = m * N_r * max(1, D_r // d_max)
    if enforce_sorted:
        assert M_r <= closed_bound, (
            f"Closed-form bound violated! M_m={M_r} > bound={closed_bound}"
        )

    return {
        "m": m,
        "axes_sorted": items,
        "N": N_r,
        "D": D_r,
        "d_max": d_max,
        "e_half": (D_r - 1) // 2,
        "e_third": (D_r - 1) // 3,
        "M": M_r,
        "M_naive": M_r_naive,
        "closed_bound": closed_bound,
        "M_over_N2": M_r / (N_r * N_r),
        "parity_gain": M_r_naive / M_r,
        "bound_ratio": M_r / closed_bound,
    }


def query_complexity(lam_bits: int, delta: float) -> int:
    """Minimum number of random queries Q = ceil(lambda / (-log2(1 - delta)))."""
    assert 0.0 < delta < 1.0
    return math.ceil(lam_bits / (-math.log2(1.0 - delta)))


# =============================================================================
# Main Driver & Formatted Tables
# =============================================================================


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(20261225)

    # =========================================================================
    # PART 1: EXACT F_257 FORNEY-GMD LAYER-CAKE & SHARPNESS VERIFICATION
    # =========================================================================
    print("=" * 98)
    print("PART 1: EXACT F_257 5-STEP FORNEY-GMD LAYER-CAKE VERIFICATION SUITE")
    print("=" * 98)

    boundary_cases = [
        # (label, n1, k1, n2, k2)
        ("(5,5) odd x odd", 8, 4, 8, 4),
        ("(5,6) odd x even", 8, 4, 9, 4),
        ("(6,5) even x odd", 9, 4, 8, 4),
        ("(6,6) even x even", 9, 4, 9, 4),
        ("(5,4) k1=1 rep", 5, 1, 7, 4),
        ("(4,1) d2=1 full", 7, 4, 5, 5),
    ]

    hdr1 = (
        f"{'Case (d1,d2)':<18} {'Pattern':<16} {'[n1,k1]x[n2,k2]':<16} "
        f"{'e':>3} {'M2':>4} {'Good/Bad':>8} {'MisD':>4} {'|G\'|':>4} "
        f"{'t*':>2} {'|Gt*|':>5} {'Status':>6}"
    )
    print(hdr1)
    print("-" * len(hdr1))

    total_gmd_checks = 0
    for label, n1, k1, n2, k2 in boundary_cases:
        for pat in ("row_concentrated", "hybrid_misdecode"):
            res = verify_five_step_layer_cake(n1, k1, n2, k2, pat, rng)
            total_gmd_checks += 1
            dims = f"[{n1},{k1}]x[{n2},{k2}]"
            gb = f"{res['good_cols']}/{res['bad_cols']}"
            print(
                f"{label:<18} {pat:<16} {dims:<16} "
                f"{res['e']:>3} {res['M2']:>4} {gb:>8} {res['max_misdec']:>4} "
                f"{res['G_prime']:>4} {res['t_star']:>2} {res['G_tstar']:>5} {'PASS':>6}"
            )

    print(
        f"\nAll {total_gmd_checks} full-field (257-point) 5-step Forney-GMD "
        f"layer-cake verifications PASSED (exact affine recovery P_alpha = P0 + alpha*P1)."
    )

    # Sharpness witnesses (a) and (b)
    print("\n--- Exact Sharpness Witnesses over F_257 ---")
    uniq_cases = [
        ("(5,6) odd x even", 8, 4, 9, 4),
        ("(6,6) even x even", 9, 4, 9, 4),
        ("(5,4) k1=1 rep", 5, 1, 7, 4),
    ]
    for label, n1, k1, n2, k2 in uniq_cases:
        u = verify_sharpness_uniqueness_counterexample(n1, k1, n2, k2)
        print(
            f"  [Witness (a) Uniqueness @ d1*d2/2] {label:<18} | "
            f"D={u['D']:>2}, e_crit={u['e_crit']:>2} | "
            f"2 CA pairs (C*,0) & (0,C*) @ joint err {u['e_crit']} | "
            f"2 distinct equidistant cws for all {u['equidistant_alphas_excl_01']}/255 "
            f"alpha not in {{0,1}} -> PASS"
        )

    cancel_cases = [
        ("(5,5) odd x odd", 8, 4, 8, 4),
        ("(5,6) odd x even", 8, 4, 9, 4),
        ("(6,6) even x even", 9, 4, 9, 4),
        ("(5,4) k1=1 rep", 5, 1, 7, 4),
        ("(4,1) d2=1 full", 7, 4, 5, 5),
    ]
    for label, n1, k1, n2, k2 in cancel_cases:
        c = verify_sharpness_cancellation_witness(n1, k1, n2, k2)
        print(
            f"  [Witness (b) Cancellation @ e+1  ] {label:<18} | "
            f"e={c['e']:>2}, |E|={c['planted_E']:>2} | "
            f"exact |G|={c['exact_G']:>2} close points (no CA <= {c['e']}) "
            f"-> proves M >= e+1 -> PASS"
        )

    # =========================================================================
    # PART 2: EXACT THRESHOLD RECURRENCE & ZERO-EXPONENTIAL-BLOWUP BENCHMARK
    # =========================================================================
    print("\n" + "=" * 98)
    print("PART 2: EXACT THRESHOLD RECURRENCE & ZERO-EXPONENTIAL-BLOWUP BENCHMARK (m = 2..10)")
    print("=" * 98)

    benchmark_tensors: List[Tuple[str, List[Tuple[int, int]]]] = [
        # Balanced tensors (m = 2, 3, 4, 5, 8, 10)
        ("Bal m=2 (256,128)^2", [(256, 128)] * 2),
        ("Bal m=2 (512,128)^2", [(512, 128)] * 2),
        ("Bal m=3 (64,32)^3", [(64, 32)] * 3),
        ("Bal m=4 (16,8)^4", [(16, 8)] * 4),
        ("Bal m=5 (8,4)^5", [(8, 4)] * 5),
        ("Bal m=8 (4,2)^8", [(4, 2)] * 8),
        ("Bal m=10 (4,2)^10", [(4, 2)] * 10),
        # Unbalanced tensors (m = 2, 3, 4, 5, 8, 10)
        ("Unbal m=2 (16,8)x(256,128)", [(16, 8), (256, 128)]),
        ("Unbal m=3 (8,4)x(32,16)x(128,64)", [(8, 4), (32, 16), (128, 64)]),
        ("Unbal m=4 (4,2)..(64,32)", [(4, 2), (8, 4), (16, 8), (64, 32)]),
        ("Unbal m=5 (4,3)..(32,16)", [(4, 3), (4, 2), (8, 4), (16, 8), (32, 16)]),
        ("Unbal m=8 (4,3)^4x(8,4)^4", [(4, 3)] * 4 + [(8, 4)] * 4),
        ("Unbal m=10 (4,3)^5x(4,2)^5", [(4, 3)] * 5 + [(4, 2)] * 5),
    ]

    hdr2 = (
        f"{'Tensor Family':<33} {'m':>2} {'N_m':>10} {'D_m':>10} "
        f"{'M_m (sharp)':>14} {'M_m/N_m^2':>11} {'ParityGain':>10} {'M/Bound':>8}"
    )
    print(hdr2)
    print("-" * len(hdr2))

    for name, axes in benchmark_tensors:
        r = compute_threshold_recurrence(axes, enforce_sorted=True)
        print(
            f"{name:<33} {r['m']:>2} {r['N']:>10,} {r['D']:>10,} "
            f"{r['M']:>14,} {r['M_over_N2']:>11.6f} "
            f"{r['parity_gain']:>9.4f}x {r['bound_ratio']:>8.4f}"
        )

    # Show ordering optimization gain on an unbalanced 2D and 4D tensor
    r_opt2 = compute_threshold_recurrence([(16, 8), (256, 128)], enforce_sorted=True)
    r_rev2 = compute_threshold_recurrence([(256, 128), (16, 8)], enforce_sorted=False)
    r_opt4 = compute_threshold_recurrence([(4, 2), (8, 4), (16, 8), (64, 32)], enforce_sorted=True)
    r_rev4 = compute_threshold_recurrence([(64, 32), (16, 8), (8, 4), (4, 2)], enforce_sorted=False)
    print(
        f"\nAxis-ordering gain (d_1 <= ... <= d_m vs reversed):"
        f"\n  2D (16,8)x(256,128): M_sorted={r_opt2['M']:,} vs M_rev={r_rev2['M']:,} "
        f"({r_rev2['M']/r_opt2['M']:.2f}x smaller)"
        f"\n  4D (4,2)x(8,4)x(16,8)x(64,32): M_sorted={r_opt4['M']:,} vs M_rev={r_rev4['M']:,} "
        f"({r_rev4['M']/r_opt4['M']:.2f}x smaller)"
    )

    # Randomized + edge-case stress test of closed-form bound across m in {2,3,4,5,8,10}
    stress_count = 0
    for m_dim in (2, 3, 4, 5, 8, 10):
        for _ in range(200):
            axes = []
            for _axis in range(m_dim):
                n_i = rng.choice([2, 3, 4, 5, 7, 8, 12, 16, 32, 64])
                k_i = rng.randint(1, n_i)
                axes.append((n_i, k_i))
            compute_threshold_recurrence(axes, enforce_sorted=True)
            stress_count += 1
        # Edge cases: all d_i=1, all k_i=1, mixed d_i=1 & large d_i
        compute_threshold_recurrence([(8, 8)] * m_dim, enforce_sorted=True)
        compute_threshold_recurrence([(8, 1)] * m_dim, enforce_sorted=True)
        compute_threshold_recurrence([(8, 8)] * (m_dim - 1) + [(16, 1)], enforce_sorted=True)
        stress_count += 3
    print(
        f"Closed-form bound M_m <= m * N_m * max(1, D_m / d_max) verified on "
        f"{len(benchmark_tensors) + stress_count:,} balanced/unbalanced/edge-case tensors "
        f"(0 assertions failed)."
    )

    # =========================================================================
    # PART 3: CRYPTOGRAPHIC APPLICATION COMPARISON TABLE (1.5x RADIUS & SOUNDNESS)
    # =========================================================================
    print("\n" + "=" * 98)
    print("PART 3: CRYPTOGRAPHIC APPLICATION COMPARISON TABLE (d/3 vs FULL UNIQUE-DECODING d/2)")
    print("=" * 98)

    Q_128 = 1 << 128
    Q_BLS12_381 = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
    S_BATCH = 1 << 10  # s = 2^10 = 1024 words
    L_FOLD = 10        # ell = log2(s) = 10 field elements
    LAMBDA = 128       # target query soundness security level (bits)

    deployments = [
        ("2D PeerDAS (256^2, R=1/2, F_128)", [(256, 128)] * 2, Q_128, "2^128"),
        ("2D PeerDAS (256^2, R=1/2, BLS12)", [(256, 128)] * 2, Q_BLS12_381, "BLS12-381"),
        ("2D Ligero/Brakedown (512^2, 1/4)", [(512, 128)] * 2, Q_128, "2^128"),
        ("3D RS Tensor (64^3, R=1/2)", [(64, 32)] * 3, Q_128, "2^128"),
        ("4D Hypercube (16^4, R=1/2)", [(16, 8)] * 4, Q_128, "2^128"),
        ("10D Tensor ((4,2)^10, N=2^20)", [(4, 2)] * 10, Q_128, "2^128"),
    ]

    # Table 3A: Proximity Radius & Soundness Bits
    hdr3a = (
        f"{'Deployment':<33} {'N_m':>9} {'D_m':>8} "
        f"{'e_{d/3}':>7} {'e_{d/2}':>7} {'Gain':>6} "
        f"{'M_m':>13} {'Line/Sub':>9} {'LogBatch':>9}"
    )
    print("Table 3A: Proximity Radius (d/3 vs d/2) and Soundness Security (-log2 error, bits)")
    print(f"          (Subspace security is independent of dim s; LogBatch uses ell={L_FOLD} for s={S_BATCH} words)")
    print(hdr3a)
    print("-" * len(hdr3a))

    dep_results = []
    for label, axes, q_val, q_str in deployments:
        r = compute_threshold_recurrence(axes, enforce_sorted=True)
        N_m = int(r["N"])
        D_m = int(r["D"])
        M_m = int(r["M"])
        e3 = int(r["e_third"])
        e2 = int(r["e_half"])
        rad_gain = e2 / e3

        log2_q = math.log2(q_val)
        log2_M = math.log2(M_m)
        sec_line_sub = log2_q - log2_M                  # -log2(M_m / q), same for lines & s-subspaces
        sec_log_batch = log2_q - math.log2(L_FOLD * M_m)  # -log2(ell * M_m / q)

        delta3 = D_m / (3.0 * N_m)
        delta2 = D_m / (2.0 * N_m)
        q_cnt3 = query_complexity(LAMBDA, delta3)
        q_cnt2 = query_complexity(LAMBDA, delta2)
        q_save_pct = (1.0 - q_cnt2 / q_cnt3) * 100.0
        q_ratio = q_cnt3 / q_cnt2

        dep_results.append(
            {
                "label": label,
                "q_str": q_str,
                "N": N_m,
                "D": D_m,
                "delta3": delta3,
                "delta2": delta2,
                "q_cnt3": q_cnt3,
                "q_cnt2": q_cnt2,
                "q_saved": q_cnt3 - q_cnt2,
                "q_save_pct": q_save_pct,
                "q_ratio": q_ratio,
                "sec_line_sub": sec_line_sub,
                "sec_log_batch": sec_log_batch,
            }
        )

        print(
            f"{label:<33} {N_m:>9,} {D_m:>8,} "
            f"{e3:>7,} {e2:>7,} {rad_gain:>5.3f}x "
            f"{M_m:>13,} {sec_line_sub:>8.2f}b {sec_log_batch:>8.2f}b"
        )

    # Table 3B: Query Complexity Reduction at lambda = 128 bits
    print(f"\nTable 3B: Query Complexity Reduction at lambda = {LAMBDA} bits (delta: d/(3N) -> d/(2N))")
    hdr3b = (
        f"{'Deployment':<33} {'delta_d/3':>10} {'delta_d/2':>10} "
        f"{'Q_{d/3}':>8} {'Q_{d/2}':>8} {'Saved':>7} {'Red%':>7} {'Speedup':>8}"
    )
    print(hdr3b)
    print("-" * len(hdr3b))
    for d in dep_results:
        assert d["q_cnt2"] < d["q_cnt3"]
        print(
            f"{d['label']:<33} {d['delta3']:>10.6f} {d['delta2']:>10.6f} "
            f"{d['q_cnt3']:>8,} {d['q_cnt2']:>8,} {d['q_saved']:>7,} "
            f"{d['q_save_pct']:>6.2f}% {d['q_ratio']:>7.3f}x"
        )

    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 98)
    print(f"ALL VERIFICATIONS & BENCHMARKS PASSED CLEANLY in {elapsed:.3f} s.")
    print("=" * 98)


if __name__ == "__main__":
    main()
