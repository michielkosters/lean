#!/usr/bin/env python3
"""
Verification & Experiment Suite for:
"The Arithmetic Half-Gates Barrier: Uniqueness of F_2 in Sliced Linear Garbling
 and Unconditional Shannon Lower Bounds Over All F_q"

Pure Python 3 standard library (+ fractions.Fraction), deterministic, < 3s.

Verifies:
  Part 1: Exact F_2 vs. F_q (q >= 3) contrast (Theorem A / Arithmetic Half-Gates Barrier)
          - Rosulek-Roy Three-Halves over F_2 (r=2, K=3): dim(W)=1, dim(U_bad)=1, dim(W_clean)=0,
            explicit shifted-AND solution with zero leakage via constant shift (1,1,1,1).
          - Random configurations over F_3, F_4, F_5, F_7, F_8 (r in {2,3}, K=2r-1):
            dim(W_clean) >= 2r - K >= 1 and diffs == {0} on every w in W_clean.
          - Adversarial U_bad != {0} configurations across all 5 fields F_3, F_4, F_5, F_7, F_8
            (including F_3, r=3, K=5, dim(U_bad)=1), showing w in W \\ W_clean admits nonzero
            constant shifts while every nonzero w in W_clean forces exact constant 0.
  Part 2: Exhaustive F_2-linear (subfield-linear) slicing attack over F_4
          (r=1 F_4-label = 2 F_2-slices, K_2=3 < 4, 4.5*lambda < 6*lambda):
          330 configurations, 156 solvable, 0 private.
  Part 3: Theorem B (Unconditional (q-1)*lambda Shannon lower bound & tightness)
          - Exact rational (Fraction) RREF uniqueness of uniform independent C_0 for non-affine
            gates vs. nullity = q - 1 for affine gates.
          - Exact Shearer multiplicity bound (<= q^(n-1)) over fields vs. Z/4Z counterexample.
          - Matching (q-1)*lambda tightness constructions (BMR16 unary projection & privacy-free
            arithmetic half-gates) for all q in {2, 3, 4, 5, 7, 8}.
          - Publication-ready Boolean vs. Arithmetic garbling rate comparison table.
"""

from __future__ import annotations

import itertools
import random
import time
from collections import Counter
from fractions import Fraction
from typing import Callable, Dict, List, Optional, Sequence, Tuple


# =============================================================================
# 0. Exact Finite Field Arithmetic & Linear Algebra
# =============================================================================


class FiniteField:
    """Exact lookup-table arithmetic for prime fields F_p and binary extensions F_{2^m}."""

    def __init__(self, name: str, q: int, mod_poly: Optional[int] = None) -> None:
        self.name = name
        self.q = q
        self.mod_poly = mod_poly
        self.is_prime = mod_poly is None

        self.add: List[List[int]] = [[0] * q for _ in range(q)]
        self.sub: List[List[int]] = [[0] * q for _ in range(q)]
        self.mul: List[List[int]] = [[0] * q for _ in range(q)]
        self.neg: List[int] = [0] * q
        self.inv: List[int] = [0] * q

        if self.is_prime:
            for a in range(q):
                self.neg[a] = (-a) % q
                if a:
                    self.inv[a] = pow(a, q - 2, q)
                for b in range(q):
                    self.add[a][b] = (a + b) % q
                    self.sub[a][b] = (a - b) % q
                    self.mul[a][b] = (a * b) % q
        else:
            assert mod_poly is not None
            for a in range(q):
                self.neg[a] = a
                for b in range(q):
                    self.add[a][b] = a ^ b
                    self.sub[a][b] = a ^ b
                    res = 0
                    aa, bb = a, b
                    while bb:
                        if bb & 1:
                            res ^= aa
                        aa <<= 1
                        if aa & q:
                            aa ^= mod_poly
                        bb >>= 1
                    self.mul[a][b] = res
            for a in range(1, q):
                found = False
                for b in range(1, q):
                    if self.mul[a][b] == 1:
                        self.inv[a] = b
                        found = True
                        break
                assert found, f"No inverse for {a} in {name}"

        # Canonical projective line P^1(F_q): (1, 0), (0, 1), and (1, lam) for lam in F_q^*
        self.dirs: List[Tuple[int, int]] = [(1, 0), (0, 1)] + [(1, lam) for lam in range(1, q)]
        self._verify_axioms()

    def _verify_axioms(self) -> None:
        q = self.q
        for a in range(q):
            assert self.add[a][0] == a and self.add[0][a] == a
            assert self.add[a][self.neg[a]] == 0
            assert self.mul[a][1] == a and self.mul[1][a] == a
            if a != 0:
                assert self.mul[a][self.inv[a]] == 1
            for b in range(q):
                assert self.add[a][b] == self.add[b][a]
                assert self.mul[a][b] == self.mul[b][a]
                assert self.sub[a][b] == self.add[a][self.neg[b]]
        # Spot-check distributivity & associativity on all triples (fast: q <= 8 => <= 512)
        for a in range(q):
            for b in range(q):
                for c in range(q):
                    assert self.mul[a][self.add[b][c]] == self.add[self.mul[a][b]][self.mul[a][c]]
                    assert self.mul[self.mul[a][b]][c] == self.mul[a][self.mul[b][c]]

    def dot(self, u: Sequence[int], v: Sequence[int]) -> int:
        acc = 0
        add = self.add
        mul = self.mul
        for a, b in zip(u, v):
            if a and b:
                acc = add[acc][mul[a][b]]
        return acc


def rref_ff(
    mat: Sequence[Sequence[int]],
    F: FiniteField,
    max_pivot_col: Optional[int] = None,
    return_full: bool = False,
) -> Tuple[List[List[int]], List[int]]:
    """Reduced row echelon form over FiniteField F with sparse row elimination."""
    if not mat:
        return [], []
    M = [list(row) for row in mat]
    m = len(M)
    n = len(M[0])
    limit = n if max_pivot_col is None else min(n, max_pivot_col)
    mul = F.mul
    sub = F.sub
    inv_t = F.inv
    pivots: List[int] = []
    r = 0
    for c in range(limit):
        piv = None
        for i in range(r, m):
            if M[i][c]:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            M[r], M[piv] = M[piv], M[r]
        iv = inv_t[M[r][c]]
        row_r = M[r]
        if iv != 1:
            mul_iv = mul[iv]
            row_r = [mul_iv[v] if v else 0 for v in row_r]
            M[r] = row_r
        nz = [(j, row_r[j]) for j in range(c, n) if row_r[j]]
        for i in range(m):
            if i != r and M[i][c]:
                fac = M[i][c]
                mul_f = mul[fac]
                row_i = M[i]
                for j, val in nz:
                    row_i[j] = sub[row_i[j]][mul_f[val]]
        pivots.append(c)
        r += 1
        if r == m:
            break
    return (M if return_full else M[:r]), pivots


def nullspace_ff(mat: Sequence[Sequence[int]], n_cols: int, F: FiniteField) -> List[List[int]]:
    """Return a basis of {x in F^{n_cols} : mat * x = 0}."""
    R, pivs = rref_ff(mat, F)
    piv_set = set(pivs)
    free = [c for c in range(n_cols) if c not in piv_set]
    neg = F.neg
    basis: List[List[int]] = []
    for f in free:
        v = [0] * n_cols
        v[f] = 1
        for i, p in enumerate(pivs):
            val = R[i][f]
            if val:
                v[p] = neg[val]
        basis.append(v)
    return basis


def rref_f2_bitmask(rows: Sequence[int], n_cols: int) -> Tuple[List[int], List[int]]:
    """Exact bitmask RREF over F_2 (rows are Python ints; column c is bit c)."""
    M = list(rows)
    m = len(M)
    pivots: List[int] = []
    r = 0
    for c in range(n_cols):
        bit = 1 << c
        piv = None
        for i in range(r, m):
            if M[i] & bit:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            M[r], M[piv] = M[piv], M[r]
        pr = M[r]
        for i in range(m):
            if i != r and (M[i] & bit):
                M[i] ^= pr
        pivots.append(c)
        r += 1
        if r == m:
            break
    return M[:r], pivots


def rref_fraction(rows: Sequence[Sequence[Fraction]], n_cols: int) -> Tuple[List[List[Fraction]], List[int]]:
    """Exact rational RREF over Q using fractions.Fraction (sparse row updates)."""
    M = [list(row) for row in rows]
    m = len(M)
    pivots: List[int] = []
    r = 0
    for c in range(n_cols):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            M[r], M[piv] = M[piv], M[r]
        piv_val = M[r][c]
        if piv_val != 1:
            inv = Fraction(1, 1) / piv_val
            M[r] = [v * inv if v != 0 else Fraction(0) for v in M[r]]
        row_r = M[r]
        nz = [(j, row_r[j]) for j in range(c, n_cols) if row_r[j] != 0]
        for i in range(m):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                row_i = M[i]
                for j, val in nz:
                    row_i[j] -= fac * val
        pivots.append(c)
        r += 1
        if r == m:
            break
    return M[:r], pivots


# =============================================================================
# PART 1: Exact F_2 vs. F_q (q >= 3) Contrast (Theorem A)
# =============================================================================


def compute_barrier_subspaces(
    F: FiniteField,
    r: int,
    Vs: Dict[Tuple[int, int], List[List[int]]],
) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """
    Compute the three fundamental subspaces of Theorem A for (V_u)_{u in P^1(F_q)}:
      W       = { (w_A, w_B) in F_q^{2r} : forall u=(u_A,u_B), v in V_u, (u_A w_A + u_B w_B).v = 0 }
      U_bad   = { (z_A, z_B) in F_q^{2r} : forall u=(u_A,u_B), u_A z_A + u_B z_B in V_u }
      W_clean = { (w_A, w_B) in W        : forall (z_A, z_B) in U_bad, w_A . z_B = 0 }
    """
    mul = F.mul
    W_rows: List[List[int]] = []
    for uA, uB in F.dirs:
        for v in Vs.get((uA, uB), []):
            W_rows.append([mul[uA][vi] for vi in v] + [mul[uB][vi] for vi in v])
    W = nullspace_ff(W_rows, 2 * r, F)

    U_rows: List[List[int]] = []
    for uA, uB in F.dirs:
        basis = Vs.get((uA, uB), [])
        v_perp = nullspace_ff(basis, r, F)
        for wp in v_perp:
            U_rows.append([mul[uA][wi] for wi in wp] + [mul[uB][wi] for wi in wp])
    U_bad = nullspace_ff(U_rows, 2 * r, F)

    # Verify antisymmetric pairing identity w_A.z_B + w_B.z_A == 0 for all w in W, z in U_bad
    for w in W:
        wA, wB = w[:r], w[r:]
        for z in U_bad:
            zA, zB = z[:r], z[r:]
            assert F.dot(wA, zA) == 0
            assert F.dot(wB, zB) == 0
            assert F.add[F.dot(wA, zB)][F.dot(wB, zA)] == 0

    clean_rows = list(W_rows)
    for z in U_bad:
        clean_rows.append(z[r:] + [0] * r)
    W_clean = nullspace_ff(clean_rows, 2 * r, F)
    return W, U_bad, W_clean


def build_sliced_system(
    F: FiniteField,
    r: int,
    Vs: Dict[Tuple[int, int], List[List[int]]],
) -> Tuple[List[List[int]], List[List[int]], List[Tuple[int, int]], int]:
    """
    Build the basis of the sliced oracle space
      S = { c + sum_{u in P^1(F_q)} phi_u(u_A x + u_B y) : c in F_q^r, phi_u: F_q -> V_u }
    and the homogeneous constraint matrix M for x*a(x,y) + y*b(x,y) - gamma(x,y) = 0
    where a, b, gamma in S.
    Note: constant vectors c_A, c_B, c_Delta in F_q^r are explicitly included in S.
    """
    q = F.q
    pts = [(x, y) for x in range(q) for y in range(q)]
    n_coords = q * q * r
    add = F.add
    mul = F.mul
    neg = F.neg

    S_raw: List[List[int]] = []
    # Constant shifts e_0, ..., e_{r-1}
    for c in range(r):
        vec = [0] * n_coords
        for pi in range(q * q):
            vec[pi * r + c] = 1
        S_raw.append(vec)
    # Univariate oracle slices along every u in P^1(F_q)
    for uA, uB in F.dirs:
        for v in Vs.get((uA, uB), []):
            for t in range(1, q):
                vec = [0] * n_coords
                for pi, (x, y) in enumerate(pts):
                    if add[mul[uA][x]][mul[uB][y]] == t:
                        base = pi * r
                        for c in range(r):
                            vec[base + c] = v[c]
                S_raw.append(vec)

    S_rref, _ = rref_ff(S_raw, F)
    d = len(S_rref)

    M = [[0] * (3 * d) for _ in range(n_coords)]
    for k, s in enumerate(S_rref):
        for pi, (x, y) in enumerate(pts):
            base = pi * r
            for c in range(r):
                sv = s[base + c]
                if sv:
                    row = M[base + c]
                    row[k] = mul[x][sv]
                    row[d + k] = mul[y][sv]
                    row[2 * d + k] = neg[sv]
    return S_rref, M, pts, d


def solve_sliced_instances(
    F: FiniteField,
    r: int,
    S_rref: List[List[int]],
    M: List[List[int]],
    pts: List[Tuple[int, int]],
    d: int,
    instances: List[Tuple[int, int, int, List[int], List[int], List[int]]],
) -> Tuple[List[Tuple[List[int], List[int]]], List[Optional[Tuple[List[int], List[int]]]]]:
    """
    Solve M*z = rhs simultaneously for multiple instances (j, pA, pB, cA, cB, cDelta),
    where the garbling equation with explicit constant shifts cA, cB, cDelta in F_q^r is:
      a = cA + a_tilde,  b = cB + b_tilde,
      x*a + y*b - gamma - cDelta = (x - pA)*(y - pB)*e_j
    Equivalently:
      x*a_tilde + y*b_tilde - gamma = (x - pA)*(y - pB)*e_j + cDelta - x*cA - y*cB.
    Returns (hom_ab_basis, part_ab_list) where each entry is (a_vec, b_vec) of full
    functions (a = cA + a_tilde, b = cB + b_tilde) on F_q^2 -> F_q^r.
    """
    q = F.q
    n_coords = q * q * r
    n_vars = 3 * d
    n_inst = len(instances)
    add = F.add
    sub = F.sub
    mul = F.mul
    neg = F.neg

    aug = [row + [0] * n_inst for row in M]
    for idx_i, (j, pA, pB, cA, cB, cDelta) in enumerate(instances):
        col_idx = n_vars + idx_i
        for pi, (x, y) in enumerate(pts):
            base = pi * r
            fval = mul[sub[x][pA]][sub[y][pB]]
            for c in range(r):
                rhs_val = cDelta[c]
                if c == j:
                    rhs_val = add[rhs_val][fval]
                if cA[c]:
                    rhs_val = sub[rhs_val][mul[x][cA[c]]]
                if cB[c]:
                    rhs_val = sub[rhs_val][mul[y][cB[c]]]
                aug[base + c][col_idx] = rhs_val

    R_full, pivs = rref_ff(aug, F, max_pivot_col=n_vars, return_full=True)
    rk = len(pivs)
    piv_set = set(pivs)
    free = [c for c in range(n_vars) if c not in piv_set]

    def reconstruct_ab(z: List[int], cA: List[int], cB: List[int]) -> Tuple[List[int], List[int]]:
        a_vec = [0] * n_coords
        b_vec = [0] * n_coords
        for pi in range(q * q):
            base = pi * r
            for c in range(r):
                a_vec[base + c] = cA[c]
                b_vec[base + c] = cB[c]
        for k in range(d):
            ak = z[k]
            bk = z[d + k]
            if ak or bk:
                sk = S_rref[k]
                mul_a = mul[ak]
                mul_b = mul[bk]
                for i in range(n_coords):
                    sv = sk[i]
                    if sv:
                        if ak:
                            a_vec[i] = add[a_vec[i]][mul_a[sv]]
                        if bk:
                            b_vec[i] = add[b_vec[i]][mul_b[sv]]
        return a_vec, b_vec

    zero_c = [0] * r
    hom_ab: List[Tuple[List[int], List[int]]] = []
    for f in free:
        z = [0] * n_vars
        z[f] = 1
        for i, p in enumerate(pivs):
            val = R_full[i][f]
            if val:
                z[p] = neg[val]
        hom_ab.append(reconstruct_ab(z, zero_c, zero_c))

    part_ab: List[Optional[Tuple[List[int], List[int]]]] = []
    for idx_i, (j, pA, pB, cA, cB, cDelta) in enumerate(instances):
        col_idx = n_vars + idx_i
        inconsistent = any(R_full[i][col_idx] != 0 for i in range(rk, n_coords))
        if inconsistent:
            part_ab.append(None)
            continue
        z = [0] * n_vars
        for i, p in enumerate(pivs):
            val = R_full[i][col_idx]
            if val:
                z[p] = val
        part_ab.append(reconstruct_ab(z, cA, cB))
    return hom_ab, part_ab


def eval_functional_diffs(
    F: FiniteField,
    r: int,
    pts: List[Tuple[int, int]],
    w: List[int],
    a_vec: List[int],
    b_vec: List[int],
    j: Optional[int] = None,
    pA: int = 0,
    pB: int = 0,
) -> List[int]:
    """
    Evaluate w_A.a(x,y) + w_B.b(x,y) [minus (w_A[j]*(y-pB) + w_B[j]*(x-pA)) if j is not None]
    at all points (x, y) in pts.
    """
    wA, wB = w[:r], w[r:]
    add = F.add
    sub = F.sub
    mul = F.mul
    out: List[int] = []
    for pi, (x, y) in enumerate(pts):
        base = pi * r
        val = 0
        for c in range(r):
            if wA[c] and a_vec[base + c]:
                val = add[val][mul[wA[c]][a_vec[base + c]]]
            if wB[c] and b_vec[base + c]:
                val = add[val][mul[wB[c]][b_vec[base + c]]]
        if j is not None:
            targ = add[mul[wA[j]][sub[y][pB]]][mul[wB[j]][sub[x][pA]]]
            val = sub[val][targ]
        out.append(val)
    return out


def part1_verify_three_halves_f2(F2: FiniteField) -> None:
    print("=" * 86)
    print("PART 1A: Rosulek-Roy Three-Halves over F_2 (Why F_2 Escapes the Barrier)")
    print("=" * 86)
    r, K = 2, 3
    Vs = {
        (1, 0): [[1, 0]],
        (0, 1): [[0, 1]],
        (1, 1): [[1, 1]],
    }
    W, U_bad, W_clean = compute_barrier_subspaces(F2, r, Vs)
    assert len(W) == 1, f"Expected dim(W)=1, got {len(W)}"
    assert len(U_bad) == 1, f"Expected dim(U_bad)=1, got {len(U_bad)}"
    assert len(W_clean) == 0, f"Expected dim(W_clean)=0, got {len(W_clean)}"
    w = W[0]
    assert w == [0, 1, 1, 0]

    S_rref, M, pts, d = build_sliced_system(F2, r, Vs)
    # Check homogeneous solutions: confirm hom_nonzero = True with constant shift (1,1,1,1)
    hom_ab, _ = solve_sliced_instances(F2, r, S_rref, M, pts, d, [])
    hom_shifts = [tuple(eval_functional_diffs(F2, r, pts, w, av, bv, j=None)) for av, bv in hom_ab]
    hom_nonzero = (1, 1, 1, 1) in hom_shifts
    assert hom_nonzero, "Expected constant shift (1,1,1,1) in F_2 Three-Halves homogeneous space"

    # Explicit homogeneous shifting solution: a_hom(x,y) = (y, x+1), b_hom(x,y) = (x, 0)
    def in_S(vec: List[int]) -> bool:
        aug = [row[:] for row in S_rref] + [vec[:]]
        _, pivs = rref_ff(aug, F2)
        return len(pivs) == len(S_rref)

    a_hom_exp: List[int] = []
    b_hom_exp: List[int] = []
    xa_yb_hom: List[int] = []
    for x, y in pts:
        a0, a1 = y, x ^ 1
        b0, b1 = x, 0
        a_hom_exp.extend([a0, a1])
        b_hom_exp.extend([b0, b1])
        xa_yb_hom.extend([(x & a0) ^ (y & b0), (x & a1) ^ (y & b1)])
    assert in_S(a_hom_exp) and in_S(b_hom_exp) and in_S(xa_yb_hom)
    hom_shift_vec = tuple(eval_functional_diffs(F2, r, pts, w, a_hom_exp, b_hom_exp, j=None))
    assert hom_shift_vec == (1, 1, 1, 1)

    # Explicit shifted-AND Three-Halves solution across all 4 mask pairs (pA, pB) in F_2^2
    # for both output slices j=0 and j=1, canceling (pA, pB) identically into (x_hat, y_hat)!
    rows_display = []
    for pA in (0, 1):
        for pB in (0, 1):
            # Slice j = 0: target (x_hat + pA)(y_hat + pB) * e_0
            #   pA == 0: a_0 = (0, 0),       b_0 = (x_hat, 0)
            #   pA == 1: a_0 = (y_hat, x_hat), b_0 = (0, 0)
            a0_vec: List[int] = []
            b0_vec: List[int] = []
            res0: List[int] = []
            for x, y in pts:
                if pA == 0:
                    av, bv = (0, 0), (x, 0)
                else:
                    av, bv = (y, x), (0, 0)
                fval = (x ^ pA) & (y ^ pB)
                a0_vec.extend(av)
                b0_vec.extend(bv)
                res0.extend([((x & av[0]) ^ (y & bv[0]) ^ fval), ((x & av[1]) ^ (y & bv[1]))])
            assert in_S(a0_vec) and in_S(b0_vec) and in_S(res0)
            leak0 = eval_functional_diffs(F2, r, pts, w, a0_vec, b0_vec, j=None)
            expected_x = [x for x, _ in pts]
            assert leak0 == expected_x, f"j=0 failed zero-leakage cancellation: {leak0}"
            diff0 = set(eval_functional_diffs(F2, r, pts, w, a0_vec, b0_vec, j=0, pA=pA, pB=pB))
            assert diff0 == {pA}

            # Slice j = 1: target (x_hat + pA)(y_hat + pB) * e_1
            #   pB == 0: a_1 = (0, y_hat),   b_1 = (0, 0)
            #   pB == 1: a_1 = (0, 0),       b_1 = (y_hat, x_hat)
            a1_vec: List[int] = []
            b1_vec: List[int] = []
            res1: List[int] = []
            for x, y in pts:
                if pB == 0:
                    av, bv = (0, y), (0, 0)
                else:
                    av, bv = (0, 0), (y, x)
                fval = (x ^ pA) & (y ^ pB)
                a1_vec.extend(av)
                b1_vec.extend(bv)
                res1.extend([((x & av[0]) ^ (y & bv[0])), ((x & av[1]) ^ (y & bv[1]) ^ fval)])
            assert in_S(a1_vec) and in_S(b1_vec) and in_S(res1)
            leak1 = eval_functional_diffs(F2, r, pts, w, a1_vec, b1_vec, j=None)
            expected_y = [y for _, y in pts]
            assert leak1 == expected_y, f"j=1 failed zero-leakage cancellation: {leak1}"
            diff1 = set(eval_functional_diffs(F2, r, pts, w, a1_vec, b1_vec, j=1, pA=pA, pB=pB))
            assert diff1 == {pB}

            rows_display.append((pA, pB, pA, pB, tuple(leak0), tuple(leak1)))

    # Also confirm full pointwise privacy of the Three-Halves affine coset at every (x_hat, y_hat):
    # for both j=0 and j=1, the solution spaces across all 4 (pA, pB) coincide pointwise.
    zero_c = [0, 0]
    for j in (0, 1):
        insts = [(j, pA, pB, zero_c, zero_c, zero_c) for pA in (0, 1) for pB in (0, 1)]
        h_ab, p_ab = solve_sliced_instances(F2, r, S_rref, M, pts, d, insts)
        assert all(sol is not None for sol in p_ab)
        for pi in range(4):
            base = pi * r
            h_evals = [
                (av[base] | (av[base + 1] << 1) | (bv[base] << 2) | (bv[base + 1] << 3))
                for av, bv in h_ab
            ]
            H_rref, H_pivs = rref_f2_bitmask(h_evals, 4)
            p0 = p_ab[0]
            assert p0 is not None
            p0_val = p0[0][base] | (p0[0][base + 1] << 1) | (p0[1][base] << 2) | (p0[1][base + 1] << 3)
            for sol in p_ab[1:]:
                assert sol is not None
                pv = sol[0][base] | (sol[0][base + 1] << 1) | (sol[1][base] << 2) | (sol[1][base + 1] << 3)
                rem = pv ^ p0_val
                for i, piv in enumerate(H_pivs):
                    if (rem >> piv) & 1:
                        rem ^= H_rref[i]
                assert rem == 0, f"Three-Halves pointwise privacy failed at j={j}, pi={pi}"

    print(f"Config: F_2, r={r}, K={K}, V_(1,0)=<e_0>, V_(0,1)=<e_1>, V_(1,1)=<e_0+e_1>")
    print(f"Subspace dims: dim(W)={len(W)}, dim(U_bad)={len(U_bad)}, dim(W_clean)={len(W_clean)}  "
          f"(|F_2^*| = 1 < 2 breaks Lemma 1)")
    print(f"Basis: W = <{W[0]}>, U_bad = <{U_bad[0]}>, hom_nonzero = {hom_nonzero}, "
          f"hom shift = {hom_shift_vec}")
    print(f"Pointwise privacy across all 4 (pA,pB) & both slices j in {{0,1}}: VERIFIED (PASS)")
    print()
    print(f"{'(pA,pB)':^9} | {'Shift_0':^7} | {'Shift_1':^7} | {'w.(a0,b0) on F_2^2':^20} | "
          f"{'w.(a1,b1) on F_2^2':^20} | {'Leakage':^10}")
    print("-" * 86)
    for pA, pB, s0, s1, l0, l1 in rows_display:
        print(f"  ({pA},{pB})   |    {s0}    |    {s1}    | {str(l0):^20} | {str(l1):^20} | {'ZERO':^10}")
    print("  -> Identical output (x_hat, y_hat) across all 4 mask pairs (pA, pB): ZERO leakage!\n")


def random_subspace_config(
    F: FiniteField,
    r: int,
    K: int,
    rng: random.Random,
    guarantee_solvable: bool = False,
) -> Dict[Tuple[int, int], List[List[int]]]:
    """Generate a random configuration (V_u) with sum_u dim(V_u) == K."""
    q = F.q
    Vs: Dict[Tuple[int, int], List[List[int]]] = {u: [] for u in F.dirs}

    def add_indep_vec(u: Tuple[int, int], vec: List[int]) -> bool:
        cur = Vs[u]
        if len(cur) >= r:
            return False
        _, pivs = rref_ff(cur + [vec], F)
        if len(pivs) == len(cur) + 1:
            cur.append(vec)
            return True
        return False

    cur_K = 0
    if guarantee_solvable:
        # Pick a random invertible r x r matrix B; place B[:,0]..B[:,r-2] in V_{(0,1)} or V_{(1,0)}
        # and remaining slice combinations so all slices j can be solved (e.g. generalized Three-Halves).
        basis: List[List[int]] = []
        while len(basis) < r:
            v = [rng.randrange(q) for _ in range(r)]
            _, pivs = rref_ff(basis + [v], F)
            if len(pivs) == len(basis) + 1:
                basis.append(v)
        # Assign basis[0..r-2] to (1,0) and (0,1) alternately, and basis[r-1] to (0,1)
        # Wait: for K = 2r - 1:
        #   r = 2, K = 3: V_{(1,0)}=<b0>, V_{(0,1)}=<b1>, V_{(1,lam)}=<b0 + alpha*b1> (solvable for j=0,1!)
        #   r = 3, K = 5: V_{(1,0)}=<b0, b2>, V_{(0,1)}=<b1, b2>, V_{(1,lam)}=<b0 + alpha*b1> (solvable for all j=0,1,2!)
        add_indep_vec((1, 0), basis[0])
        add_indep_vec((0, 1), basis[1])
        lam = rng.randrange(1, q)
        alpha = rng.randrange(1, q)
        comb = [F.add[basis[0][i]][F.mul[alpha][basis[1][i]]] for i in range(r)]
        add_indep_vec((1, lam), comb)
        cur_K = 3
        for idx in range(2, r):
            add_indep_vec((1, 0), basis[idx])
            add_indep_vec((0, 1), basis[idx])
            cur_K += 2
        assert cur_K == K
        return Vs

    while cur_K < K:
        u = rng.choice(F.dirs)
        v = [rng.randrange(q) for _ in range(r)]
        if any(v) and add_indep_vec(u, v):
            cur_K += 1
    return Vs


def part1_verify_barrier_random(fields_ge3: List[FiniteField], rng: random.Random) -> None:
    print("=" * 86)
    print("PART 1B: Arithmetic Half-Gates Barrier Over F_q (q >= 3) - Random Configurations")
    print("=" * 86)
    print(f"{'Field':^6} | {'r':^3} | {'K':^3} | {'Trials':^6} | {'Solv.':^5} | "
          f"{'min dim(W_cl)':^13} | {'Hom W_cl':^8} | {'Part diffs':^10} | {'Status':^8}")
    print("-" * 86)

    for F in fields_ge3:
        q = F.q
        for r in (2, 3):
            K = 2 * r - 1
            n_trials = 10 if q <= 5 else 6  # half unconstrained random + half solvable-guaranteed
            n_solv_guar = n_trials // 2
            min_wclean = 10**9
            solvable_count = 0
            checked_part = 0

            for t in range(n_trials):
                guar = t < n_solv_guar
                Vs = random_subspace_config(F, r, K, rng, guarantee_solvable=guar)
                W, U_bad, W_clean = compute_barrier_subspaces(F, r, Vs)
                assert len(W_clean) >= 2 * r - K >= 1, (
                    f"Lemma 1 failed on {F.name}, r={r}, K={K}: dim(W_clean)={len(W_clean)}"
                )
                min_wclean = min(min_wclean, len(W_clean))

                S_rref, M, pts, d = build_sliced_system(F, r, Vs)
                # Pick a slice j where some w in W_clean has (wA[j], wB[j]) != (0, 0)
                w0 = W_clean[0]
                active_j = next(j for j in range(r) if w0[j] != 0 or w0[r + j] != 0)

                # Test multiple mask pairs (pA, pB) and arbitrary constant shifts (cA, cB, cDelta)
                mask_pairs = [(0, 0), (1, 0), (0, 1), (rng.randrange(q), rng.randrange(q))]
                instances = []
                for pA, pB in mask_pairs:
                    cA = [rng.randrange(q) for _ in range(r)]
                    cB = [rng.randrange(q) for _ in range(r)]
                    cDelta = [rng.randrange(q) for _ in range(r)]
                    instances.append((active_j, pA, pB, cA, cB, cDelta))

                hom_ab, part_ab = solve_sliced_instances(F, r, S_rref, M, pts, d, instances)

                # Assert exact zero constant on ALL homogeneous solutions for EVERY w in W_clean
                for w in W_clean:
                    for av, bv in hom_ab:
                        vals = set(eval_functional_diffs(F, r, pts, w, av, bv, j=None))
                        assert vals == {0}, f"Nonzero hom shift on W_clean in {F.name}: {vals}"

                # Assert exact zero constant diffs == {0} on EVERY solvable instance & EVERY w in W_clean
                any_solv = False
                for (j, pA, pB, cA, cB, cDelta), sol in zip(instances, part_ab):
                    if sol is not None:
                        any_solv = True
                        checked_part += 1
                        av, bv = sol
                        for w in W_clean:
                            diffs = set(eval_functional_diffs(F, r, pts, w, av, bv, j=j, pA=pA, pB=pB))
                            assert diffs == {0}, (
                                f"Barrier violated in {F.name} (pA={pA},pB={pB}): diffs={diffs}"
                            )
                if any_solv:
                    solvable_count += 1
                    # Confirm deterministic leakage depends on (pA, pB) on w0 at active_j
                    # Evaluate w0.(a, b) at (0, 0) for p=(0,0) vs p=(1,0) and p=(0,1):
                    # w0_A[j]*(0 - pB) + w0_B[j]*(0 - pA) must vary when (pA, pB) varies!
                    if part_ab[0] is not None and part_ab[1] is not None and part_ab[2] is not None:
                        v00 = eval_functional_diffs(F, r, pts, w0, part_ab[0][0], part_ab[0][1], j=None)[0]
                        v10 = eval_functional_diffs(F, r, pts, w0, part_ab[1][0], part_ab[1][1], j=None)[0]
                        v01 = eval_functional_diffs(F, r, pts, w0, part_ab[2][0], part_ab[2][1], j=None)[0]
                        assert v00 == 0
                        assert v10 == F.neg[w0[r + active_j]]
                        assert v01 == F.neg[w0[active_j]]
                        assert (v10 != v00) or (v01 != v00), "Leakage must distinguish masks!"

            assert solvable_count >= n_solv_guar and checked_part > 0
            print(f"{F.name:^6} | {r:^3} | {K:^3} | {n_trials:^6} | {solvable_count:^5} | "
                  f"{min_wclean:^13} | {'{0}':^8} | {'{0}':^10} | {'PASS':^8}")
    print()


def part1_verify_adversarial_ubad(fields_ge3: List[FiniteField]) -> None:
    print("=" * 86)
    print("PART 1C: Adversarial U_bad != {0} Configurations Across All F_q (q in {3,4,5,7,8})")
    print("=" * 86)
    print(f"{'Field':^6} | {'r':^3} | {'K':^3} | {'dim W':^5} | {'dim U_bad':^9} | "
          f"{'dim W_cl':^8} | {'W\\W_cl shifts':^22} | {'W_cl diffs':^10}")
    print("-" * 86)

    for F in fields_ge3:
        q = F.q
        # Choose r with K = 2r - 1 >= q + 2 so U_bad != {0} coexists with K < 2r AND
        # at least one extra vector e_2 in V_{(0,1)} makes a W_clean-active slice solvable!
        # Specifically: F_3 -> r=3, K=5; F_4 -> r=4, K=7; F_5 -> r=4, K=7; F_7 -> r=5, K=9; F_8 -> r=6, K=11.
        r = (q + 4) // 2
        K = 2 * r - 1
        assert K >= q + 2 and 2 * r - K == 1

        # Embed U_bad = span((e_0, e_1)): put u_A*e_0 + u_B*e_1 in V_u for all q+1 directions u.
        Vs: Dict[Tuple[int, int], List[List[int]]] = {
            u: [[u[0], u[1]] + [0] * (r - 2)] for u in F.dirs
        }
        # Place e_2 in V_{(0,1)} (guarantees slice j=2 is solvable and active on W_clean!),
        # and distribute any remaining extra dimensions on coords 2..r-1 without adding to U_bad.
        extra = K - (q + 1)
        vec_e2 = [0] * r
        vec_e2[2] = 1
        Vs[(0, 1)].append(vec_e2)
        for e in range(1, extra):
            vec = [0] * r
            vec[2 + (e % (r - 2))] = 1
            Vs[F.dirs[-(e + 1)]].append(vec)

        assert sum(len(b) for b in Vs.values()) == K
        W, U_bad, W_clean = compute_barrier_subspaces(F, r, Vs)
        assert len(U_bad) == 1, f"Expected dim(U_bad)=1 for {F.name}, got {len(U_bad)}"
        assert len(W_clean) >= 2 * r - K == 1
        assert len(W) == len(W_clean) + len(U_bad)

        S_rref, M, pts, d = build_sliced_system(F, r, Vs)

        # Solve shifted multiplication (pA=1, pB=1) on slice j=0 (active on W \ W_clean)
        # AND slice j=2 (guaranteed solvable AND active on W_clean!)
        zero_c = [0] * r
        instances = [
            (0, 1, 1, zero_c, zero_c, zero_c),
            (2, 1, 1, zero_c, zero_c, zero_c),
        ]
        hom_ab, part_ab = solve_sliced_instances(F, r, S_rref, M, pts, d, instances)
        assert part_ab[0] is not None and part_ab[1] is not None, f"Expected solvable slices on {F.name}"
        assert any(w[2] != 0 or w[r + 2] != 0 for w in W_clean), "Expected W_clean active on slice j=2"

        # 1. Verify EVERY w in W_clean forces exact constant 0 on ALL hom solutions and diffs == {0}
        for w in W_clean:
            for av, bv in hom_ab:
                assert set(eval_functional_diffs(F, r, pts, w, av, bv, j=None)) == {0}
            for (j, pA, pB, _, _, _), sol in zip(instances, part_ab):
                if sol is not None:
                    diffs = set(eval_functional_diffs(F, r, pts, w, sol[0], sol[1], j=j, pA=pA, pB=pB))
                    assert diffs == {0}

        # 2. Pick w_dirty in W \ W_clean and verify it DOES admit ALL nonzero constant shifts in F_q
        w_dirty = None
        for w in W:
            if any(F.dot(w[:r], z[r:]) != 0 for z in U_bad):
                w_dirty = w
                break
        assert w_dirty is not None

        # Find a homogeneous solution producing a nonzero constant shift on w_dirty,
        # then explicitly scale it by every alpha in F_q to witness ALL q constant shifts!
        shifting_hom = None
        base_shift = 0
        for av, bv in hom_ab:
            vals = set(eval_functional_diffs(F, r, pts, w_dirty, av, bv, j=None))
            assert len(vals) == 1, "Every w in W must evaluate to a constant on hom solutions"
            c_val = next(iter(vals))
            if c_val != 0:
                shifting_hom = (av, bv)
                base_shift = c_val
                break
        assert shifting_hom is not None, f"Expected nonzero constant shift on W \\ W_clean in {F.name}"

        achieved_shifts = set()
        for alpha in range(q):
            av_scaled = [F.mul[alpha][v] for v in shifting_hom[0]]
            bv_scaled = [F.mul[alpha][v] for v in shifting_hom[1]]
            vals = set(eval_functional_diffs(F, r, pts, w_dirty, av_scaled, bv_scaled, j=None))
            assert vals == {F.mul[alpha][base_shift]}
            achieved_shifts |= vals
        assert achieved_shifts == set(range(q)), f"Expected all of F_{q}, got {achieved_shifts}"

        if q == 3:
            assert r == 3 and K == 5 and len(W) == 2 and len(U_bad) == 1 and len(W_clean) == 1
            assert achieved_shifts == {0, 1, 2}

        shift_str = "{" + ",".join(str(x) for x in sorted(achieved_shifts)) + "}"
        print(f"{F.name:^6} | {r:^3} | {K:^3} | {len(W):^5} | {len(U_bad):^9} | "
              f"{len(W_clean):^8} | {shift_str:^22} | {'{0}':^10}")
    print("  -> Lemma 1 & W_clean are essential: W\\W_clean admits all F_q shifts, W_clean forces {0}!\n")


# =============================================================================
# PART 2: Exhaustive F_2-Linear (Subfield-Linear) Slicing Attack over F_4
# =============================================================================


def part2_exhaustive_f2_linear_over_f4(F4: FiniteField) -> None:
    print("=" * 86)
    print("PART 2: Exhaustive F_2-Linear (Subfield-Linear) Slicing Attack Over F_4")
    print("=" * 86)
    # View F_4 = F_2[t]/(t^2+t+1) as F_2^2 with basis (1, t).
    # Multiplication by s in F_4 is the 2x2 F_2-matrix M_s.
    M_F4: List[List[List[int]]] = []
    for s in range(4):
        c0 = F4.mul[s][1]  # s * 1
        c1 = F4.mul[s][2]  # s * t
        M_F4.append([[c0 & 1, c1 & 1], [(c0 >> 1) & 1, (c1 >> 1) & 1]])

    # All F_2-subspaces of F_2^2 grouped by dimension
    subs_by_dim: Dict[int, List[List[List[int]]]] = {
        0: [[]],
        1: [[[1, 0]], [[0, 1]], [[1, 1]]],
        2: [[[1, 0], [0, 1]]],
    }
    dirs = F4.dirs  # 5 projective directions in P^1(F_4)
    pts = [(x, y) for x in range(4) for y in range(4)]

    # Generate ALL configurations (V_u)_{u in P^1(F_4)} with sum_u dim_{F_2}(V_u) == K_2 = 3
    configs: List[Tuple[Tuple[int, ...], List[List[List[int]]]]] = []

    def gen(i: int, rem: int, dims: List[int], cur: List[List[List[int]]]) -> None:
        if i == 5:
            if rem == 0:
                configs.append((tuple(sorted(dims, reverse=True)), list(cur)))
            return
        for dm in (0, 1, 2):
            if dm <= rem:
                for sub in subs_by_dim[dm]:
                    gen(i + 1, rem - dm, dims + [dm], cur + [sub])

    gen(0, 3, [], [])
    assert len(configs) == 330

    # Precompute constant basis masks (32-bit masks for F_4^2 -> F_2^2)
    const_masks = [0, 0]
    for pi in range(16):
        const_masks[0] |= 1 << (2 * pi)
        const_masks[1] |= 1 << (2 * pi + 1)

    # Precompute univariate slice masks for each (dir_idx, v_tuple)
    slice_masks: Dict[Tuple[int, Tuple[int, int]], List[int]] = {}
    for ui, (uA, uB) in enumerate(dirs):
        for v in ([1, 0], [0, 1], [1, 1]):
            vt = (v[0], v[1])
            ms = []
            for t in (1, 2, 3):
                mask = 0
                for pi, (x, y) in enumerate(pts):
                    if F4.add[F4.mul[uA][x]][F4.mul[uB][y]] == t:
                        if v[0]:
                            mask |= 1 << (2 * pi)
                        if v[1]:
                            mask |= 1 << (2 * pi + 1)
                ms.append(mask)
            slice_masks[(ui, vt)] = ms

    # Precompute the 16 RHS bit-sets (pA, pB) in F_4^2 for M_{(x+pA)(y+pB)}
    rhs_bits: List[int] = [0] * 64
    for pA in range(4):
        for pB in range(4):
            k = pA * 4 + pB
            for pi, (x, y) in enumerate(pts):
                fv = F4.mul[F4.add[x][pA]][F4.add[y][pB]]
                Mf = M_F4[fv]
                for row_idx in range(2):
                    for col_idx in range(2):
                        if Mf[row_idx][col_idx]:
                            rhs_bits[pi * 4 + row_idx * 2 + col_idx] |= 1 << k

    profile_stats: Dict[Tuple[int, ...], List[int]] = {}  # [total, solvable, pt_priv, glob_priv]

    for profile, cfg in configs:
        if profile not in profile_stats:
            profile_stats[profile] = [0, 0, 0, 0]
        profile_stats[profile][0] += 1

        # Build F_2-basis of S_2
        S_raw = list(const_masks)
        for ui in range(5):
            for v in cfg[ui]:
                S_raw.extend(slice_masks[(ui, (v[0], v[1]))])
        S_basis, _ = rref_f2_bitmask(S_raw, 32)
        d = len(S_basis)
        n_vars = 6 * d

        # Precompute bitmask of basis elements active at each (pi, row_idx)
        active_at = [[0, 0] for _ in range(16)]
        for pi in range(16):
            for row_idx in range(2):
                bit_pos = 2 * pi + row_idx
                bm = 0
                for bi in range(d):
                    if (S_basis[bi] >> bit_pos) & 1:
                        bm |= 1 << bi
                active_at[pi][row_idx] = bm

        # Assemble 64 equations augmented with all 16 (pA, pB) RHS columns
        aug = [0] * 64
        for pi, (x, y) in enumerate(pts):
            Mx = M_F4[x]
            My = M_F4[y]
            for row_idx in range(2):
                act = active_at[pi][row_idx]
                for col_idx in range(2):
                    eq_idx = pi * 4 + row_idx * 2 + col_idx
                    row_mask = act << ((4 + col_idx) * d)
                    if Mx[0][col_idx]:
                        row_mask |= act
                    if Mx[1][col_idx]:
                        row_mask |= act << d
                    if My[0][col_idx]:
                        row_mask |= act << (2 * d)
                    if My[1][col_idx]:
                        row_mask |= act << (3 * d)
                    row_mask |= rhs_bits[eq_idx] << n_vars
                    aug[eq_idx] = row_mask

        R, pivs = rref_f2_bitmask(aug, n_vars + 16)
        piv_rhs = {p for p in pivs if p >= n_vars}
        solvable_all = len(piv_rhs) == 0
        solvable_00 = n_vars not in piv_rhs
        assert solvable_all == solvable_00  # Solvability is shift-invariant

        if not solvable_all:
            continue
        profile_stats[profile][1] += 1

        piv_set = set(pivs)
        free = [c for c in range(n_vars) if c not in piv_set]
        hom_vecs: List[int] = []
        for f in free:
            v = 1 << f
            for i, p in enumerate(pivs):
                if (R[i] >> f) & 1:
                    v |= 1 << p
            hom_vecs.append(v)

        part_vecs: List[int] = []
        for k in range(16):
            v = 0
            shift_k = n_vars + k
            for i, p in enumerate(pivs):
                if (R[i] >> shift_k) & 1:
                    v |= 1 << p
            part_vecs.append(v)

        # Check 1: Pointwise privacy at every evaluation point (x_hat, y_hat) in F_4^2
        # Does the affine coset of (L_A(x_hat, y_hat), L_B(x_hat, y_hat)) in F_2^{2x2} x F_2^{2x2}
        # coincide across all 16 mask pairs (pA, pB)?
        def eval_pt(z_mask: int, pi: int) -> int:
            val = 0
            a0, a1 = active_at[pi][0], active_at[pi][1]
            for which in range(4):
                chunk = (z_mask >> (which * d)) & ((1 << d) - 1)
                if (chunk & a0).bit_count() & 1:
                    val |= 1 << (which * 2)
                if (chunk & a1).bit_count() & 1:
                    val |= 1 << (which * 2 + 1)
            return val

        pt_priv = True
        for pi in range(16):
            H_rref, H_pivs = rref_f2_bitmask([eval_pt(h, pi) for h in hom_vecs], 8)
            p0_val = eval_pt(part_vecs[0], pi)
            for k in range(1, 16):
                rem = eval_pt(part_vecs[k], pi) ^ p0_val
                for i, p in enumerate(H_pivs):
                    if (rem >> p) & 1:
                        rem ^= H_rref[i]
                if rem != 0:
                    pt_priv = False
                    break
            if not pt_priv:
                break

        # Check 2: Global privacy (entire function (L_A, L_B) independent of (pA, pB))
        mask4d = (1 << (4 * d)) - 1
        H_glob, H_gpivs = rref_f2_bitmask([h & mask4d for h in hom_vecs], 4 * d)
        glob_priv = True
        p0_4d = part_vecs[0] & mask4d
        for k in range(1, 16):
            rem = (part_vecs[k] & mask4d) ^ p0_4d
            for i, p in enumerate(H_gpivs):
                if (rem >> p) & 1:
                    rem ^= H_glob[i]
            if rem != 0:
                glob_priv = False
                break

        if pt_priv:
            profile_stats[profile][2] += 1
        if glob_priv:
            profile_stats[profile][3] += 1

    tot_cfg = sum(v[0] for v in profile_stats.values())
    tot_solv = sum(v[1] for v in profile_stats.values())
    tot_pt = sum(v[2] for v in profile_stats.values())
    tot_glob = sum(v[3] for v in profile_stats.values())

    assert tot_cfg == 330, f"Expected 330 configs, got {tot_cfg}"
    assert tot_solv == 156, f"Expected 156 solvable configs, got {tot_solv}"
    assert tot_pt == 0, f"Expected 0 pointwise-private configs, got {tot_pt}"
    assert tot_glob == 0, f"Expected 0 globally-private configs, got {tot_glob}"

    print("Model: r=1 F_4-label = 2 F_2-slices, K_2=3 < 4 (rate 4.5*lambda < 6*lambda),")
    print("       arbitrary control matrices L_A(x,y), L_B(x,y) in F_2^{2x2}.")
    print()
    print(f"{'Dim Profile (5 dirs)':^22} | {'Tested':^8} | {'Solvable':^10} | "
          f"{'Pointwise Priv':^15} | {'Global Priv':^12}")
    print("-" * 86)
    for prof in sorted(profile_stats.keys()):
        t, s, pp, gp = profile_stats[prof]
        print(f"{str(prof):^22} | {t:^8} | {s:^10} | {pp:^15} | {gp:^12}")
    print("-" * 86)
    print(f"{'TOTAL':^22} | {tot_cfg:^8} | {tot_solv:^10} | {tot_pt:^15} | {tot_glob:^12}")
    print("  -> Even unrestricted F_2-linear (subfield) slicing fails over F_4: 0 private schemes!\n")


# =============================================================================
# PART 3: Theorem B (Unconditional (q-1)*lambda Shannon Lower Bound & Tightness)
# =============================================================================


def part3a_verify_c0_uniqueness(fields: Dict[str, FiniteField]) -> None:
    print("=" * 86)
    print("PART 3A: Exact Rational (Fraction) RREF Verification of C_0 Uniqueness (Theorem B)")
    print("=" * 86)
    print("System: Delta-independence of (W(x), C_0 + f(x)*Delta) for all x in F_q^n:")
    print("  P(c + f(x)*d | a + x*d) = P(c + f(0)*d | a)  and  sum_c P(c | a) = 1.")
    print()
    print(f"{'Gate f':<30} | {'Field':^5} | {'n':^2} | {'Type':^10} | "
          f"{'Vars':^4} | {'Rank':^4} | {'Nullity':^7} | {'Unique Unif C_0':^15}")
    print("-" * 86)

    F2, F3, F4, F5 = fields["F_2"], fields["F_3"], fields["F_4"], fields["F_5"]

    test_cases: List[Tuple[str, FiniteField, int, Callable[[Tuple[int, ...]], int], bool]] = [
        # Non-affine gates
        ("f(x) = x^2", F3, 1, lambda x: F3.mul[x[0]][x[0]], False),
        ("f(x) = x^2", F5, 1, lambda x: F5.mul[x[0]][x[0]], False),
        ("f = (0,1,2,3,0)", F5, 1, lambda x: (0, 1, 2, 3, 0)[x[0]], False),
        ("Frobenius f(x) = x^2", F4, 1, lambda x: F4.mul[x[0]][x[0]], False),
        ("f(x,y) = x*y", F2, 2, lambda x: F2.mul[x[0]][x[1]], False),
        ("f(x,y) = x*y", F3, 2, lambda x: F3.mul[x[0]][x[1]], False),
        ("f(x,y) = x*y", F4, 2, lambda x: F4.mul[x[0]][x[1]], False),
        # Affine contrast gates (must have nullity == q - 1)
        ("f(x) = 2x + 1 (affine)", F3, 1, lambda x: F3.add[F3.mul[2][x[0]]][1], True),
        ("f(x) = 3x + 2 (affine)", F5, 1, lambda x: F5.add[F5.mul[3][x[0]]][2], True),
        ("f(x) = t*x + t + 1 (affine)", F4, 1, lambda x: F4.add[F4.mul[2][x[0]]][3], True),
        ("f(x,y) = x + y (affine)", F2, 2, lambda x: F2.add[x[0]][x[1]], True),
        ("f(x,y) = x + 2y + 1 (affine)", F3, 2, lambda x: F3.add[F3.add[x[0]][F3.mul[2][x[1]]]][1], True),
        ("f(x,y) = x + t*y (affine)", F4, 2, lambda x: F4.add[x[0]][F4.mul[2][x[1]]], True),
    ]

    for label, F, n, f_fn, is_affine in test_cases:
        q = F.q
        aspace = list(itertools.product(range(q), repeat=n))
        n_vars = (q ** n) * q
        idx_map = {(a, c): i * q + c for i, a in enumerate(aspace) for c in range(q)}

        # Deduplicated invariance equations + normalization rows
        rows: List[List[Fraction]] = []
        for a in aspace:
            row = [Fraction(0)] * (n_vars + 1)
            for c in range(q):
                row[idx_map[(a, c)]] = Fraction(1)
            row[n_vars] = Fraction(1)  # sum_c P(C_0=c | A=a, Delta=0) = 1
            rows.append(row)

        seen_pairs = set()
        zero_x = (0,) * n
        f0 = f_fn(zero_x)
        # Generating shifts: for each x != 0 and d in F_q^*, shift (x*d, (f(x)-f(0))*d)
        # To keep RREF fast & exact, deduplicate shift vectors (dx, df) in F_q^{n+1}
        shifts = set()
        for x in aspace:
            if x == zero_x:
                continue
            df_base = F.sub[f_fn(x)][f0]
            for d in range(1, q):
                dx = tuple(F.mul[xi][d] for xi in x)
                df = F.mul[df_base][d]
                shifts.add((dx, df))

        for dx, df in sorted(shifts):
            for a in aspace:
                a2 = tuple(F.add[ai][dxi] for ai, dxi in zip(a, dx))
                for c in range(q):
                    i1 = idx_map[(a2, F.add[c][df])]
                    i2 = idx_map[(a, c)]
                    if i1 != i2:
                        pair = (i1, i2) if i1 < i2 else (i2, i1)
                        if pair not in seen_pairs:
                            seen_pairs.add(pair)
                            row = [Fraction(0)] * (n_vars + 1)
                            row[pair[0]] = Fraction(1)
                            row[pair[1]] = Fraction(-1)
                            rows.append(row)

        R, pivs = rref_fraction(rows, n_vars + 1)
        assert n_vars not in pivs, f"System inconsistent for {label}"
        rk = len(pivs)
        nul = n_vars - rk

        if is_affine:
            assert nul == q - 1, f"Expected nullity={q-1} for affine {label}, got {nul}"
            uniq_str = f"NO (null={nul})"
        else:
            assert nul == 0, f"Expected nullity=0 for non-affine {label}, got {nul}"
            # Verify exact unique solution is P(C_0 = c | A = a, Delta = 0) == 1/q everywhere!
            expected = Fraction(1, q)
            for i in range(n_vars):
                assert R[i][n_vars] == expected, f"Non-uniform unique solution for {label}: {R[i][n_vars]}"
            uniq_str = f"YES (exact 1/{q})"

        kind = "Affine" if is_affine else "Non-affine"
        print(f"{label:<30} | {F.name:^5} | {n:^2} | {kind:^10} | "
              f"{n_vars:^4} | {rk:^4} | {nul:^7} | {uniq_str:^15}")
    print()


def part3b_verify_shearer_multiplicity(fields: Dict[str, FiniteField]) -> None:
    print("=" * 86)
    print("PART 3B: Exact Shearer Multiplicity Bound (<= q^{n-1}) vs. Composite Ring Z/4Z")
    print("=" * 86)
    print(f"{'Ring/Field':^10} | {'q':^3} | {'n':^2} | {'q^(n-1)':^7} | {'#Proj Lin':^9} | "
          f"{'Max Lin Mult':^12} | {'#Joint S':^8} | {'Max Joint Mult':^14} | {'Bound':^6}")
    print("-" * 86)

    cases = [
        (fields["F_2"], 2),
        (fields["F_2"], 3),
        (fields["F_3"], 2),
        (fields["F_4"], 2),
        (fields["F_5"], 2),
    ]
    for F, n in cases:
        q = F.q
        bound = q ** (n - 1)
        xs = list(itertools.product(range(q), repeat=n))

        # All nonzero projective linear queries u in P^{n-1}(F_q) (first nonzero coord == 1)
        proj_u = []
        for u in itertools.product(range(q), repeat=n):
            first_nz = next((v for v in u if v != 0), None)
            if first_nz == 1:
                proj_u.append(u)
        assert len(proj_u) == (q ** n - 1) // (q - 1)

        max_lin_mult = 0
        for u in proj_u:
            counts = Counter(F.dot(u, x) for x in xs)
            m_u = max(counts.values())
            assert m_u == bound, f"Expected exact multiplicity {bound} on {F.name}^n, got {m_u}"
            max_lin_mult = max(max_lin_mult, m_u)

        # All nonempty joint queries (W_i(x_i))_{i in S} for empty != S subseteq {0..n-1}
        n_joint = (1 << n) - 1
        max_joint_mult = 0
        for mask in range(1, 1 << n):
            S = [i for i in range(n) if (mask >> i) & 1]
            counts = Counter(tuple(x[i] for i in S) for x in xs)
            m_s = max(counts.values())
            assert m_s == q ** (n - len(S)) <= bound
            max_joint_mult = max(max_joint_mult, m_s)

        assert max_lin_mult <= bound and max_joint_mult <= bound
        print(f"{F.name:^10} | {q:^3} | {n:^2} | {bound:^7} | {len(proj_u):^9} | "
              f"{max_lin_mult:^12} | {n_joint:^8} | {max_joint_mult:^14} | {'PASS':^6}")

    # Composite ring contrast: Z/4Z, n = 1, nonzero linear query u = 2 => 2*A_x = 2*A_0 + 2*x*Delta
    z4_counts = Counter((2 * x) % 4 for x in range(4))
    z4_max = max(z4_counts.values())
    assert z4_max == 2 and z4_max > 4 ** (1 - 1)  # 2 > 1 breaks the field hypothesis!
    print(f"{'Z/4Z':^10} | {4:^3} | {1:^2} | {1:^7} | {'u=2':^9} | "
          f"{z4_max:^12} | {'-':^8} | {'-':^14} | {'FAIL*':^6}")
    print("  *Z/4Z (n=1): 2*A_x takes only 2 values across x in Z/4Z -> mult = 2 > 1 = 4^0 (field needed!)\n")


def part3c_verify_tightness_constructions(all_fields: List[FiniteField], rng: random.Random) -> None:
    print("=" * 86)
    print("PART 3C: Matching (q-1)*lambda Tightness Constructions for All q in {2,3,4,5,7,8}")
    print("=" * 86)
    print(f"{'Field':^6} | {'Bound':^8} | {'BMR16 Unary (Table / Corr / Priv)':^35} | "
          f"{'Priv-Free Half-Gate (Table / Corr)':^34}")
    print("-" * 86)

    for F in all_fields:
        q = F.q
        # 1. BMR16 Unary Projection Gate (GRR1 row reduction):
        #    f(x) = x^2 for q >= 3 (non-affine), f(x) = x + 1 for q = 2.
        if q >= 3:
            f_unary = [F.mul[x][x] for x in range(q)]
        else:
            f_unary = [F.add[x][1] for x in range(q)]

        # Test across 10 random key/oracle draws and ALL (p, x_hat) in F_q^2
        # Represent wire labels as vectors in F_q^ell (ell = 4 field elements = lambda)
        ell = 4
        add, sub, mul = F.add, F.sub, F.mul

        def vadd(u: List[int], v: List[int]) -> List[int]:
            return [add[a][b] for a, b in zip(u, v)]

        def vsub(u: List[int], v: List[int]) -> List[int]:
            return [sub[a][b] for a, b in zip(u, v)]

        def vsmul(s: int, u: List[int]) -> List[int]:
            ms = mul[s]
            return [ms[a] for a in u]

        for _ in range(10):
            A0 = [rng.randrange(q) for _ in range(ell)]
            Delta = [rng.randrange(q) for _ in range(ell)]
            # Ideal random oracle H indexed by wire label tuple -> F_q^ell
            oracle_cache: Dict[Tuple[int, ...], List[int]] = {}

            def H(label: List[int]) -> List[int]:
                key = tuple(label)
                if key not in oracle_cache:
                    oracle_cache[key] = [rng.randrange(q) for _ in range(ell)]
                return oracle_cache[key]

            for p in range(q):
                # Masked base label A'_0 = A_0 - p*Delta so A(x_hat) = A'_0 + x_hat*Delta = A_0 + (x_hat - p)*Delta
                Ap0 = vsub(A0, vsmul(p, Delta))
                f_at_0 = f_unary[F.neg[p]]
                # GRR1 row reduction: C_0 = H(A'_0) - f(-p)*Delta
                C0 = vsub(H(Ap0), vsmul(f_at_0, Delta))
                # Garbled table: q - 1 entries G_{x_hat} for x_hat in F_q^*
                G_unary: Dict[int, List[int]] = {}
                for xh in range(1, q):
                    x_real = sub[xh][p]
                    target_C = vadd(C0, vsmul(f_unary[x_real], Delta))
                    G_unary[xh] = vsub(target_C, H(vadd(Ap0, vsmul(xh, Delta))))
                assert len(G_unary) == q - 1

                # Evaluator correctness on all x_hat in F_q
                for xh in range(q):
                    A_xh = vadd(Ap0, vsmul(xh, Delta))
                    C_eval = H(A_xh) if xh == 0 else vadd(H(A_xh), G_unary[xh])
                    x_real = sub[xh][p]
                    C_true = vadd(C0, vsmul(f_unary[x_real], Delta))
                    assert C_eval == C_true

        # Exact linear-algebraic full privacy check for BMR16 unary gate:
        # For every fixed x_hat in F_q, view of (C_eval, G_1, ..., G_{q-1}) as an affine map
        # of the q independent uniform oracle outputs (H_0, H_1, ..., H_{q-1}) has FULL rank q
        # (equivalently: given H_{x_hat}, the remaining q-1 values (C_eval if x_hat!=0 else ...,
        # and G_t for t != x_hat) are an invertible bijection from the q-1 unqueried H_t's,
        # so the joint view is uniformly distributed independent of the secret mask p!).
        for xh in range(q):
            # Rows: [C_eval, G_1, ..., G_{q-1}] (q outputs) expressed in basis [H_0, ..., H_{q-1}]
            # Recall:
            #   C_0 = H_0 - f(-p)*Delta
            #   G_t = H_0 - H_t + (f(t-p)-f(-p))*Delta  for t = 1..q-1
            #   C_eval = H_0 + (f(xh-p)-f(-p))*Delta
            # Notice: when xh != 0, G_{xh} = C_eval - H_{xh} (simulated directly from C_eval & H_{xh}),
            # so the independent simulator outputs are (C_eval, {G_t : t in 1..q-1, t != xh})
            # plus H_{xh} itself -> total q outputs!
            mat = []
            # Row 0: H_{xh} (known to evaluator)
            row_h = [0] * q
            row_h[xh] = 1
            mat.append(row_h)
            if xh == 0:
                # All q-1 ciphertexts G_t = H_0 - H_t (t = 1..q-1)
                for t in range(1, q):
                    row = [0] * q
                    row[0] = 1
                    row[t] = F.neg[1]
                    mat.append(row)
            else:
                # Output C_eval = H_0 (+ known Delta offset) and remaining q-2 ciphertexts G_t = H_0 - H_t
                row_c = [0] * q
                row_c[0] = 1
                mat.append(row_c)
                for t in range(1, q):
                    if t != xh:
                        row = [0] * q
                        row[0] = 1
                        row[t] = F.neg[1]
                        mat.append(row)
            _, pivs = rref_ff(mat, F)
            assert len(pivs) == q, f"Unary privacy bijection rank {len(pivs)} != {q}"

        # 2. Privacy-Free Arithmetic Half-Gates for f(x, y) = x * y:
        #    C_0 = H(A_0)
        #    G_x = H(A_x) + C_0 - x*B_0   for x in F_q^*   (exact table size = (q-1)*lambda!)
        #    Eval(x, A_x, B_y):
        #      x == 0: H(A_0)
        #      x != 0: G_x - H(A_x) + x*B_y = C_0 + x*y*Delta
        for _ in range(10):
            A0 = [rng.randrange(q) for _ in range(ell)]
            B0 = [rng.randrange(q) for _ in range(ell)]
            Delta = [rng.randrange(q) for _ in range(ell)]
            pf_oracle: Dict[Tuple[int, ...], List[int]] = {}

            def H_pf(label: List[int]) -> List[int]:
                key = tuple(label)
                if key not in pf_oracle:
                    pf_oracle[key] = [rng.randrange(q) for _ in range(ell)]
                return pf_oracle[key]

            C0 = H_pf(A0)
            G_pf: Dict[int, List[int]] = {}
            for x in range(1, q):
                Ax = vadd(A0, vsmul(x, Delta))
                # G_x = H(A_x) + C_0 - x*B_0
                G_pf[x] = vsub(vadd(H_pf(Ax), C0), vsmul(x, B0))
            assert len(G_pf) == q - 1

            # Verify exact correctness C_0 + x*y*Delta on ALL q^2 inputs (x, y) in F_q^2
            for x in range(q):
                Ax = vadd(A0, vsmul(x, Delta))
                for y in range(q):
                    By = vadd(B0, vsmul(y, Delta))
                    if x == 0:
                        C_eval = H_pf(Ax)
                    else:
                        C_eval = vadd(vsub(G_pf[x], H_pf(Ax)), vsmul(x, By))
                    C_true = vadd(C0, vsmul(mul[x][y], Delta))
                    assert C_eval == C_true, f"Privacy-free HG failed on {F.name} at ({x},{y})"

        u_str = f"{q-1}*lam / {q*q}/{q*q} / Full(rk={q})"
        pf_str = f"{q-1}*lam / {q*q}/{q*q} inputs PASS"
        print(f"{F.name:^6} | {f'{q-1}*lam':^8} | {u_str:^35} | {pf_str:^34}")
    print()


def print_rate_summary_table() -> None:
    print("=" * 90)
    print("SUMMARY: Boolean (F_2) vs. Arithmetic (F_q, q >= 3) Garbling Rates")
    print("=" * 90)
    print(f"{'Scheme / Result':<33} | {'F_2 (Boolean)':^18} | {'F_q (q >= 3)':^18} | {'Status':^13}")
    print("-" * 90)
    rows = [
        ("BMR16 Mult Gate (upper bound)", "2*lambda", "2(q-1)*lambda", "Achieved"),
        ("Privacy-Free Half-Gate (xy)", "1*lambda", "(q-1)*lambda", "TIGHT (Thm B)"),
        ("BMR16 Unary Projection Gate", "1*lambda", "(q-1)*lambda", "TIGHT (Thm B)"),
        ("Theorem B Unconditional LB", ">= 1*lambda", ">= (q-1)*lambda", "PROVED"),
        ("Rosulek-Roy Three-Halves", "1.5*lambda", "IMPOSSIBLE", "Unique to F_2"),
        ("Theorem A Sliced Linear Barrier", "Escaped (|F2*|=1)", "< 2(q-1)*lam NO", "BARRIER"),
        ("Subfield F_2-Linear over F_4", "N/A", "4.5*lam < 6*lam", "0/330 private"),
    ]
    for name, f2_col, fq_col, status in rows:
        print(f"{name:<33} | {f2_col:^18} | {fq_col:^18} | {status:^13}")
    print("=" * 90)


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(20260401)

    # Construct all 6 exact finite fields (prime fields + F_4, F_8)
    F2 = FiniteField("F_2", 2)
    F3 = FiniteField("F_3", 3)
    F4 = FiniteField("F_4", 4, mod_poly=0b111)   # F_2[t]/(t^2 + t + 1)
    F5 = FiniteField("F_5", 5)
    F7 = FiniteField("F_7", 7)
    F8 = FiniteField("F_8", 8, mod_poly=0b1011)  # F_2[t]/(t^3 + t + 1)

    all_fields = [F2, F3, F4, F5, F7, F8]
    fields_ge3 = [F3, F4, F5, F7, F8]
    field_map = {F.name: F for F in all_fields}

    # Part 1: Theorem A (Exact F_2 vs. F_q >= 3 contrast)
    part1_verify_three_halves_f2(F2)
    part1_verify_barrier_random(fields_ge3, rng)
    part1_verify_adversarial_ubad(fields_ge3)

    # Part 2: Exhaustive F_2-linear (subfield-linear) slicing attack over F_4
    part2_exhaustive_f2_linear_over_f4(F4)

    # Part 3: Theorem B (Unconditional (q-1)*lambda lower bound & tightness)
    part3a_verify_c0_uniqueness(field_map)
    part3b_verify_shearer_multiplicity(field_map)
    part3c_verify_tightness_constructions(all_fields, rng)
    print_rate_summary_table()

    elapsed = time.perf_counter() - t0
    print(f"\nALL ASSERTIONS PASSED (0 failures) in {elapsed:.3f}s.")
    assert elapsed < 3.0, f"Exceeded 3.0s runtime budget: {elapsed:.3f}s"


if __name__ == "__main__":
    main()
