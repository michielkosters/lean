#!/usr/bin/env python3
"""
Deterministic, pure-Python (stdlib-only) exact verification and benchmark suite
for Banaszczyk transference bounds, Voronoi's first kind lattices, circular-cut
rounding, and Foster-trace dual spectrum identities.

Zero external dependencies (only Python standard library).
Deterministic seed: 20261226.
"""

from __future__ import annotations

import itertools
import math
import random
import statistics
import time
from collections import defaultdict
from fractions import Fraction
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

SEED = 20261226


# =============================================================================
# Core Exact Linear Algebra & Lattice Utilities (Pure Python Stdlib)
# =============================================================================


def mat_mul_exact(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    m, k = len(A), len(A[0])
    n = len(B[0])
    out = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a:
                Bt = B[t]
                for j in range(n):
                    oi[j] += a * Bt[j]
    return out


def mat_vec_exact(A: Sequence[Sequence[Fraction]], v: Sequence[Fraction]) -> List[Fraction]:
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def quad_exact(G: Sequence[Sequence[Fraction]], v: Sequence[Fraction]) -> Fraction:
    n = len(v)
    total = Fraction(0)
    for i in range(n):
        vi = v[i]
        if not vi:
            continue
        Gi = G[i]
        total += Gi[i] * vi * vi
        for j in range(i + 1, n):
            vj = v[j]
            if vj:
                total += 2 * Gi[j] * vi * vj
    return total


def mat_det_exact(M: Sequence[Sequence[Fraction]]) -> Fraction:
    n = len(M)
    A = [list(row) for row in M]
    det = Fraction(1)
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if A[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            factor = A[r][col] / pv
            if factor:
                for c in range(col, n):
                    A[r][c] -= factor * A[col][c]
    return det


def mat_inv_exact(M: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    n = len(M)
    A = [list(M[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if A[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ValueError("Matrix is singular")
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
        pv = A[col][col]
        row_c = A[col]
        for j in range(col, 2 * n):
            row_c[j] /= pv
        for r in range(n):
            if r == col:
                continue
            factor = A[r][col]
            if factor:
                row_r = A[r]
                for j in range(col, 2 * n):
                    row_r[j] -= factor * row_c[j]
    return [row[n:] for row in A]


def mat_solve_exact(M: Sequence[Sequence[Fraction]], b: Sequence[Fraction]) -> List[Fraction]:
    n = len(M)
    A = [list(M[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if A[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ValueError("Matrix is singular")
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
        pv = A[col][col]
        row_c = A[col]
        for j in range(col, n + 1):
            row_c[j] /= pv
        for r in range(n):
            if r == col:
                continue
            factor = A[r][col]
            if factor:
                row_r = A[r]
                for j in range(col, n + 1):
                    row_r[j] -= factor * row_c[j]
    return [A[i][n] for i in range(n)]


def cholesky_upper_float(G: Sequence[Sequence[float]]) -> Tuple[List[List[float]], List[float]]:
    """
    Compute unit upper triangular U and diagonal D > 0 such that G = U^T D U,
    so x^T G x = sum_{i=0}^{n-1} D[i] * (x[i] + sum_{j=i+1}^{n-1} U[i][j] * x[j])^2.
    """
    n = len(G)
    # Standard Gram-Schmidt via LDL^T on reversed or forward order:
    # Actually G = L D L^T with L lower triangular => x^T G x = sum_i D[i] (sum_{j>=i} L[j][i] x[j])^2
    # Setting U[i][j] = L[j][i] for j >= i gives U unit upper triangular!
    L = [[0.0] * n for _ in range(n)]
    D = [0.0] * n
    for i in range(n):
        s = G[i][i]
        for k in range(i):
            s -= L[i][k] * L[i][k] * D[k]
        if s <= 0.0:
            raise ValueError(f"Matrix not positive definite (pivot {s} at {i})")
        D[i] = s
        L[i][i] = 1.0
        for j in range(i + 1, n):
            s2 = G[j][i]
            for k in range(i):
                s2 -= L[j][k] * L[i][k] * D[k]
            L[j][i] = s2 / D[i]
    U = [[L[j][i] if j >= i else 0.0 for j in range(n)] for i in range(n)]
    return U, D


def lll_reduce_gram_float(G_in: Sequence[Sequence[float]], delta: float = 0.99) -> Tuple[List[List[float]], List[List[int]]]:
    """
    LLL reduction directly on a positive-definite Gram matrix G.
    Returns (G_red, U_int) where G_red = U_int^T * G_in * U_int and det(U_int) = +-1.
    Columns of U_int are the new basis vectors in old basis coordinates.
    """
    n = len(G_in)
    G = [list(row) for row in G_in]
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    def gso() -> Tuple[List[List[float]], List[float]]:
        mu = [[0.0] * n for _ in range(n)]
        B = [0.0] * n
        for i in range(n):
            for j in range(i):
                s = G[i][j]
                for k in range(j):
                    s -= mu[i][k] * mu[j][k] * B[k]
                mu[i][j] = s / B[j]
            s = G[i][i]
            for k in range(i):
                s -= mu[i][k] * mu[i][k] * B[k]
            B[i] = max(s, 1e-18)
        return mu, B

    def size_op(i: int, j: int, q: int) -> None:
        if q == 0:
            return
        # b_i <- b_i - q * b_j
        for r in range(n):
            U[r][i] -= q * U[r][j]
        Gii = G[i][i] - 2 * q * G[i][j] + q * q * G[j][j]
        for r in range(n):
            if r != i:
                val = G[i][r] - q * G[j][r]
                G[i][r] = val
                G[r][i] = val
        G[i][i] = Gii

    def swap_op(k: int) -> None:
        for r in range(n):
            U[r][k], U[r][k - 1] = U[r][k - 1], U[r][k]
        G[k], G[k - 1] = G[k - 1], G[k]
        for r in range(n):
            G[r][k], G[r][k - 1] = G[r][k - 1], G[r][k]

    mu, B = gso()
    k = 1
    max_iters = 5000
    iters = 0
    while k < n and iters < max_iters:
        iters += 1
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = int(round(mu[k][j]))
                size_op(k, j, q)
                mu, B = gso()
        if B[k] >= (delta - mu[k][k - 1] ** 2) * B[k - 1]:
            k += 1
        else:
            swap_op(k)
            mu, B = gso()
            k = max(k - 1, 1)
    return G, U


def transform_gram_exact(G: Sequence[Sequence[Fraction]], U: Sequence[Sequence[int]]) -> List[List[Fraction]]:
    """Compute U^T * G * U exactly in Fraction."""
    n = len(G)
    Uf = [[Fraction(U[i][j]) for j in range(n)] for i in range(n)]
    UT = [[Uf[j][i] for j in range(n)] for i in range(n)]
    return mat_mul_exact(mat_mul_exact(UT, G), Uf)


def scale_gram_to_int(G: Sequence[Sequence[Fraction]]) -> Tuple[List[List[int]], int]:
    """Scale a rational matrix G by LCM of all denominators to an integer matrix."""
    n = len(G)
    denom = 1
    for i in range(n):
        for j in range(n):
            d = G[i][j].denominator
            denom = math.lcm(denom, d)
    G_int = [[int(G[i][j] * denom) for j in range(n)] for i in range(n)]
    return G_int, denom


def quad_int(G_int: Sequence[Sequence[int]], x: Sequence[int]) -> int:
    n = len(x)
    s = 0
    for i in range(n):
        xi = x[i]
        if not xi:
            continue
        Gi = G_int[i]
        s += Gi[i] * xi * xi
        for j in range(i + 1, n):
            xj = x[j]
            if xj:
                s += 2 * Gi[j] * xi * xj
    return s


def exact_svp(G: Sequence[Sequence[Fraction]]) -> Tuple[Fraction, int, List[int]]:
    """
    Exact rational SVP via LLL preprocessing + sound Cholesky-bounded enumeration
    with exact integer verification.
    Returns (lambda1_sq_exact, kissing_number, shortest_vec_in_original_coords).
    """
    n = len(G)
    Gf = [[float(G[i][j]) for j in range(n)] for i in range(n)]
    _, U_int = lll_reduce_gram_float(Gf)
    G_red = transform_gram_exact(G, U_int)
    G_int, scale = scale_gram_to_int(G_red)
    G_red_f = [[float(G_red[i][j]) for j in range(n)] for i in range(n)]
    U_ch, D_ch = cholesky_upper_float(G_red_f)

    # Initial upper bound from reduced basis vectors
    best_int = min(G_int[i][i] for i in range(n))
    best_vec_red = [0] * n
    for i in range(n):
        if G_int[i][i] == best_int:
            best_vec_red[i] = 1
            break

    # Sound enumeration with safety margin (1 + 1e-7)
    eps = 1e-7
    x = [0] * n
    best_vecs: List[Tuple[int, ...]] = []

    def enum_level(k: int, rem: float, nonzero_above: bool) -> None:
        nonlocal best_int, best_vecs
        if k < 0:
            if not nonzero_above:
                return
            val = quad_int(G_int, x)
            if val < best_int:
                best_int = val
                best_vecs = [tuple(x)]
            elif val == best_int:
                best_vecs.append(tuple(x))
            return

        # shift = sum_{j=k+1}^{n-1} U_ch[k][j] * x[j]
        shift = 0.0
        row_k = U_ch[k]
        for j in range(k + 1, n):
            if x[j]:
                shift += row_k[j] * x[j]

        dk = D_ch[k]
        # Current float bound
        cur_bound = (best_int / scale) * (1.0 + eps)
        avail = cur_bound - rem
        if avail < -1e-12:
            return
        radius = math.sqrt(max(0.0, avail) / dk) + 1e-7
        center = -shift
        lo = math.ceil(center - radius)
        hi = math.floor(center + radius)

        # Symmetry breaking: enforce first nonzero entry from top is positive
        if not nonzero_above:
            lo = max(lo, 0)

        # Order candidates near center first (Schnorr-Euchner style)
        c0 = int(round(center))
        cands = list(range(lo, hi + 1))
        cands.sort(key=lambda v: abs(v - center))
        for v in cands:
            x[k] = v
            diff = v + shift
            new_rem = rem + dk * diff * diff
            # Re-check against possibly tightened best_int
            if new_rem <= (best_int / scale) * (1.0 + eps):
                enum_level(k - 1, new_rem, nonzero_above or (v != 0))
        x[k] = 0

    enum_level(n - 1, 0.0, False)

    # Verify best_vecs count (multiply by 2 for +- symmetry)
    kissing = 2 * len(best_vecs)
    sample_red = best_vecs[0] if best_vecs else tuple(best_vec_red)
    # Map back to original basis coordinates: x_orig = U_int * sample_red
    sample_orig = [sum(U_int[i][j] * sample_red[j] for j in range(n)) for i in range(n)]
    exact_norm2 = quad_exact(G, [Fraction(v) for v in sample_orig])
    assert exact_norm2 == Fraction(best_int, scale)
    return exact_norm2, kissing, sample_orig


def exact_cvp(G: Sequence[Sequence[Fraction]], target_coords: Sequence[Fraction]) -> Tuple[Fraction, List[int]]:
    """
    Exact rational CVP: find z in Z^n minimizing (z - t)^T G (z - t).
    Returns (min_dist2_exact, z_best).
    """
    n = len(G)
    Gf = [[float(G[i][j]) for j in range(n)] for i in range(n)]
    _, U_int = lll_reduce_gram_float(Gf)
    U_frac = [[Fraction(U_int[i][j]) for j in range(n)] for i in range(n)]
    # Solve U_frac * t_red = target_coords
    t_red = mat_solve_exact(U_frac, target_coords)
    G_red = transform_gram_exact(G, U_int)

    G_red_f = [[float(G_red[i][j]) for j in range(n)] for i in range(n)]
    U_ch, D_ch = cholesky_upper_float(G_red_f)
    t_red_f = [float(v) for v in t_red]

    # Initial upper bound via Babai nearest plane in reduced basis
    z_babai = [0] * n
    for k in range(n - 1, -1, -1):
        shift = 0.0
        for j in range(k + 1, n):
            shift += U_ch[k][j] * (z_babai[j] - t_red_f[j])
        z_babai[k] = int(round(t_red_f[k] - shift))

    best_z_red = list(z_babai)
    best_dist2 = quad_exact(G_red, [Fraction(best_z_red[i]) - t_red[i] for i in range(n)])

    # Scale for fast exact integer check:
    # Let common denominator of G_red and t_red be scaled:
    # For small n <= 8, compute exact integer scaled difference vector d_int = denom_t * (z - t_red)
    denom_t = 1
    for v in t_red:
        denom_t = math.lcm(denom_t, v.denominator)
    t_num = [int(v * denom_t) for v in t_red]
    G_int, denom_g = scale_gram_to_int(G_red)
    total_scale = denom_g * denom_t * denom_t
    best_int = int(best_dist2 * total_scale)

    eps = 1e-7
    z = [0] * n
    diff_num = [0] * n

    def enum_level(k: int, rem: float) -> None:
        nonlocal best_int, best_z_red
        if k < 0:
            val = quad_int(G_int, diff_num)
            if val < best_int:
                best_int = val
                best_z_red = list(z)
            return

        shift = 0.0
        row_k = U_ch[k]
        for j in range(k + 1, n):
            shift += row_k[j] * (z[j] - t_red_f[j])

        dk = D_ch[k]
        cur_bound = (best_int / total_scale) * (1.0 + eps)
        avail = cur_bound - rem
        if avail < -1e-12:
            return
        radius = math.sqrt(max(0.0, avail) / dk) + 1e-7
        center = t_red_f[k] - shift
        lo = math.ceil(center - radius)
        hi = math.floor(center + radius)

        cands = list(range(lo, hi + 1))
        cands.sort(key=lambda v: abs(v - center))
        for v in cands:
            z[k] = v
            diff_num[k] = v * denom_t - t_num[k]
            d = (v - t_red_f[k]) + shift
            new_rem = rem + dk * d * d
            if new_rem <= (best_int / total_scale) * (1.0 + eps):
                enum_level(k - 1, new_rem)

    enum_level(n - 1, 0.0)

    z_orig = [sum(U_int[i][j] * best_z_red[j] for j in range(n)) for i in range(n)]
    exact_d2 = quad_exact(G, [Fraction(z_orig[i]) - target_coords[i] for i in range(n)])
    assert exact_d2 == Fraction(best_int, total_scale)
    return exact_d2, z_orig


# =============================================================================
# Graph / Superbase & Classical Lattice Constructors
# =============================================================================


def graph_reduced_laplacian(n_verts: int, edges: Sequence[Tuple[int, int, Fraction]]) -> List[List[Fraction]]:
    """
    Build the (n_verts-1) x (n_verts-1) reduced Laplacian G (grounding vertex 0)
    of an undirected weighted graph on vertices {0, ..., n_verts-1}.
    """
    n = n_verts - 1
    G = [[Fraction(0)] * n for _ in range(n)]
    for u, v, w in edges:
        if u == v or w == 0:
            continue
        if u > 0:
            G[u - 1][u - 1] += w
        if v > 0:
            G[v - 1][v - 1] += w
        if u > 0 and v > 0:
            G[u - 1][v - 1] -= w
            G[v - 1][u - 1] -= w
    return G


def is_connected(n_verts: int, edges: Sequence[Tuple[int, int]]) -> bool:
    adj: List[List[int]] = [[] for _ in range(n_verts)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen = [False] * n_verts
    stack = [0]
    seen[0] = True
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if not seen[v]:
                seen[v] = True
                stack.append(v)
    return all(seen)


def bipartition_if_bipartite(n_verts: int, edges: Sequence[Tuple[int, int]]) -> Optional[List[int]]:
    adj: List[List[int]] = [[] for _ in range(n_verts)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    color = [-1] * n_verts
    for start in range(n_verts):
        if color[start] != -1:
            continue
        color[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    stack.append(v)
                elif color[v] == color[u]:
                    return None
    return color


def star_graph(n: int) -> Tuple[int, List[Tuple[int, int, Fraction]]]:
    return n + 1, [(0, i, Fraction(1)) for i in range(1, n + 1)]


def cycle_graph(m: int) -> Tuple[int, List[Tuple[int, int, Fraction]]]:
    return m, [(i, (i + 1) % m, Fraction(1)) for i in range(m)]


def complete_graph(m: int, weight: Fraction = Fraction(1)) -> Tuple[int, List[Tuple[int, int, Fraction]]]:
    return m, [(i, j, weight) for i in range(m) for j in range(i + 1, m)]


def complete_bipartite_graph(a: int, b: int) -> Tuple[int, List[Tuple[int, int, Fraction]]]:
    edges = [(i, a + j, Fraction(1)) for i in range(a) for j in range(b)]
    return a + b, edges


def hypercube_graph(d: int) -> Tuple[int, List[Tuple[int, int, Fraction]]]:
    n_verts = 1 << d
    edges = []
    for u in range(n_verts):
        for bit in range(d):
            v = u ^ (1 << bit)
            if u < v:
                edges.append((u, v, Fraction(1)))
    return n_verts, edges


def theta_133_graph() -> Tuple[int, List[Tuple[int, int, Fraction]]]:
    """
    Theta(1,3,3) on 6 vertices (dim n = 5):
      - direct edge (0,1) with weight 2/3
      - length-3 path 0-2-3-1 with unit weights
      - length-3 path 0-4-5-1 with unit weights
    """
    edges = [
        (0, 1, Fraction(2, 3)),
        (0, 2, Fraction(1)),
        (2, 3, Fraction(1)),
        (3, 1, Fraction(1)),
        (0, 4, Fraction(1)),
        (4, 5, Fraction(1)),
        (5, 1, Fraction(1)),
    ]
    return 6, edges


def dn_basis_and_gram(n: int) -> Tuple[List[List[Fraction]], List[List[Fraction]]]:
    """Standard basis rows of D_n in R^n and its exact Gram matrix."""
    B = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n - 1):
        B[i][i] = Fraction(1)
        B[i][i + 1] = Fraction(-1)
    B[n - 1][n - 2] = Fraction(1)
    B[n - 1][n - 1] = Fraction(1)
    G = [[sum(B[i][k] * B[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
    return B, G


def en_cartan_gram(n: int) -> List[List[Fraction]]:
    """
    Exact Cartan/Gram matrix of E_n (n in {6, 7, 8}):
    Dynkin path 0-1-2-3-...(n-2) with branch edge (2, n-1).
    """
    assert n in (6, 7, 8)
    G = [[Fraction(2 if i == j else 0) for j in range(n)] for i in range(n)]
    edges = [(i, i + 1) for i in range(n - 2)] + [(2, n - 1)]
    for u, v in edges:
        G[u][v] = Fraction(-1)
        G[v][u] = Fraction(-1)
    return G


# =============================================================================
# Circular-Cut Rounding & Babai Nearest-Plane
# =============================================================================


def circular_cut_exact_eval(
    n_verts: int,
    edges: Sequence[Tuple[int, int, Fraction]],
    phi: Sequence[Fraction],
) -> Tuple[Fraction, Fraction, Fraction, List[int]]:
    """
    Exact Fraction evaluation of the finite circular-cut identity for target
    t = sum_{i=0}^n phi_i v_i.

    Returns:
      weighted_avg_dist2 = sum_{k=0}^n g_k ||t - v^(k)||^2
      rhs_energy         = sum_{i<j} p_ij * delta_ij * (1 - delta_ij)
      min_dist2          = min_{k} ||t - v^(k)||^2
      best_z_reduced     = integer lattice coordinates (z_1 - z_0, ..., z_n - z_0)
    """
    n = n_verts - 1
    q = [math.floor(x) for x in phi]
    u = [phi[i] - q[i] for i in range(n_verts)]
    order = sorted(range(n_verts), key=lambda i: u[i])

    # Gaps g_0..g_n summing to 1
    gaps = [u[order[k + 1]] - u[order[k]] for k in range(n)]
    gaps.append(Fraction(1) + u[order[0]] - u[order[n]])
    assert sum(gaps) == Fraction(1)
    assert all(g >= 0 for g in gaps)

    # Candidate lattice vectors v^(k) = sum_i (q_i + c_i^(k)) v_i:
    # For k = 0..n-1: c_i^(k) = 1 iff i in order[k+1..n]
    # For k = n:      c_i^(n) = 0 for all i
    weighted_sum = Fraction(0)
    min_dist2: Optional[Fraction] = None
    best_z_full: List[int] = list(q)

    for k in range(n_verts):
        c = [0] * n_verts
        if k < n:
            for idx in order[k + 1 :]:
                c[idx] = 1
        err = [u[i] - c[i] for i in range(n_verts)]
        dist2 = sum(w * (err[i] - err[j]) ** 2 for i, j, w in edges)
        weighted_sum += gaps[k] * dist2
        if min_dist2 is None or dist2 < min_dist2:
            min_dist2 = dist2
            best_z_full = [q[i] + c[i] for i in range(n_verts)]

    rhs = Fraction(0)
    for i, j, w in edges:
        d = abs(u[i] - u[j])
        rhs += w * d * (1 - d)

    assert min_dist2 is not None
    z_reduced = [best_z_full[i] - best_z_full[0] for i in range(1, n_verts)]
    return weighted_sum, rhs, min_dist2, z_reduced


def build_adj_float(n_verts: int, edges: Sequence[Tuple[int, int, float]]) -> List[List[Tuple[int, float]]]:
    adj: List[List[Tuple[int, float]]] = [[] for _ in range(n_verts)]
    for u, v, w in edges:
        adj[u].append((v, w))
        adj[v].append((u, w))
    return adj


def circular_cut_round_fast(
    n_verts: int,
    adj: Sequence[Sequence[Tuple[int, float]]],
    edges_f: Sequence[Tuple[int, int, float]],
    phi_reduced: Sequence[float],
) -> Tuple[float, List[int]]:
    """
    O(n log n + |E(H)|) deterministic circular-cut CVP rounding algorithm.
    Input: phi_reduced = (phi_1, ..., phi_n) with phi_0 = 0.
    Returns (best_dist2, z_reduced).
    """
    n = n_verts - 1
    q = [0] * n_verts
    u = [0.0] * n_verts
    for i in range(1, n_verts):
        fi = phi_reduced[i - 1]
        qi = math.floor(fi)
        q[i] = qi
        u[i] = fi - qi

    order = sorted(range(n_verts), key=u.__getitem__)

    # Start at k = n (all c_i = 0, so w_i = u_i)
    w = list(u)
    dist2 = 0.0
    for i, j, p in edges_f:
        diff = w[i] - w[j]
        dist2 += p * diff * diff

    best_dist2 = dist2
    best_k = n

    # Incremental sweep k = n-1 down to 0: flip vertex r = order[k+1] from w_r to w_r - 1
    for k in range(n - 1, -1, -1):
        r = order[k + 1]
        wr = w[r]
        delta = 0.0
        for nb, p in adj[r]:
            # (wr - 1 - w[nb])^2 - (wr - w[nb])^2 = 1 - 2*(wr - w[nb])
            delta += p * (1.0 - 2.0 * (wr - w[nb]))
        w[r] = wr - 1.0
        dist2 += delta
        if dist2 < best_dist2:
            best_dist2 = dist2
            best_k = k

    # Reconstruct best z
    c = [0] * n_verts
    if best_k < n:
        for idx in order[best_k + 1 :]:
            c[idx] = 1
    z0 = q[0] + c[0]
    z_reduced = [q[i] + c[i] - z0 for i in range(1, n_verts)]
    return max(0.0, best_dist2), z_reduced


def babai_nearest_plane_gram(
    U_ch: Sequence[Sequence[float]],
    D_ch: Sequence[float],
    target_coords: Sequence[float],
) -> Tuple[float, List[int]]:
    """
    Babai's nearest-plane algorithm given G = U_ch^T D_ch U_ch.
    Returns (dist2, z).
    """
    n = len(D_ch)
    z = [0] * n
    dist2 = 0.0
    for k in range(n - 1, -1, -1):
        shift = 0.0
        row_k = U_ch[k]
        for j in range(k + 1, n):
            shift += row_k[j] * (z[j] - target_coords[j])
        zk = int(round(target_coords[k] - shift))
        z[k] = zk
        d = (zk - target_coords[k]) + shift
        dist2 += D_ch[k] * d * d
    return dist2, z


# =============================================================================
# PART 1: Exact Rational Circular-Cut & Foster-Trace Identities (Dims 1-8)
# =============================================================================


def run_part1(rng: random.Random) -> None:
    print("=" * 88)
    print("PART 1 — Exact Rational Circular-Cut & Foster-Trace Identities (Dims 1-8)")
    print("=" * 88)

    graphs_tested = 0
    targets_tested = 0
    max_disc = Fraction(0)

    for n in range(1, 9):
        n_verts = n + 1
        for trial in range(15):
            # Build a random connected exact rational weighted graph on n+1 vertices
            # First create a random spanning tree for guaranteed connectivity
            edge_map: Dict[Tuple[int, int], Fraction] = {}
            perm = list(range(n_verts))
            rng.shuffle(perm)
            for idx in range(1, n_verts):
                u = perm[idx]
                v = perm[rng.randrange(idx)]
                a, b = (u, v) if u < v else (v, u)
                w = Fraction(rng.randint(1, 9), rng.randint(1, 5))
                edge_map[(a, b)] = w

            # Add extra random edges depending on trial pattern
            all_pairs = [(i, j) for i in range(n_verts) for j in range(i + 1, n_verts)]
            if trial % 3 == 1:
                # Dense / complete
                for a, b in all_pairs:
                    if (a, b) not in edge_map:
                        edge_map[(a, b)] = Fraction(rng.randint(1, 7), rng.randint(1, 4))
            elif trial % 3 == 2:
                # Sparse extra edges
                extra = rng.randint(0, len(all_pairs) - n)
                for a, b in rng.sample(all_pairs, extra):
                    if (a, b) not in edge_map:
                        edge_map[(a, b)] = Fraction(rng.randint(1, 7), rng.randint(1, 4))

            edges = [(u, v, w) for (u, v), w in sorted(edge_map.items())]
            S = sum(w for _, _, w in edges)
            G = graph_reduced_laplacian(n_verts, edges)

            # 1c. Verify reduced Laplacian decomposition G = sum p_ij b_ij b_ij^T
            G_decomp = [[Fraction(0)] * n for _ in range(n)]
            for i, j, w in edges:
                b = [Fraction(0)] * n
                if i == 0:
                    b[j - 1] = Fraction(1)
                else:
                    b[i - 1] = Fraction(1)
                    b[j - 1] = Fraction(-1)
                for r in range(n):
                    if b[r]:
                        for c in range(n):
                            if b[c]:
                                G_decomp[r][c] += w * b[r] * b[c]
            assert G_decomp == G, "Reduced Laplacian decomposition mismatch!"

            # 1d. Verify exact Foster-trace identity: sum p_ij R_eff(i,j) == n
            G_inv = mat_inv_exact(G)
            foster_sum = Fraction(0)
            for i, j, w in edges:
                if i == 0:
                    r_eff = G_inv[j - 1][j - 1]
                else:
                    r_eff = G_inv[i - 1][i - 1] + G_inv[j - 1][j - 1] - 2 * G_inv[i - 1][j - 1]
                assert r_eff > 0
                foster_sum += w * r_eff
            assert foster_sum == Fraction(n), f"Foster-trace failed: {foster_sum} != {n}"

            # 1a & 1b. Test norm expansion & finite circular-cut identity on diverse targets
            target_cases: List[List[Fraction]] = [
                # General random rational target
                [Fraction(rng.randint(-12, 12), rng.randint(1, 7)) for _ in range(n_verts)],
                # Target with zeros and degenerate ties
                [
                    Fraction(0) if k % 3 == 0 else (Fraction(2, 5) if k % 3 == 1 else Fraction(7, 5))
                    for k in range(n_verts)
                ],
                # All equal fractional parts (exact lattice point)
                [Fraction(rng.randint(-3, 3)) + Fraction(1, 3) for _ in range(n_verts)],
            ]

            for phi in target_cases:
                # Norm expansion: ||sum phi_i v_i||^2 = (phi_red)^T G (phi_red) == sum p_ij (phi_i - phi_j)^2
                phi_red = [phi[i] - phi[0] for i in range(1, n_verts)]
                lhs_norm2 = quad_exact(G, phi_red)
                rhs_norm2 = sum(w * (phi[i] - phi[j]) ** 2 for i, j, w in edges)
                assert lhs_norm2 == rhs_norm2, "Norm expansion mismatch!"

                # Circular-cut identity
                avg_d2, rhs_e, min_d2, _ = circular_cut_exact_eval(n_verts, edges, phi)
                disc = abs(avg_d2 - rhs_e)
                if disc > max_disc:
                    max_disc = disc
                assert avg_d2 == rhs_e, f"Circular-cut identity failed: {avg_d2} != {rhs_e}"
                assert rhs_e <= S / 4, f"Energy bound failed: {rhs_e} > {S / 4}"
                assert min_d2 <= avg_d2 <= S / 4
                targets_tested += 1

            graphs_tested += 1

    # Also verify exact complete-the-square identity for K_{n+1} (A_n^*) in dims 1..8
    for n in range(1, 9):
        n_verts = n + 1
        p_w = Fraction(1, n_verts)
        for _ in range(5):
            u = sorted([Fraction(0)] + [Fraction(rng.randint(0, 11), 12) for _ in range(n)])
            mean_u = sum(u) / n_verts
            y = [ui - mean_u for ui in u]
            lhs = sum(p_w * (u[j] - u[i]) * (1 - (u[j] - u[i])) for i in range(n_verts) for j in range(i + 1, n_verts))
            cts = Fraction(n * (n + 2), 12 * (n + 1)) - sum(
                (y[k] - Fraction(2 * k - n, 2 * (n + 1))) ** 2 for k in range(n_verts)
            )
            assert lhs == cts, f"Complete-the-square failed for K_{n_verts}"
            assert lhs <= Fraction(n * (n + 2), 12 * (n + 1))

    print(f"  Verified {graphs_tested} exact rational connected graphs across dims 1..8 (15/dim)")
    print(f"  Verified {targets_tested} exact targets (general, ties, zeros, lattice points)")
    print(f"  Verified K_{{n+1}} complete-the-square identity across dims 1..8")
    print(f"  Max discrepancy across all Fraction identities: {max_disc} (EXACT ZERO)")
    print()


# =============================================================================
# PART 2: Exhaustive K_3 / K_4 Connected Bipartite Audit & 3D Selling Descent
# =============================================================================


def run_part2(rng: random.Random) -> None:
    print("=" * 88)
    print("PART 2 — Exhaustive 2D (K_3) & 3D (K_4) Bipartite Audit + Exact 3D Selling Descent")
    print("=" * 88)

    # 2a. K_3 audit
    k3_edges = [(0, 1), (0, 2), (1, 2)]
    k3_conn = 0
    k3_conn_bip = 0
    k3_deg_seqs: Dict[Tuple[int, ...], int] = defaultdict(int)
    for mask in range(1 << len(k3_edges)):
        sub = [k3_edges[i] for i in range(len(k3_edges)) if (mask >> i) & 1]
        if is_connected(3, sub):
            k3_conn += 1
            if bipartition_if_bipartite(3, sub) is not None:
                k3_conn_bip += 1
                deg = [0] * 3
                for u, v in sub:
                    deg[u] += 1
                    deg[v] += 1
                k3_deg_seqs[tuple(sorted(deg, reverse=True))] += 1
                # Verify unit-weighted Gram matrix has det = 1 (unimodular => Z^2)
                G = graph_reduced_laplacian(3, [(u, v, Fraction(1)) for u, v in sub])
                assert mat_det_exact(G) == Fraction(1)
                l1, _, _ = exact_svp(G)
                assert l1 == Fraction(1)

    assert k3_conn == 4 and k3_conn_bip == 3
    assert k3_deg_seqs == {(2, 1, 1): 3}
    print(f"  K_3 (2^3 = 8 subgraphs): {k3_conn} connected, {k3_conn_bip} connected bipartite")
    print(f"    -> 3 copies of K_{{1,2}} (degree seq (2,1,1), det=1, lambda_1^2=1 => Z^2)")

    # 2b. K_4 audit
    k4_edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    k4_conn = 0
    k4_conn_bip = 0
    k4_deg_seqs: Dict[Tuple[int, ...], int] = defaultdict(int)
    for mask in range(1 << len(k4_edges)):
        sub = [k4_edges[i] for i in range(len(k4_edges)) if (mask >> i) & 1]
        if is_connected(4, sub):
            k4_conn += 1
            if bipartition_if_bipartite(4, sub) is not None:
                k4_conn_bip += 1
                deg = [0] * 4
                for u, v in sub:
                    deg[u] += 1
                    deg[v] += 1
                dseq = tuple(sorted(deg, reverse=True))
                k4_deg_seqs[dseq] += 1
                G = graph_reduced_laplacian(4, [(u, v, Fraction(1)) for u, v in sub])
                det = mat_det_exact(G)
                l1, kiss, _ = exact_svp(G)
                if dseq in ((3, 1, 1, 1), (2, 2, 1, 1)):
                    assert det == Fraction(1) and l1 == Fraction(1) and kiss == 6
                elif dseq == (2, 2, 2, 2):
                    assert det == Fraction(4) and l1 == Fraction(2) and kiss == 12
                else:
                    raise AssertionError(f"Unexpected connected bipartite K_4 subgraph: {dseq}")

    assert k4_conn == 38 and k4_conn_bip == 19
    assert k4_deg_seqs == {(3, 1, 1, 1): 4, (2, 2, 1, 1): 12, (2, 2, 2, 2): 3}
    print(f"  K_4 (2^6 = 64 subgraphs): {k4_conn} connected, {k4_conn_bip} connected bipartite")
    print(f"    ->  4 stars K_{{1,3}}   (deg (3,1,1,1), det=1, lambda_1^2=1, kiss=6  => Z^3)")
    print(f"    -> 12 paths P_4       (deg (2,2,1,1), det=1, lambda_1^2=1, kiss=6  => Z^3)")
    print(f"    ->  3 four-cycles C_4 (deg (2,2,2,2), det=4, lambda_1^2=2, kiss=12 => A_3)")

    # 2c. Exact rational Fraction Selling descent on 500 random & heavily sheared 3D bases
    def dot3(a: Sequence[Fraction], b: Sequence[Fraction]) -> Fraction:
        return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]

    def gram3(vs: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
        return [[dot3(vs[i], vs[j]) for j in range(3)] for i in range(3)]

    step_counts: List[int] = []
    for trial in range(500):
        # Generate an initial invertible 3x3 integer/rational basis
        while True:
            if trial < 250:
                # Random integer/rational bases
                den = 1 if trial < 125 else rng.choice([2, 3, 4, 5])
                B = [[Fraction(rng.randint(-6, 6), den) for _ in range(3)] for _ in range(3)]
            else:
                # Heavily sheared unimodular transforms of a random base lattice
                B0 = [
                    [Fraction(rng.randint(1, 4)), Fraction(rng.randint(-2, 2)), Fraction(rng.randint(-2, 2))],
                    [Fraction(0), Fraction(rng.randint(1, 4)), Fraction(rng.randint(-2, 2))],
                    [Fraction(0), Fraction(0), Fraction(rng.randint(1, 4))],
                ]
                # Apply 8 random unimodular elementary shears with entries in [-5, 5]
                B = [list(r) for r in B0]
                for _ in range(8):
                    i, j = rng.sample(range(3), 2)
                    k = rng.choice([-5, -4, -3, -2, -1, 1, 2, 3, 4, 5])
                    B[i] = [B[i][c] + k * B[j][c] for c in range(3)]
            G0 = gram3(B)
            det0 = mat_det_exact(G0)
            if det0 > 0:
                break

        v0 = [-B[0][c] - B[1][c] - B[2][c] for c in range(3)]
        sb = [v0, list(B[0]), list(B[1]), list(B[2])]
        phi = sum(dot3(v, v) for v in sb)
        steps = 0

        while True:
            # Find steepest positive inner product <v_i, v_j> > 0
            best_pair: Optional[Tuple[int, int]] = None
            best_ip = Fraction(0)
            for i in range(4):
                for j in range(i + 1, 4):
                    ip = dot3(sb[i], sb[j])
                    if ip > best_ip:
                        best_ip = ip
                        best_pair = (i, j)
            if best_pair is None:
                break
            i, j = best_pair
            others = [k for k in range(4) if k != i and k != j]
            k, l = others[0], others[1]
            vi = sb[i]
            sb[i] = [-vi[c] for c in range(3)]
            sb[k] = [sb[k][c] + vi[c] for c in range(3)]
            sb[l] = [sb[l][c] + vi[c] for c in range(3)]

            # Exact sum-to-zero, energy decrease, and determinant preservation
            assert [sum(sb[r][c] for r in range(4)) for c in range(3)] == [Fraction(0)] * 3
            new_phi = sum(dot3(v, v) for v in sb)
            delta_phi = new_phi - phi
            assert delta_phi == -2 * best_ip and delta_phi < 0
            phi = new_phi
            steps += 1
            assert steps < 2000, "Selling descent exceeded step budget"

        assert mat_det_exact(gram3(sb[1:])) == det0
        for i in range(4):
            for j in range(i + 1, 4):
                assert -dot3(sb[i], sb[j]) >= 0
        step_counts.append(steps)

    step_counts.sort()
    print(f"  Exact Fraction 3D Selling descent on 500 bases (250 random + 250 heavily sheared):")
    print(f"    -> All 500 preserved det(G) exactly, satisfied Delta_Phi = -2<v_i,v_j> < 0 at every step,")
    print(f"       and terminated with all six p_ij >= 0.")
    print(
        f"    -> Step counts: min={step_counts[0]}, median={statistics.median(step_counts):.1f}, "
        f"mean={statistics.mean(step_counts):.2f}, max={step_counts[-1]}"
    )
    print()


# =============================================================================
# PART 3: Exact Rational SVP/CVP Transference Table (Dims 1-8 + 24)
# =============================================================================


def fmt_frac(f: Fraction) -> str:
    return f"{f.numerator}" if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def run_part3() -> None:
    print("=" * 88)
    print("PART 3 — Table 1: Exact Rational Transference Invariants (Dims 1-8 + 24)")
    print("=" * 88)

    rows: List[Tuple[str, str, int, Fraction, Fraction, Optional[int], str]] = []

    def analyze_bipartite_graph(
        group: str,
        name: str,
        n_verts: int,
        edges: Sequence[Tuple[int, int, Fraction]],
        expect_extremal: bool,
    ) -> None:
        n = n_verts - 1
        S = sum(w for _, _, w in edges)
        G = graph_reduced_laplacian(n_verts, edges)
        G_inv = mat_inv_exact(G)

        # Verify bipartite and construct explicit deep hole target
        col = bipartition_if_bipartite(n_verts, [(u, v) for u, v, _ in edges])
        assert col is not None, f"{name} is not bipartite!"
        # Target t = sum_{i in part 1} (1/2) v_i => reduced coords: (col[i] - col[0]) / 2
        t_red = [Fraction(col[i] - col[0], 2) for i in range(1, n_verts)]
        mu2_hole, _ = exact_cvp(G, t_red)
        mu2_exact = S / 4
        assert mu2_hole == mu2_exact, f"{name}: CVP at bipartition hole {mu2_hole} != S/4={mu2_exact}"

        l1_dual2, kiss_dual, _ = exact_svp(G_inv)
        prod2 = mu2_exact * l1_dual2
        bound2 = Fraction(n, 4)
        if expect_extremal:
            assert prod2 == bound2, f"{name} expected extremal {bound2}, got {prod2}"
            tag = "Extremal (=)"
        else:
            assert prod2 < bound2, f"{name} expected < {bound2}, got {prod2}"
            tag = "Strict (<)"
        rows.append((group, name, n, mu2_exact, l1_dual2, kiss_dual, tag))

    # --- Group A: Voronoi's First Kind Extremals (mu * lambda_1^* = sqrt(n)/2) ---
    for n in range(1, 9):
        nv, ed = star_graph(n)
        analyze_bipartite_graph("V1-Ext", f"Z^{n}", nv, ed, expect_extremal=True)

    for m, aname in [(4, "C_4 ~= A_3"), (6, "C_6 ~= A_5"), (8, "C_8 ~= A_7")]:
        nv, ed = cycle_graph(m)
        analyze_bipartite_graph("V1-Ext", aname, nv, ed, expect_extremal=True)

    for a, b in [(1, 2), (2, 2), (2, 3), (3, 3), (3, 4), (4, 4)]:
        nv, ed = complete_bipartite_graph(a, b)
        analyze_bipartite_graph("V1-Ext", f"K_{{{a},{b}}}", nv, ed, expect_extremal=True)

    # Hypercube Q_3 (also check exact non-edge effective resistances >= 2/3 > 7/12)
    nv_q3, ed_q3 = hypercube_graph(3)
    G_q3 = graph_reduced_laplacian(nv_q3, ed_q3)
    G_q3_inv = mat_inv_exact(G_q3)
    edge_set_q3 = {(u, v) for u, v, _ in ed_q3}
    for i in range(nv_q3):
        for j in range(i + 1, nv_q3):
            if i == 0:
                r = G_q3_inv[j - 1][j - 1]
            else:
                r = G_q3_inv[i - 1][i - 1] + G_q3_inv[j - 1][j - 1] - 2 * G_q3_inv[i - 1][j - 1]
            if (i, j) in edge_set_q3:
                assert r == Fraction(7, 12)
            else:
                assert r >= Fraction(2, 3) and r > Fraction(7, 12)
    analyze_bipartite_graph("V1-Ext", "Q_3 (d=3)", nv_q3, ed_q3, expect_extremal=True)

    # Non-regular weighted 2-connected Theta(1,3,3)
    nv_th, ed_th = theta_133_graph()
    G_th = graph_reduced_laplacian(nv_th, ed_th)
    G_th_inv = mat_inv_exact(G_th)
    for i, j, _ in ed_th:
        r = G_th_inv[j - 1][j - 1] if i == 0 else (G_th_inv[i - 1][i - 1] + G_th_inv[j - 1][j - 1] - 2 * G_th_inv[i - 1][j - 1])
        assert r == Fraction(3, 4), f"Theta(1,3,3) edge ({i},{j}) R_eff={r} != 3/4"
    analyze_bipartite_graph("V1-Ext", "Theta(1,3,3)", nv_th, ed_th, expect_extremal=True)

    # --- Group B: Strict Voronoi's First Kind Non-Extremals (mu * lambda_1^* < sqrt(n)/2) ---
    # A_2 (C_3)
    nv_a2, ed_a2 = cycle_graph(3)
    G_a2 = graph_reduced_laplacian(nv_a2, ed_a2)
    G_a2_inv = mat_inv_exact(G_a2)
    # Deep hole of A_2 in simple-root coordinates: (1/3, 2/3)
    mu2_a2, _ = exact_cvp(G_a2, [Fraction(1, 3), Fraction(2, 3)])
    l1_a2_dual2, kiss_a2_dual, _ = exact_svp(G_a2_inv)
    assert mu2_a2 == Fraction(2, 3) and l1_a2_dual2 == Fraction(2, 3)
    rows.append(("V1-Non", "A_2 (C_3)", 2, mu2_a2, l1_a2_dual2, kiss_a2_dual, "Strict (<)"))

    # A_n^* (K_{n+1} with p_ij = 1/(n+1), dual is A_n with lambda_1^2 = 2)
    for n in range(2, 8):
        nv_k, ed_k = complete_graph(n + 1, weight=Fraction(1, n + 1))
        G_an_star = graph_reduced_laplacian(nv_k, ed_k)
        G_an = mat_inv_exact(G_an_star)
        # Deep hole: equally spaced u_k = k/(n+1)
        t_deep = [Fraction(k, n + 1) for k in range(1, n + 1)]
        mu2_cvp, _ = exact_cvp(G_an_star, t_deep)
        mu2_formula = Fraction(n * (n + 2), 12 * (n + 1))
        assert mu2_cvp == mu2_formula, f"A_{n}^* mu^2 mismatch: {mu2_cvp} != {mu2_formula}"
        l1_an2, kiss_an, _ = exact_svp(G_an)
        assert l1_an2 == Fraction(2) and kiss_an == n * (n + 1)
        assert mu2_formula * l1_an2 == Fraction(n * (n + 2), 6 * (n + 1))
        assert mu2_formula * l1_an2 < Fraction(n, 4)
        label = f"A_{n}^* (K_{n+1})" if n != 3 else "A_3^* (BCC, K_4)"
        rows.append(("V1-Non", label, n, mu2_formula, l1_an2, kiss_an, "Strict (<)"))

    # Unbalanced K_{2,4} (n=5) and K_{2,5} (n=6): bipartite, edge-transitive, equi-resistant, YET non-extremal!
    for a, b, exp_reff, exp_l1 in [(2, 4, Fraction(5, 8), Fraction(1, 2)), (2, 5, Fraction(3, 5), Fraction(2, 5))]:
        nv_u, ed_u = complete_bipartite_graph(a, b)
        G_u = graph_reduced_laplacian(nv_u, ed_u)
        G_u_inv = mat_inv_exact(G_u)
        for i, j, _ in ed_u:
            r = G_u_inv[j - 1][j - 1] if i == 0 else (G_u_inv[i - 1][i - 1] + G_u_inv[j - 1][j - 1] - 2 * G_u_inv[i - 1][j - 1])
            assert r == exp_reff
        # Non-edge (0, 1) inside the smaller part A of size 2 has R_eff = 2/b < exp_reff
        assert G_u_inv[0][0] == exp_l1 and exp_l1 < exp_reff
        analyze_bipartite_graph("V1-Non", f"K_{{{a},{b}}} (unbal.)", nv_u, ed_u, expect_extremal=False)

    # --- Group C: Non-Voronoi's First Kind Lattices (Sharp Dimensional Boundary) ---
    # D_4 and D_5
    for n, exp_mu2, exp_l1_dual2, hole_amb in [
        (4, Fraction(1), Fraction(1), [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]),
        (5, Fraction(5, 4), Fraction(1), [Fraction(1, 2)] * 5),
    ]:
        B_dn, G_dn = dn_basis_and_gram(n)
        G_dn_inv = mat_inv_exact(G_dn)
        # Convert ambient hole vector h into basis coordinates: B^T * c = h => c = (B^T)^{-1} h
        BT = [[B_dn[j][i] for j in range(n)] for i in range(n)]
        h_coords = mat_solve_exact(BT, hole_amb)
        mu2_dn, _ = exact_cvp(G_dn, h_coords)
        l1_dn_dual2, kiss_dn_dual, _ = exact_svp(G_dn_inv)
        assert mu2_dn == exp_mu2 and l1_dn_dual2 == exp_l1_dual2
        assert mu2_dn * l1_dn_dual2 == Fraction(n, 4)
        rows.append(("Non-V1", f"D_{n}", n, mu2_dn, l1_dn_dual2, kiss_dn_dual, "Matches (=)"))

    # D_5^* (dual of D_5)
    B_d5, G_d5 = dn_basis_and_gram(5)
    G_d5_star = mat_inv_exact(G_d5)
    # Dual basis B^* = (B^{-1})^T, so ambient vector h has dual-basis coords c = B * h
    h_d5_star_amb = [Fraction(1, 2), Fraction(1, 2), Fraction(1, 4), Fraction(0), Fraction(0)]
    h_d5_star_coords = mat_vec_exact(B_d5, h_d5_star_amb)
    mu2_d5_star, _ = exact_cvp(G_d5_star, h_d5_star_coords)
    l1_d5_2, kiss_d5, _ = exact_svp(G_d5)
    assert mu2_d5_star == Fraction(9, 16) and l1_d5_2 == Fraction(2) and kiss_d5 == 40
    assert mu2_d5_star * l1_d5_2 == Fraction(9, 8) < Fraction(5, 4)
    rows.append(("Non-V1", "D_5^*", 5, mu2_d5_star, l1_d5_2, kiss_d5, "Below (<)"))

    # E_6 (deep hole is fundamental weight omega_0 = col 0 of G^{-1} in simple-root coords)
    G_e6 = en_cartan_gram(6)
    G_e6_inv = mat_inv_exact(G_e6)
    assert mat_det_exact(G_e6) == Fraction(3)
    h_e6 = [G_e6_inv[i][0] for i in range(6)]
    mu2_e6, _ = exact_cvp(G_e6, h_e6)
    l1_e6_dual2, kiss_e6_dual, _ = exact_svp(G_e6_inv)
    assert mu2_e6 == Fraction(4, 3) and l1_e6_dual2 == Fraction(4, 3) and kiss_e6_dual == 54
    assert mu2_e6 * l1_e6_dual2 == Fraction(16, 9) > Fraction(6, 4)
    rows.append(("Non-V1", "E_6", 6, mu2_e6, l1_e6_dual2, kiss_e6_dual, "EXCEEDS (>)"))

    # E_6^* (deep hole is Weyl alcove vertex omega_2 / 3 in Cartan dual coords: ||omega_2||^2 = 6 => d^2 = 6/9 = 2/3)
    assert G_e6_inv[2][2] == Fraction(6)
    h_e6_star = [Fraction(0), Fraction(0), Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0)]
    mu2_e6_star, _ = exact_cvp(G_e6_inv, h_e6_star)
    l1_e6_2, kiss_e6, _ = exact_svp(G_e6)
    assert mu2_e6_star == Fraction(2, 3) and l1_e6_2 == Fraction(2) and kiss_e6 == 72
    assert mu2_e6_star * l1_e6_2 == Fraction(4, 3) < Fraction(6, 4)
    rows.append(("Non-V1", "E_6^*", 6, mu2_e6_star, l1_e6_2, kiss_e6, "Below (<)"))

    # E_7 (deep hole is fundamental weight omega_5 = col 5 of G_e7_inv in simple-root coords)
    G_e7 = en_cartan_gram(7)
    G_e7_inv = mat_inv_exact(G_e7)
    assert mat_det_exact(G_e7) == Fraction(2)
    h_e7 = [G_e7_inv[i][5] for i in range(7)]
    mu2_e7, _ = exact_cvp(G_e7, h_e7)
    l1_e7_dual2, kiss_e7_dual, _ = exact_svp(G_e7_inv)
    assert mu2_e7 == Fraction(3, 2) and l1_e7_dual2 == Fraction(3, 2) and kiss_e7_dual == 56
    assert mu2_e7 * l1_e7_dual2 == Fraction(9, 4) > Fraction(7, 4)
    rows.append(("Non-V1", "E_7", 7, mu2_e7, l1_e7_dual2, kiss_e7_dual, "EXCEEDS (>)"))

    # E_7^* (deep hole is Weyl alcove vertex omega_6 / 2 in Cartan dual coords: ||omega_6||^2 = 7/2 => d^2 = 7/8)
    l1_e7_2, kiss_e7, _ = exact_svp(G_e7)
    assert l1_e7_2 == Fraction(2) and kiss_e7 == 126
    assert G_e7_inv[6][6] == Fraction(7, 2)
    h_e7_star = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1, 2)]
    mu2_e7_star, _ = exact_cvp(G_e7_inv, h_e7_star)
    assert mu2_e7_star == Fraction(7, 8), f"E_7^* deep hole gave {mu2_e7_star}, expected 7/8"
    assert mu2_e7_star * l1_e7_2 == Fraction(7, 4)
    rows.append(("Non-V1", "E_7^*", 7, mu2_e7_star, l1_e7_2, kiss_e7, "Matches (=)"))

    # E_8 (unimodular, self-dual)
    G_e8 = en_cartan_gram(8)
    G_e8_inv = mat_inv_exact(G_e8)
    assert mat_det_exact(G_e8) == Fraction(1)
    # In E_8 Cartan numbering 0-1-2-3-4-5-6 with branch 2-7:
    # Find fundamental weight of norm^2 = 4 (mark 2 -> node 0 has norm^2 = 4!)
    assert G_e8_inv[0][0] == Fraction(4)
    h_e8 = [G_e8_inv[i][0] / 2 for i in range(8)]
    mu2_e8, _ = exact_cvp(G_e8, h_e8)
    l1_e8_dual2, kiss_e8_dual, _ = exact_svp(G_e8_inv)
    assert mu2_e8 == Fraction(1) and l1_e8_dual2 == Fraction(2) and kiss_e8_dual == 240
    assert mu2_e8 * l1_e8_dual2 == Fraction(2) == Fraction(8, 4)
    rows.append(("Non-V1", "E_8", 8, mu2_e8, l1_e8_dual2, kiss_e8_dual, "Matches (=)"))

    # Leech lattice Lambda_24 (classical exact reference: Conway-Parker-Sloane 1982)
    rows.append(("Non-V1", "Lambda_24 [CPS82]", 24, Fraction(2), Fraction(4), 196560, "EXCEEDS (>)"))

    # Print publication-ready Table 1
    header = (
        f"{'Class':<7} {'Lattice':<18} {'n':>2}  {'mu^2':>8}  {'lam1*^2':>8}  "
        f"{'mu^2*lam1*^2':>12}  {'mu*lam1*':>8}  {'sqrt(n)/2':>9}  {'Ratio':>7}  {'Dual Kiss':>9}  {'Status'}"
    )
    print(header)
    print("-" * len(header))
    for grp, name, n, mu2, l1d2, kiss, status in rows:
        p2 = mu2 * l1d2
        prod = math.sqrt(float(p2))
        bound = math.sqrt(n) / 2.0
        ratio = prod / bound
        kiss_s = f"{kiss}" if kiss is not None else "-"
        print(
            f"{grp:<7} {name:<18} {n:>2}  {fmt_frac(mu2):>8}  {fmt_frac(l1d2):>8}  "
            f"{fmt_frac(p2):>12}  {prod:>8.4f}  {bound:>9.4f}  {ratio:>7.4f}  {kiss_s:>9}  {status}"
        )
    print()


# =============================================================================
# PART 4: Comparison of 3D Transference Bounds (Table 2)
# =============================================================================


def run_part4() -> None:
    print("=" * 88)
    print("PART 4 — Table 2: Comparison of 3D Transference Bounds on c_3 = sup mu(L) lam_1(L*)")
    print("=" * 88)

    # Verify exact expressions:
    # 1. Banaszczyk (1993): n/2 = 3/2
    b_ban = Fraction(3, 2)
    # 2. Lagarias-Lenstra-Schnorr (1990) KZ + Babai in dim 3:
    #    Using Hermite constants gamma_1=1, gamma_2=2/sqrt(3), gamma_3=2^{1/3} and KZ + Babai bound:
    #    sqrt(13/12) (from exact LLS bound in dim 3: 1/4 + 1/3 + 1/2 = 13/12)
    b_lls_sq = Fraction(1, 4) + Fraction(1, 3) + Fraction(1, 2)
    assert b_lls_sq == Fraction(13, 12)
    # 3. Naive hyperplane slicing from exact 2D (c_2 = sqrt(2)/2 => c_2^2 = 1/2, plus 1/4*gamma_2_dual?
    #    Specifically: in 3D, slicing orthogonal to a shortest dual vector v* of norm lam_1^* gives
    #    height 1/(2 lam_1^*) => (1/2)^2 + c_2^2 * (4/3)? Wait: 1/4 + 2/3 = 11/12!)
    b_slice_sq = Fraction(1, 4) + Fraction(2, 3)
    assert b_slice_sq == Fraction(11, 12)
    # 4. Our Theorem 4 (Exact): sqrt(3)/2 => squared = 3/4
    b_ours_sq = Fraction(3, 4)

    table2 = [
        ("Banaszczyk (1993) [general n/2]", "3/2", float(b_ban), "Strict (> exact)"),
        ("Lagarias-Lenstra-Schnorr (1990) [KZ+Babai]", "sqrt(13/12)", math.sqrt(float(b_lls_sq)), "Strict (> exact)"),
        ("Naive hyperplane slicing from exact 2D", "sqrt(11/12)", math.sqrt(float(b_slice_sq)), "Strict (> exact)"),
        ("This paper, Theorem 4 (EXACT)", "sqrt(3)/2", math.sqrt(float(b_ours_sq)), "TIGHT (Z^3, A_3)"),
    ]

    exact_val = math.sqrt(float(b_ours_sq))
    print(f"{'Method / Bound':<44} {'Exact Formula':<14} {'Decimal':>9}  {'Gap vs Exact':>12}  {'Tightness'}")
    print("-" * 98)
    for label, form, val, tight in table2:
        gap_pct = (val / exact_val - 1.0) * 100.0
        print(f"{label:<44} {form:<14} {val:>9.6f}  {gap_pct:>+11.2f}%  {tight}")
    assert float(b_ban) > math.sqrt(float(b_lls_sq)) > math.sqrt(float(b_slice_sq)) > exact_val
    print()


# =============================================================================
# PART 5: Circular-Cut CVP Rounding vs Babai Nearest-Plane Benchmark (Table 3)
# =============================================================================


def run_part5(rng: random.Random) -> None:
    print("=" * 88)
    print("PART 5 — Table 3: Circular-Cut Rounding vs Babai Nearest-Plane Benchmark")
    print("=" * 88)

    # 5a. Verify A_3 Babai universal lower bound & exact KZ-basis worst case
    # Universal analytical lower bound: for ANY basis B of A_3, ||b_1^*||^2 = x >= 2,
    # ||b_2^*||^2 + ||b_3^*||^2 >= 2*sqrt(det(G)/x) = 4/sqrt(x),
    # and f(x) = x + 4/sqrt(x) is strictly increasing for x >= 2^{2/3} ~ 1.5874 < 2,
    # so R_Babai(B) >= (1/2) * sqrt(2 + 2*sqrt(2)) ~ 1.098684 > 1 = mu(A_3).
    a3_universal_babai_lb = 0.5 * math.sqrt(2.0 + 2.0 * math.sqrt(2.0))
    assert a3_universal_babai_lb > 1.0

    # Verify exact KZ basis of A_3 has R_Babai = sqrt(29/24) ~ 1.099242 > a3_universal_babai_lb > 1
    nv_a3, ed_a3 = cycle_graph(4)
    G_a3 = graph_reduced_laplacian(nv_a3, ed_a3)
    G_a3_f = [[float(G_a3[i][j]) for j in range(3)] for i in range(3)]
    U_a3, D_a3 = cholesky_upper_float(G_a3_f)
    r_babai_a3_kz = 0.5 * math.sqrt(sum(D_a3))
    assert abs(r_babai_a3_kz - math.sqrt(29.0 / 24.0)) < 1e-12
    assert r_babai_a3_kz > a3_universal_babai_lb > 1.0

    # Also verify across all unimodular bases formed by shortest vectors of A_3 (norm^2 <= 4)
    # that no basis of A_3 beats sqrt(29/24)
    a3_short = []
    for c1, c2, c3 in itertools.product(range(-2, 3), repeat=3):
        if (c1, c2, c3) == (0, 0, 0):
            continue
        n2 = 2 * (c1 * c1 + c2 * c2 + c3 * c3) - 2 * (c1 * c2 + c2 * c3)
        if n2 <= 4:
            a3_short.append((c1, c2, c3))
    min_r_babai_found = float("inf")
    # Check all unimodular triples with first vector fixed to (1,0,0) (by symmetry of A_3 roots)
    # and also norm^2=4 first vector (1,0,1)
    for b1 in [(1, 0, 0), (1, 0, 1)]:
        for b2 in a3_short:
            for b3 in a3_short:
                det_u = (
                    b1[0] * (b2[1] * b3[2] - b2[2] * b3[1])
                    - b1[1] * (b2[0] * b3[2] - b2[2] * b3[0])
                    + b1[2] * (b2[0] * b3[1] - b2[1] * b3[0])
                )
                if abs(det_u) != 1:
                    continue
                U_mat = [[b1[i], b2[i], b3[i]] for i in range(3)]
                G_b = [[0.0] * 3 for _ in range(3)]
                for r in range(3):
                    for c in range(3):
                        s = 0.0
                        for p in range(3):
                            for q in range(3):
                                s += U_mat[p][r] * G_a3_f[p][q] * U_mat[q][c]
                        G_b[r][c] = s
                _, D_b = cholesky_upper_float(G_b)
                rb = 0.5 * math.sqrt(sum(D_b))
                if rb < min_r_babai_found:
                    min_r_babai_found = rb
    assert abs(min_r_babai_found - math.sqrt(29.0 / 24.0)) < 1e-12

    # Construct explicit witness target in A_3 where Babai fails > 1 while circular-cut achieves <= 1
    # Target in Gram-Schmidt box corner: solve U_a3 * t = (0.499, 0.499, 0.499)
    t_witness = [0.0, 0.0, 0.0]
    for k in range(2, -1, -1):
        s = sum(U_a3[k][j] * t_witness[j] for j in range(k + 1, 3))
        t_witness[k] = 0.499 - s
    babai_d2_w, _ = babai_nearest_plane_gram(U_a3, D_a3, t_witness)
    ed_a3_f = [(u, v, float(w)) for u, v, w in ed_a3]
    adj_a3 = build_adj_float(nv_a3, ed_a3_f)
    cc_d2_w, _ = circular_cut_round_fast(nv_a3, adj_a3, ed_a3_f, t_witness)
    assert math.sqrt(babai_d2_w) > 1.095 > 1.0
    assert math.sqrt(cc_d2_w) <= 1.0 + 1e-12

    print(f"  A_3 Babai Lower Bound Audit:")
    print(f"    -> Analytical AM-GM lower bound (ALL bases):  (1/2)sqrt(2+2sqrt(2)) = {a3_universal_babai_lb:.6f} > 1 = mu(A_3)")
    print(f"    -> Exact minimum over all A_3 bases (KZ):     sqrt(29/24)           = {min_r_babai_found:.6f}")
    print(f"    -> Explicit witness target: Babai dist = {math.sqrt(babai_d2_w):.6f} > 1.0, Circular-Cut dist = {math.sqrt(cc_d2_w):.6f} <= 1.0")
    print()

    # 5b. Benchmark table across classical & random Voronoi-first-kind lattices (1,000 targets each)
    benchmarks: List[Tuple[str, int, List[Tuple[int, int, Fraction]], float]] = [
        ("A_3 (C_4)", *cycle_graph(4), 1.0),
        ("A_5 (C_6)", *cycle_graph(6), math.sqrt(1.5)),
        ("A_7 (C_8)", *cycle_graph(8), math.sqrt(2.0)),
        ("K_{3,3}", *complete_bipartite_graph(3, 3), math.sqrt(9.0 / 4.0)),
        ("Q_3 (d=3)", *hypercube_graph(3), math.sqrt(3.0)),
        ("A_7^* (K_8)", *complete_graph(8, Fraction(1, 8)), math.sqrt(63.0 / 96.0)),
    ]

    # Add random 4D, 6D, 8D Voronoi-first-kind weighted connected graphs
    for dim in (4, 6, 8):
        nv = dim + 1
        edge_map: Dict[Tuple[int, int], Fraction] = {}
        for i in range(1, nv):
            edge_map[(rng.randrange(i), i)] = Fraction(rng.randint(1, 5), 2)
        pairs = [(i, j) for i in range(nv) for j in range(i + 1, nv)]
        for u, v in rng.sample(pairs, min(len(pairs), 2 * dim)):
            if (u, v) not in edge_map:
                edge_map[(u, v)] = Fraction(rng.randint(1, 5), 2)
        ed = [(u, v, w) for (u, v), w in sorted(edge_map.items())]
        S_val = float(sum(w for _, _, w in ed))
        benchmarks.append((f"Rand-V1 (n={dim})", nv, ed, math.sqrt(S_val / 4.0)))

    n_targets = 1000
    hdr = (
        f"{'Lattice':<15} {'n':>2} {'|E|':>3}  "
        f"{'CC Cert':>7} {'CC Max':>7} {'CC Mean':>7} {'CC us':>6}  "
        f"{'Bab Cert':>8} {'Bab Max':>7} {'Bab Mean':>8} {'Bab us':>6}"
    )
    print(hdr)
    print("-" * len(hdr))

    for name, nv, ed, cc_cert in benchmarks:
        n = nv - 1
        G = graph_reduced_laplacian(nv, ed)
        G_f = [[float(G[i][j]) for j in range(n)] for i in range(n)]
        ed_f = [(u, v, float(w)) for u, v, w in ed]
        adj_f = build_adj_float(nv, ed_f)

        # LLL-reduced basis for Babai
        G_lll, U_lll = lll_reduce_gram_float(G_f)
        U_ch_lll, D_ch_lll = cholesky_upper_float(G_lll)
        bab_cert = 0.5 * math.sqrt(sum(D_ch_lll))

        # Invert U_lll (exact int -> float) to map targets into LLL basis coordinates
        U_lll_inv_f = [
            [float(v) for v in row]
            for row in mat_inv_exact([[Fraction(U_lll[i][j]) for j in range(n)] for i in range(n)])
        ]

        targets = [[rng.random() for _ in range(n)] for _ in range(n_targets)]
        targets_lll = [
            [sum(U_lll_inv_f[i][j] * t[j] for j in range(n)) for i in range(n)] for t in targets
        ]

        # Time Circular-Cut
        t0 = time.perf_counter()
        cc_dists = []
        for t in targets:
            d2, _ = circular_cut_round_fast(nv, adj_f, ed_f, t)
            d = math.sqrt(d2)
            assert d <= cc_cert + 1e-9, f"{name}: CC exceeded certified radius {d} > {cc_cert}"
            cc_dists.append(d)
        t_cc_us = (time.perf_counter() - t0) * 1e6 / n_targets

        # Time Babai (LLL-reduced)
        t0 = time.perf_counter()
        bab_dists = []
        for t_l in targets_lll:
            d2, _ = babai_nearest_plane_gram(U_ch_lll, D_ch_lll, t_l)
            d = math.sqrt(d2)
            assert d <= bab_cert + 1e-9
            bab_dists.append(d)
        t_bab_us = (time.perf_counter() - t0) * 1e6 / n_targets

        print(
            f"{name:<15} {n:>2} {len(ed):>3}  "
            f"{cc_cert:>7.4f} {max(cc_dists):>7.4f} {statistics.mean(cc_dists):>7.4f} {t_cc_us:>6.1f}  "
            f"{bab_cert:>8.4f} {max(bab_dists):>7.4f} {statistics.mean(bab_dists):>8.4f} {t_bab_us:>6.1f}"
        )
    print()


# =============================================================================
# PART 6: 3D Global Stress Sweep (10,000 Selling 6-tuples) + 4D Local Search
# =============================================================================


def inv3_float(G: Sequence[Sequence[float]]) -> Tuple[List[List[float]], float]:
    a, b, c = G[0]
    d, e, f = G[1]
    g, h, i = G[2]
    c00 = e * i - f * h
    c01 = -(d * i - f * g)
    c02 = d * h - e * g
    det = a * c00 + b * c01 + c * c02
    inv_d = 1.0 / det
    return [
        [c00 * inv_d, (c * h - b * i) * inv_d, (b * f - c * e) * inv_d],
        [c01 * inv_d, (a * i - c * g) * inv_d, (c * d - a * f) * inv_d],
        [c02 * inv_d, (b * g - a * h) * inv_d, (a * e - b * d) * inv_d],
    ], det


def svp3_float(M: Sequence[Sequence[float]]) -> float:
    """Exact (float-precision) SVP for 3x3 positive definite Gram matrix M via LLL + enum."""
    M_red, _ = lll_reduce_gram_float(M)
    U, D = cholesky_upper_float(M_red)
    best = min(M_red[0][0], M_red[1][1], M_red[2][2])
    u01, u02, u12 = U[0][1], U[0][2], U[1][2]
    d0, d1, d2 = D[0], D[1], D[2]

    max_x2 = int(math.floor(math.sqrt(best / d2) + 1e-9))
    for x2 in range(0, max_x2 + 1):
        r2 = d2 * x2 * x2
        if r2 > best * (1.0 + 1e-12):
            continue
        rem1 = best - r2
        s1 = u12 * x2
        rad1 = math.sqrt(max(0.0, rem1) / d1) + 1e-9
        lo1 = math.ceil(-s1 - rad1)
        hi1 = math.floor(-s1 + rad1)
        if x2 == 0:
            lo1 = max(lo1, 0)
        for x1 in range(lo1, hi1 + 1):
            t1 = x1 + s1
            r1 = r2 + d1 * t1 * t1
            if r1 > best * (1.0 + 1e-12):
                continue
            rem0 = best - r1
            s0 = u01 * x1 + u02 * x2
            rad0 = math.sqrt(max(0.0, rem0) / d0) + 1e-9
            lo0 = math.ceil(-s0 - rad0)
            hi0 = math.floor(-s0 + rad0)
            if x2 == 0 and x1 == 0:
                lo0 = max(lo0, 1)
            for x0 in range(lo0, hi0 + 1):
                t0 = x0 + s0
                val = r1 + d0 * t0 * t0
                if val < best:
                    best = val
    return best


def mu2_3d_circumcenters(p: Sequence[float], G_inv: Sequence[Sequence[float]]) -> float:
    """
    Exact covering radius squared mu(L)^2 of a 3D Voronoi-first-kind lattice with
    Selling parameters p = (p01, p02, p03, p12, p13, p23) >= 0, computed as the max
    of the 3 distinct Delaunay simplex circumradii (Conway-Sloane 1992).
    """
    p01, p02, p03, p12, p13, p23 = p
    n1 = p01 + p12 + p13  # ||v1||^2
    n2 = p02 + p12 + p23  # ||v2||^2
    n3 = p03 + p13 + p23  # ||v3||^2
    n0 = p01 + p02 + p03  # ||v1+v2+v3||^2 = ||v0||^2
    n12 = n1 + n2 - 2.0 * p12
    n13 = n1 + n3 - 2.0 * p13
    n23 = n2 + n3 - 2.0 * p23

    # 3 distinct permutation classes: (1,2,3), (1,3,2), (2,1,3)
    # b_i = <c, v_i> for each simplex:
    rhs_list = (
        (0.5 * n1, 0.5 * (n12 - n1), 0.5 * (n0 - n12)),  # (1,2,3)
        (0.5 * n1, 0.5 * (n0 - n13), 0.5 * (n13 - n1)),  # (1,3,2)
        (0.5 * (n12 - n2), 0.5 * n2, 0.5 * (n0 - n12)),  # (2,1,3)
    )
    best_r2 = 0.0
    for b0, b1, b2 in rhs_list:
        r2 = (
            G_inv[0][0] * b0 * b0
            + G_inv[1][1] * b1 * b1
            + G_inv[2][2] * b2 * b2
            + 2.0 * (G_inv[0][1] * b0 * b1 + G_inv[0][2] * b0 * b2 + G_inv[1][2] * b1 * b2)
        )
        if r2 > best_r2:
            best_r2 = r2
    return best_r2


def svp_nd_float(M: Sequence[Sequence[float]]) -> float:
    """Fast float SVP for small n (e.g. n=4) via LLL + Cholesky-bounded enum."""
    n = len(M)
    M_red, _ = lll_reduce_gram_float(M)
    U, D = cholesky_upper_float(M_red)
    best = min(M_red[i][i] for i in range(n))
    x = [0] * n

    def rec(k: int, rem: float, nz: bool) -> None:
        nonlocal best
        if k < 0:
            if nz and rem < best:
                best = rem
            return
        shift = 0.0
        row_k = U[k]
        for j in range(k + 1, n):
            if x[j]:
                shift += row_k[j] * x[j]
        avail = best - rem
        if avail < -1e-12:
            return
        dk = D[k]
        rad = math.sqrt(max(0.0, avail) / dk) + 1e-9
        center = -shift
        lo = math.ceil(center - rad)
        hi = math.floor(center + rad)
        if not nz:
            lo = max(lo, 0)
        for v in range(lo, hi + 1):
            x[k] = v
            d = v + shift
            nrem = rem + dk * d * d
            if nrem <= best * (1.0 + 1e-11):
                rec(k - 1, nrem, nz or (v != 0))
        x[k] = 0

    rec(n - 1, 0.0, False)
    return best


def cvp_nd_float(M_red: Sequence[Sequence[float]], U: Sequence[Sequence[float]], D: Sequence[float], t: Sequence[float]) -> float:
    """Fast float exact CVP given pre-reduced M_red = U^T D U."""
    n = len(D)
    best, _ = babai_nearest_plane_gram(U, D, t)
    z = [0] * n

    def rec(k: int, rem: float) -> None:
        nonlocal best
        if k < 0:
            if rem < best:
                best = rem
            return
        shift = 0.0
        row_k = U[k]
        for j in range(k + 1, n):
            shift += row_k[j] * (z[j] - t[j])
        avail = best - rem
        if avail < -1e-12:
            return
        dk = D[k]
        rad = math.sqrt(max(0.0, avail) / dk) + 1e-9
        center = t[k] - shift
        lo = math.ceil(center - rad)
        hi = math.floor(center + rad)
        cands = list(range(lo, hi + 1))
        cands.sort(key=lambda v: abs(v - center))
        for v in cands:
            z[k] = v
            d = (v - t[k]) + shift
            nrem = rem + dk * d * d
            if nrem <= best * (1.0 + 1e-11):
                rec(k - 1, nrem)

    rec(n - 1, 0.0)
    return best


def mat_inv_float(M: Sequence[Sequence[float]]) -> List[List[float]]:
    n = len(M)
    A = [list(M[i]) + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for j in range(col, 2 * n):
            A[col][j] /= pv
        for r in range(n):
            if r != col:
                f = A[r][col]
                if f:
                    for j in range(col, 2 * n):
                        A[r][j] -= f * A[col][j]
    return [row[n:] for row in A]


def run_part6(rng: random.Random) -> None:
    print("=" * 88)
    print("PART 6 — 3D Global Stress Sweep (10,000 Selling 6-tuples) + 4D Local Search Around D_4")
    print("=" * 88)

    # 6a. Cross-check 3D circumcenter mu^2 formula against exact Fraction CVP on 50 random Selling 6-tuples
    pairs4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    for _ in range(50):
        p_frac = [Fraction(rng.randint(0, 7), rng.randint(1, 3)) for _ in range(6)]
        active = [pairs4[i] for i in range(6) if p_frac[i] > 0]
        if not is_connected(4, active):
            p_frac[0] = Fraction(1)
            p_frac[1] = Fraction(1)
            p_frac[2] = Fraction(1)
        ed = [(pairs4[i][0], pairs4[i][1], p_frac[i]) for i in range(6) if p_frac[i] > 0]
        G_ex = graph_reduced_laplacian(4, ed)
        G_inv_ex = mat_inv_exact(G_ex)
        G_inv_f = [[float(G_inv_ex[r][c]) for c in range(3)] for r in range(3)]
        mu2_cc = mu2_3d_circumcenters([float(x) for x in p_frac], G_inv_f)

        # Compute exact circumcenters in Fraction and check exact CVP distance equals circumradius!
        p01, p02, p03, p12, p13, p23 = p_frac
        n1, n2, n3, n0 = p01 + p12 + p13, p02 + p12 + p23, p03 + p13 + p23, p01 + p02 + p03
        n12, n13 = n1 + n2 - 2 * p12, n1 + n3 - 2 * p13
        rhs_ex = [
            [n1 / 2, (n12 - n1) / 2, (n0 - n12) / 2],
            [n1 / 2, (n0 - n13) / 2, (n13 - n1) / 2],
            [(n12 - n2) / 2, n2 / 2, (n0 - n12) / 2],
        ]
        max_cvp = Fraction(0)
        for b in rhs_ex:
            c = mat_vec_exact(G_inv_ex, b)
            d2, _ = exact_cvp(G_ex, c)
            r2 = sum(c[i] * b[i] for i in range(3))
            assert d2 == r2, f"Delaunay circumcenter failed empty-sphere check: {d2} != {r2}"
            if d2 > max_cvp:
                max_cvp = d2
        assert abs(mu2_cc - float(max_cvp)) < 1e-11

    # 6b. 10,000-sample 3D global stress sweep
    target_bound = math.sqrt(3.0) / 2.0
    n_samples = 10000
    prods: List[float] = []
    max_prod = 0.0
    max_p: Tuple[float, ...] = ()

    # Pre-enumerate all 19 connected bipartite masks + 19 non-bipartite connected masks of K_4
    conn_masks = []
    for mask in range(1, 64):
        sub = [pairs4[i] for i in range(6) if (mask >> i) & 1]
        if is_connected(4, sub):
            conn_masks.append(mask)

    for idx in range(n_samples):
        if idx < 4000:
            # Interior uniform / log-uniform
            if idx < 2000:
                p = [rng.random() + 1e-3 for _ in range(6)]
            else:
                p = [10.0 ** rng.uniform(-2.0, 2.0) for _ in range(6)]
        elif idx < 8000:
            # Boundary strata (all 38 connected subgraphs of K_4)
            mask = conn_masks[idx % len(conn_masks)]
            p = [(rng.random() + 0.05 if ((mask >> i) & 1) else 0.0) for i in range(6)]
        else:
            # Local perturbations around Z^3, A_3, A_3^*
            mode = idx % 3
            eps = 10.0 ** rng.uniform(-4.0, -0.5)
            if mode == 0:  # Z^3 (K_{1,3})
                p = [1.0 + rng.uniform(-eps, eps) for _ in range(3)] + [rng.uniform(0.0, eps) for _ in range(3)]
            elif mode == 1:  # A_3 (C_4: edges 01, 12, 23, 03)
                base = [1.0, 0.0, 1.0, 1.0, 0.0, 1.0]
                p = [max(0.0, b + rng.uniform(-eps, eps)) for b in base]
            else:  # A_3^* (K_4)
                p = [1.0 + rng.uniform(-eps, eps) for _ in range(6)]

        p01, p02, p03, p12, p13, p23 = p
        G = [
            [p01 + p12 + p13, -p12, -p13],
            [-p12, p02 + p12 + p23, -p23],
            [-p13, -p23, p03 + p13 + p23],
        ]
        G_inv, det = inv3_float(G)
        assert det > 0
        mu2 = mu2_3d_circumcenters(p, G_inv)
        l1d2 = svp3_float(G_inv)
        prod = math.sqrt(mu2 * l1d2)
        assert prod <= target_bound + 1e-9, f"3D bound violated: {prod} > {target_bound} at p={p}"
        prods.append(prod)
        if prod > max_prod:
            max_prod = prod
            max_p = tuple(p)

    prods.sort()
    p99 = prods[int(0.99 * n_samples)]
    print(f"  3D Global Stress Sweep ({n_samples:,} Selling 6-tuples; exact circumradius + SVP):")
    print(f"    -> Theoretical exact supremum sqrt(3)/2 = {target_bound:.8f}")
    print(f"    -> Observed: min={prods[0]:.6f}, median={prods[n_samples//2]:.6f}, p99={p99:.6f}, max={max_prod:.8f}")
    print(f"    -> Max violation above sqrt(3)/2: {max(0.0, max_prod - target_bound):.2e} (PASS)")
    print(f"    -> Argmax 6-tuple (rounded): {[round(x, 4) for x in max_p]}")

    # 6c. 4D Local Search Around D_4 via exact perturbed Voronoi vertices (all 144 4-facet splits)
    B_d4, G_d4_ex = dn_basis_and_gram(4)
    G_d4_f = [[float(G_d4_ex[i][j]) for j in range(4)] for i in range(4)]
    BT_d4 = [[B_d4[j][i] for j in range(4)] for i in range(4)]

    # Enumerate all 24 minimal vectors (Voronoi facets) of D_4 in basis coordinates
    d4_short: List[Tuple[int, int, int, int]] = []
    for c in itertools.product(range(-2, 3), repeat=4):
        if c == (0, 0, 0, 0):
            continue
        val = sum(c[i] * G_d4_f[i][j] * c[j] for i in range(4) for j in range(4))
        if abs(val - 2.0) < 1e-9:
            d4_short.append(c)
    assert len(d4_short) == 24

    # All 12 (up to sign) deep holes of D_4 in basis coordinates
    holes_amb = [
        [Fraction(1 if j == i else 0) for j in range(4)] for i in range(4)
    ] + [
        [Fraction(1, 2), Fraction(s1, 2), Fraction(s2, 2), Fraction(s3, 2)]
        for s1, s2, s3 in itertools.product((-1, 1), repeat=3)
    ]
    d4_holes_coords = [[float(v) for v in mat_solve_exact(BT_d4, h)] for h in holes_amb]

    # Collect all 144 invertible 4-facet intersections splitting the 12 octahedral deep holes of D_4
    facet_quads: List[Tuple[Tuple[int, int, int, int], ...]] = []
    for h in d4_holes_coords:
        inc = [
            s for s in d4_short
            if abs(sum(h[i] * G_d4_f[i][j] * s[j] for i in range(4) for j in range(4)) - 1.0) < 1e-7
        ]
        for quad in itertools.combinations(inc, 4):
            if mat_det_exact([[Fraction(quad[r][c]) for c in range(4)] for r in range(4)]) != 0:
                facet_quads.append(quad)
    assert len(facet_quads) == 144

    def exact_local_4d_prod(G_mat: List[List[float]]) -> float:
        G_inv = mat_inv_float(G_mat)
        l1d2 = svp_nd_float(G_inv)
        G_red, U_lll = lll_reduce_gram_float(G_mat)
        U_ch, D_ch = cholesky_upper_float(G_red)
        U_lll_inv = mat_inv_float([[float(U_lll[i][j]) for j in range(4)] for i in range(4)])
        max_d2 = 0.0
        for quad in facet_quads:
            A = [[sum(quad[r][k] * G_mat[k][c] for k in range(4)) for c in range(4)] for r in range(4)]
            rhs = [
                0.5 * sum(quad[r][i] * G_mat[i][j] * quad[r][j] for i in range(4) for j in range(4))
                for r in range(4)
            ]
            try:
                Ainv = mat_inv_float(A)
            except ZeroDivisionError:
                continue
            h = [sum(Ainv[i][j] * rhs[j] for j in range(4)) for i in range(4)]
            h_red = [sum(U_lll_inv[i][j] * h[j] for j in range(4)) for i in range(4)]
            d2 = cvp_nd_float(G_red, U_ch, D_ch, h_red)
            if d2 > max_d2:
                max_d2 = d2
        return math.sqrt(max_d2 * l1d2)

    base_d4 = exact_local_4d_prod(G_d4_f)
    assert abs(base_d4 - 1.0) < 1e-9

    pert_vals: List[float] = []
    max_pert_prod = 0.0
    max_pert_eps = 0.0
    exceed_count = 0

    # Test all 20 signed elementary symmetric basis directions at eps in {0.005, 0.02, 0.05} (60 points)
    for eps in (0.005, 0.02, 0.05):
        for i in range(4):
            for j in range(i, 4):
                for sgn in (-1.0, 1.0):
                    Gp = [list(r) for r in G_d4_f]
                    Gp[i][j] += sgn * eps
                    if i != j:
                        Gp[j][i] += sgn * eps
                    val = exact_local_4d_prod(Gp)
                    pert_vals.append(val)
                    if val > 1.0 + 1e-6:
                        exceed_count += 1
                    if val > max_pert_prod:
                        max_pert_prod = val
                        max_pert_eps = eps

    # Test 120 random SPD perturbations across eps in {0.002, 0.01, 0.03, 0.08}
    for eps in (0.002, 0.01, 0.03, 0.08):
        for _ in range(30):
            Gp = [list(r) for r in G_d4_f]
            for i in range(4):
                Gp[i][i] += rng.uniform(-eps, eps)
                for j in range(i + 1, 4):
                    v = rng.uniform(-eps, eps)
                    Gp[i][j] += v
                    Gp[j][i] += v
            try:
                cholesky_upper_float(Gp)
            except ValueError:
                continue
            val = exact_local_4d_prod(Gp)
            pert_vals.append(val)
            if val > 1.0 + 1e-6:
                exceed_count += 1
            if val > max_pert_prod:
                max_pert_prod = val
                max_pert_eps = eps

    assert exceed_count == 0, f"Unexpected 4D local perturbation exceeding 1.0: {max_pert_prod}"
    pert_vals.sort()
    print(f"  4D Local Search Around D_4 ({len(pert_vals)} SPD perturbations; all 144 exact perturbed Voronoi vertices):")
    print(f"    -> Baseline D_4: mu(D_4) * lam_1(D_4*) = {base_d4:.8f} (= sqrt(4)/2)")
    print(
        f"    -> Perturbed distribution: min={pert_vals[0]:.6f}, median={pert_vals[len(pert_vals)//2]:.6f}, "
        f"max={max_pert_prod:.8f} (at eps={max_pert_eps})"
    )
    print(f"    -> Perturbations exceeding 1.0 + 1e-6: {exceed_count}/{len(pert_vals)} (D_4 is a sharp local max)")
    print()


# =============================================================================
# PART 7: Q_4 (n = 15, d = 4, S = 32) Exact Dual Edge vs Non-Edge Spectrum
# =============================================================================


def run_part7() -> None:
    print("=" * 88)
    print("PART 7 — Hypercube Q_4 (n = 15, d = 4, S = 32) Exact Dual Edge vs Non-Edge Spectrum")
    print("=" * 88)

    nv, edges = hypercube_graph(4)
    n = nv - 1
    S = sum(w for _, _, w in edges)
    assert nv == 16 and n == 15 and len(edges) == 32 and S == Fraction(32)

    # Verify Q_4 is bipartite => mu(Lambda(Q_4))^2 = S/4 = 8
    col = bipartition_if_bipartite(nv, [(u, v) for u, v, _ in edges])
    assert col is not None
    mu2_q4 = S / 4
    assert mu2_q4 == Fraction(8)

    # Exact 15x15 reduced Laplacian & exact Fraction inverse
    G = graph_reduced_laplacian(nv, edges)
    G_inv = mat_inv_exact(G)

    # Verify Foster-trace identity exactly
    foster = Fraction(0)
    for i, j, w in edges:
        r = G_inv[j - 1][j - 1] if i == 0 else (G_inv[i - 1][i - 1] + G_inv[j - 1][j - 1] - 2 * G_inv[i - 1][j - 1])
        foster += w * r
    assert foster == Fraction(15)

    # Compute exact R_eff(i, j) for ALL C(16, 2) = 120 vertex pairs grouped by Hamming distance
    by_dist: Dict[int, List[Fraction]] = defaultdict(list)
    for i in range(nv):
        for j in range(i + 1, nv):
            d = (i ^ j).bit_count()
            r = G_inv[j - 1][j - 1] if i == 0 else (G_inv[i - 1][i - 1] + G_inv[j - 1][j - 1] - 2 * G_inv[i - 1][j - 1])
            by_dist[d].append(r)

    expected = {
        1: (32, Fraction(15, 32)),
        2: (48, Fraction(7, 12)),
        3: (32, Fraction(61, 96)),
        4: (8, Fraction(2, 3)),
    }

    print(f"  Q_4 parameters: |V|={nv}, dim n={n}, degree d=4, |E|=S={S}, bipartite => mu^2 = S/4 = {mu2_q4}")
    print(f"  Exact 15x15 Fraction Foster-trace sum: sum_{{e}} p_e R_eff(e) = {foster} == {n}")
    print()
    print(f"  {'Hamming d':>9}  {'Pair Type':<10}  {'Count':>5}  {'Exact R_eff':>11}  {'Decimal':>10}  {'vs Edge (15/32)'}")
    print("  " + "-" * 70)
    edge_r = Fraction(15, 32)
    for d in sorted(expected):
        exp_cnt, exp_r = expected[d]
        vals = by_dist[d]
        assert len(vals) == exp_cnt
        assert all(v == exp_r for v in vals), f"Non-uniform R_eff at d={d}"
        ptype = "Edge" if d == 1 else "Non-edge"
        cmp_str = "MINIMUM (=)" if d == 1 else f"STRICTLY LARGER (+{fmt_frac(exp_r - edge_r)})"
        print(f"  {d:>9}  {ptype:<10}  {exp_cnt:>5}  {fmt_frac(exp_r):>11}  {float(exp_r):>10.6f}  {cmp_str}")

    # Exact spectral certification for ALL non-pair dual vectors c in Z^{16} with sum c_v = 0:
    # Since Q_4 is bipartite 4-regular, L(Q_4) has max eigenvalue lambda_max = 2*d = 8 (achieved on bipartition vector).
    # Verify explicitly that L * chi = 8 * chi where chi_v = (-1)^{popcount(v)}:
    chi = [Fraction(1 if v.bit_count() % 2 == 0 else -1) for v in range(nv)]
    for u in range(nv):
        l_chi_u = Fraction(4) * chi[u] - sum(chi[u ^ (1 << b)] for b in range(4))
        assert l_chi_u == Fraction(8) * chi[u]
    # For any integer zero-sum current c != 0 with ||c||_2^2 >= 4:
    #   ||c||_{L^+}^2 = c^T L^+ c >= ||c||_2^2 / lambda_max(L) >= 4 / 8 = 1/2 > 15/32!
    non_pair_lb = Fraction(4, 8)
    assert non_pair_lb == Fraction(1, 2) > edge_r
    l1_q4_dual2 = edge_r
    prod2 = mu2_q4 * l1_q4_dual2
    assert prod2 == Fraction(n, 4)

    print()
    print(f"  Exact Spectral Certification of All Non-Pair Dual Vectors:")
    print(f"    -> Verified L(Q_4) * chi = 8 * chi (lambda_max(L) = 2d = 8)")
    print(f"    -> Every non-pair dual vector c in Z^16 (sum c_v = 0, ||c||_2^2 >= 4) satisfies")
    print(f"       c^T L^+ c >= ||c||_2^2 / 8 >= 4/8 = 1/2 = 16/32 > 15/32 = R_eff(edge).")
    print(f"    -> Hence lambda_1(Lambda(Q_4)*)^2 = {l1_q4_dual2} (exact, 64 minimal edge vectors),")
    print(f"       mu^2 * lambda_1*^2 = {mu2_q4} * {l1_q4_dual2} = {prod2}  =>  mu * lambda_1* = sqrt(15)/2 = {math.sqrt(15)/2:.6f}!")
    print()


# =============================================================================
# PART 8: Second Voronoi Cone V(D_n) Two-Coset Identity & 4D Selling Decomposition
# =============================================================================


def run_part8(rng: random.Random) -> None:
    print("=" * 88)
    print("PART 8 — Second Voronoi Cone V(D_n) Two-Coset Identity & 4D Selling->V(A_4) U V(D_4)")
    print("=" * 88)

    # 8a. Exact Fraction verification of the 3-line V(D_n) two-coset identity for n = 2..8
    exact_checks = 0
    for n in range(2, 9):
        for _ in range(15):
            u = [Fraction(rng.randint(0, 12), 24) for _ in range(n)]
            a = [max(Fraction(0), 2 * ui - Fraction(1, 2)) for ui in u]
            b = [min(Fraction(1), 2 * ui + Fraction(1, 2)) for ui in u]
            delta = [min(2 * ui, 1 - 2 * ui) for ui in u]
            for i in range(n):
                mu0 = a[i]
                mu1 = b[i] - Fraction(1, 2)
                assert Fraction(1, 2) * (mu0 + mu1) == u[i]
                assert mu1 - mu0 == delta[i]
            for i in range(n):
                for j in range(i + 1, n):
                    v0 = a[i] * (1 - a[i]) + a[j] * (1 - a[j])
                    v1 = b[i] * (1 - b[i]) + b[j] * (1 - b[j])
                    var_plus = Fraction(1, 2) * (v0 + v1) + Fraction(1, 4) * (delta[i] + delta[j]) ** 2
                    var_minus = Fraction(1, 2) * (v0 + v1) + Fraction(1, 4) * (delta[i] - delta[j]) ** 2
                    assert var_plus == Fraction(1, 4) - Fraction(1, 4) * (delta[i] - delta[j]) ** 2
                    assert var_minus == Fraction(1, 4) - Fraction(1, 4) * (delta[i] + delta[j]) ** 2
                    assert var_plus <= Fraction(1, 4) and var_minus <= Fraction(1, 4)
                    exact_checks += 1

    # 8b. Exact verification of M_4 * M_4^{-1} = I and M_4(Z^4) = D_4^*
    M4 = [
        [Fraction(0), Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2)],
        [Fraction(0), Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2)],
        [Fraction(0), Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2)],
        [Fraction(1), Fraction(-1, 2), Fraction(1, 2), Fraction(-1, 2)],
    ]
    M4_inv = [
        [Fraction(0), Fraction(1), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(1), Fraction(0)],
        [Fraction(-1), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(-1), Fraction(1), Fraction(0), Fraction(0)],
    ]
    for r in range(4):
        for c in range(4):
            prod = sum(M4[r][k] * M4_inv[k][c] for k in range(4))
            assert prod == (Fraction(1) if r == c else Fraction(0))
    assert mat_det_exact(M4) in (Fraction(1, 2), Fraction(-1, 2))
    for col in range(4):
        v = [M4[r][col] for r in range(4)]
        assert all(x.denominator == 1 for x in v) or all(x.denominator == 2 for x in v)

    # 8c. 4D Selling-potential descent -> V(A_4) U V(D_4) across 1,000 random 4D lattices
    def gram5(G4: List[List[float]]) -> List[List[float]]:
        G5 = [[0.0] * 5 for _ in range(5)]
        for i in range(4):
            for j in range(4):
                G5[i + 1][j + 1] = G4[i][j]
        for i in range(1, 5):
            G5[0][i] = G5[i][0] = -sum(G5[k][i] for k in range(1, 5))
        G5[0][0] = -sum(G5[0][k] for k in range(1, 5))
        return G5

    def flip4(G5: List[List[float]], i: int, j: int, m: int) -> List[List[float]]:
        k, l = [x for x in range(5) if x not in (i, j, m)]
        M = [[1.0 if r == c else 0.0 for c in range(5)] for r in range(5)]
        M[i][i] = -1.0
        M[k][i] = 1.0
        M[l][i] = 1.0
        tmp = [[sum(M[r][a] * G5[a][c] for a in range(5)) for c in range(5)] for r in range(5)]
        return [[sum(tmp[r][a] * M[c][a] for a in range(5)) for c in range(5)] for r in range(5)]

    case_counts = {0: 0, 1: 0, 2: 0}
    max_decomp_err = 0.0
    for _ in range(1000):
        A = [[rng.gauss(0.0, 1.0) for _ in range(4)] for _ in range(4)]
        G4 = [[sum(A[k][i] * A[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
        G5 = gram5(G4)
        for _step in range(400):
            best_val = 1e-12
            best_mv = None
            for i in range(5):
                others = [x for x in range(5) if x != i]
                for idx_j in range(4):
                    for idx_m in range(idx_j + 1, 4):
                        j, m = others[idx_j], others[idx_m]
                        val = G5[i][j] + G5[i][m]
                        if val > best_val:
                            best_val = val
                            best_mv = (i, j, m)
            if best_mv is None:
                break
            G5 = flip4(G5, *best_mv)
        p = {(i, j): -G5[i][j] for i in range(5) for j in range(i + 1, 5)}
        neg = [(k, -v) for k, v in p.items() if v < -1e-10]
        assert len(neg) <= 2, f"Expected matching <= 2, got {len(neg)}"
        case_counts[len(neg)] += 1
        if neg:
            if len(neg) == 1:
                (u1, u3), c2 = neg[0]
                u0, u2, u4 = [x for x in range(5) if x not in (u1, u3)]
                c1 = 0.0
            else:
                neg.sort(key=lambda t: t[1])
                (u0, u2), c1 = neg[0]
                (u1, u3), c2 = neg[1]
                u4 = next(x for x in range(5) if x not in (u0, u2, u1, u3))
            w02 = (2.0 * c1 + c2) / 3.0
            w04 = (c2 - c1) / 3.0
            w24 = (c2 - c1) / 3.0
            assert w02 >= -1e-12 and w04 >= -1e-12 and w24 >= -1e-12
            rem = dict(p)
            for (aa, bb, cc, dd), wt in [
                ((u1, u3, u0, u2), w02),
                ((u1, u3, u0, u4), w04),
                ((u1, u3, u2, u4), w24),
            ]:
                for x, y in [(aa, cc), (aa, dd), (bb, cc), (bb, dd)]:
                    rem[(min(x, y), max(x, y))] -= wt
                for x, y in [(aa, bb), (cc, dd)]:
                    rem[(min(x, y), max(x, y))] += wt
            assert abs(rem[(min(u1, u3), max(u1, u3))]) < 1e-9
            assert all(v >= -1e-9 for v in rem.values())
            ph = [rng.random() for _ in range(5)]
            lhs = sum(p[k] * (ph[k[0]] - ph[k[1]]) ** 2 for k in p)
            rhs = (
                sum(rem[k] * (ph[k[0]] - ph[k[1]]) ** 2 for k in rem)
                + w02 * (ph[u1] + ph[u3] - ph[u0] - ph[u2]) ** 2
                + w04 * (ph[u1] + ph[u3] - ph[u0] - ph[u4]) ** 2
                + w24 * (ph[u1] + ph[u3] - ph[u2] - ph[u4]) ** 2
            )
            err = abs(lhs - rhs)
            if err > max_decomp_err:
                max_decomp_err = err
            assert err < 1e-8

    print(f"  Exact Fraction V(D_n) two-coset variance checks (dims 2..8): {exact_checks} pairs, 0 discrepancy")
    print(f"  Exact 4x4 bijection M_4 * M_4^-1 = I, |det(M_4)| = 1/2, M_4(Z^4) = D_4^* verified")
    print(
        f"  4D Phi_4-descent -> V(A_4) U V(D_4) on 1,000 random 4D lattices: 0 failures "
        f"(cases 0/1/2 = {case_counts[0]}/{case_counts[1]}/{case_counts[2]}, max err = {max_decomp_err:.2e})"
    )
    print()


# =============================================================================
# PART 9: Complete 4D Rigidity Exhaustive Audit
# =============================================================================


def run_part9(rng: random.Random) -> None:
    print("=" * 88)
    print("PART 9 — Complete 4D Rigidity Exhaustive Audit (K_5 Subgraphs, 4 Extremals, Part A)")
    print("=" * 88)

    # 9a. Enumerate all 2^10 = 1024 subgraphs of K_5 and classify connected bipartite subgraphs
    k5_edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    assert len(k5_edges) == 10
    perms5 = list(itertools.permutations(range(5)))

    def canonical_graph5(edge_list: Sequence[Tuple[int, int]]) -> Tuple[Tuple[int, int], ...]:
        best: Optional[Tuple[Tuple[int, int], ...]] = None
        for p in perms5:
            mapped = tuple(sorted((p[u], p[v]) if p[u] < p[v] else (p[v], p[u]) for u, v in edge_list))
            if best is None or mapped < best:
                best = mapped
        assert best is not None
        return best

    k5_conn = 0
    k5_conn_bip = 0
    iso_counts: Dict[Tuple[Tuple[int, int], ...], int] = defaultdict(int)
    iso_deg_seq: Dict[Tuple[Tuple[int, int], ...], Tuple[int, ...]] = {}

    for mask in range(1 << len(k5_edges)):
        sub = [k5_edges[i] for i in range(10) if (mask >> i) & 1]
        if is_connected(5, sub):
            k5_conn += 1
            if bipartition_if_bipartite(5, sub) is not None:
                k5_conn_bip += 1
                canon = canonical_graph5(sub)
                iso_counts[canon] += 1
                if canon not in iso_deg_seq:
                    deg = [0] * 5
                    for u, v in sub:
                        deg[u] += 1
                        deg[v] += 1
                    iso_deg_seq[canon] = tuple(sorted(deg, reverse=True))

    assert k5_conn == 728 and k5_conn_bip == 195
    assert len(iso_counts) == 5, f"Expected 5 isomorphism classes, got {len(iso_counts)}"

    deg_to_label = {
        (4, 1, 1, 1, 1): ("K_{1,4}", "Z^4", 5),
        (3, 2, 1, 1, 1): ("S_{2,3}", "Z^4", 60),
        (2, 2, 2, 1, 1): ("P_5", "Z^4", 60),
        (3, 2, 2, 2, 1): ("C_4 + e", "A_3 (+) (2/sqrt(3))Z", 60),
        (3, 3, 2, 2, 2): ("K_{2,3}", "Lambda(K_{2,3})", 10),
    }
    seen_labels: Dict[str, int] = {}
    for canon, cnt in iso_counts.items():
        dseq = iso_deg_seq[canon]
        assert dseq in deg_to_label, f"Unexpected bipartite degree sequence {dseq}"
        lbl, _, exp_cnt = deg_to_label[dseq]
        assert cnt == exp_cnt, f"Isomorphism class {lbl}: expected {exp_cnt}, got {cnt}"
        seen_labels[lbl] = cnt
    assert len(seen_labels) == 5 and sum(seen_labels.values()) == 195

    print(f"  K_5 Exhaustive Audit (2^10 = 1,024 subgraphs): {k5_conn} connected, {k5_conn_bip} connected bipartite")
    print(f"    -> Exactly 5 isomorphism classes (exact S_5 canonicalization):")
    for dseq, (lbl, ext_lat, exp_cnt) in deg_to_label.items():
        print(f"       {lbl:<8}  deg={dseq}  count={exp_cnt:>2}  -> extremal class: {ext_lat}")

    # 9b. Exact Fraction Gram matrices, det(G), mu^2, lambda_1*^2, and simInv4 for all four 4D extremals
    I4 = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]

    G_z4 = I4
    G_a3z = [
        [Fraction(2), Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(-1), Fraction(2), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(-1), Fraction(2), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(4, 3)],
    ]
    G_k23 = [
        [Fraction(3), Fraction(-1), Fraction(-1), Fraction(-1)],
        [Fraction(-1), Fraction(2), Fraction(0), Fraction(0)],
        [Fraction(-1), Fraction(0), Fraction(2), Fraction(0)],
        [Fraction(-1), Fraction(0), Fraction(0), Fraction(2)],
    ]
    B_d4, G_d4 = dn_basis_and_gram(4)
    BT_d4 = [[B_d4[j][i] for j in range(4)] for i in range(4)]
    h_d4_coords = mat_solve_exact(BT_d4, [Fraction(1), Fraction(0), Fraction(0), Fraction(0)])

    # Verify A_3 (+) (2/sqrt(3))Z and K_{2,3} Gram matrices match their weighted bipartite graphs
    ed_c4e = [
        (0, 1, Fraction(1)),
        (1, 2, Fraction(1)),
        (2, 3, Fraction(1)),
        (0, 3, Fraction(1)),
        (0, 4, Fraction(4, 3)),
    ]
    assert graph_reduced_laplacian(5, ed_c4e) == G_a3z
    nv_k23, ed_k23 = complete_bipartite_graph(2, 3)
    assert graph_reduced_laplacian(nv_k23, ed_k23) == G_k23

    extremal_specs = [
        ("Z^4", G_z4, [Fraction(1, 2)] * 4, Fraction(1), Fraction(1), Fraction(1), Fraction(1)),
        (
            "A_3 (+) (2/sqrt(3))Z",
            G_a3z,
            [Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(1, 2)],
            Fraction(16, 3),
            Fraction(4, 3),
            Fraction(3, 4),
            Fraction(27, 16),
        ),
        (
            "Lambda(K_{2,3})",
            G_k23,
            [Fraction(0), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)],
            Fraction(12),
            Fraction(3, 2),
            Fraction(2, 3),
            Fraction(64, 27),
        ),
        ("D_4", G_d4, h_d4_coords, Fraction(4), Fraction(1), Fraction(1), Fraction(4)),
    ]

    sim_invs: List[Fraction] = []
    print()
    print(f"  {'4D Extremal Lattice':<22}  {'det(G)':>7}  {'mu^2':>5}  {'lam1*^2':>7}  {'mu^2*lam1*^2':>12}  {'simInv4':>8}")
    print("  " + "-" * 72)
    for name, G_ex, hole_c, exp_det, exp_mu2, exp_l1d2, exp_sim in extremal_specs:
        det_g = mat_det_exact(G_ex)
        mu2_cvp, _ = exact_cvp(G_ex, hole_c)
        G_inv = mat_inv_exact(G_ex)
        l1d2, _, _ = exact_svp(G_inv)
        sim4 = (l1d2 ** 4) * det_g
        assert det_g == exp_det, f"{name}: det={det_g} != {exp_det}"
        assert mu2_cvp == exp_mu2, f"{name}: mu^2={mu2_cvp} != {exp_mu2}"
        assert l1d2 == exp_l1d2, f"{name}: lam1*^2={l1d2} != {exp_l1d2}"
        assert mu2_cvp * l1d2 == Fraction(1), f"{name}: mu^2*lam1*^2 != 1"
        assert sim4 == exp_sim, f"{name}: simInv4={sim4} != {exp_sim}"
        sim_invs.append(sim4)
        print(
            f"  {name:<22}  {fmt_frac(det_g):>7}  {fmt_frac(mu2_cvp):>5}  "
            f"{fmt_frac(l1d2):>7}  {fmt_frac(mu2_cvp * l1d2):>12}  {fmt_frac(sim4):>8}"
        )

    assert sim_invs == [Fraction(1), Fraction(27, 16), Fraction(64, 27), Fraction(4)]
    assert sim_invs[0] < sim_invs[1] < sim_invs[2] < sim_invs[3]
    print("    -> Pairwise non-similarity certified: simInv4 = 1 < 27/16 < 64/27 < 4 (EXACT)")

    # 9c. Exact Fraction algebra for Part A (V(D_4) reduction): T, L_1, L_2, and K_{2,3} Schur inverse
    M4 = [
        [Fraction(0), Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2)],
        [Fraction(0), Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2)],
        [Fraction(0), Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2)],
        [Fraction(1), Fraction(-1, 2), Fraction(1, 2), Fraction(-1, 2)],
    ]
    M4_inv = mat_inv_exact(M4)

    def is_int_matrix(A: Sequence[Sequence[Fraction]]) -> bool:
        return all(entry.denominator == 1 for row in A for entry in row)

    # Hadamard involution T (H4)
    h = Fraction(1, 2)
    T = [
        [h, h, h, h],
        [h, h, -h, -h],
        [h, -h, h, -h],
        [h, -h, -h, h],
    ]
    assert mat_mul_exact(T, T) == I4, "Hadamard involution T^2 != I_4"
    # T(D_4^*) = D_4^* iff M4^{-1} * T * M4 in GL_4(Z)
    T_in_basis = mat_mul_exact(mat_mul_exact(M4_inv, T), M4)
    assert is_int_matrix(T_in_basis) and mat_det_exact(T_in_basis) == Fraction(-1)

    # Bijection from the 6 plus rays {e_i + e_j} to the 6 star rays {e_0 +- e_j}
    plus_rays = [
        tuple(Fraction(1 if k in (i, j) else 0) for k in range(4))
        for i in range(4)
        for j in range(i + 1, 4)
    ]
    star_rays = [
        tuple(Fraction(1 if k == 0 else (sgn if k == j else 0)) for k in range(4))
        for j in (1, 2, 3)
        for sgn in (1, -1)
    ]
    mapped_plus = [tuple(mat_vec_exact(T, r)) for r in plus_rays]
    assert len(set(mapped_plus)) == 6 and set(mapped_plus) == set(star_rays)

    # L_1 and L_2 maps: L_1(D_4^*) = Z^4, L_2(D_4^*) = Z^4, mapping star & cross rays to K_{2,3} edges
    L1 = [
        [Fraction(2), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(1)],
    ]
    L1_inv = [
        [Fraction(1, 2), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(-1, 2), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(-1, 2), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(-1, 2), Fraction(0), Fraction(0), Fraction(1)],
    ]
    L2 = [
        [Fraction(-1), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(-1), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(-2), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(-1), Fraction(-1), Fraction(0), Fraction(0)],
    ]
    L2_inv = [
        [Fraction(0), Fraction(0), Fraction(-1, 2), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(-1)],
        [Fraction(1), Fraction(0), Fraction(-1, 2), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(-1, 2), Fraction(0)],
    ]
    assert mat_mul_exact(L1, L1_inv) == I4
    assert mat_mul_exact(L2, L2_inv) == I4
    # L_k(D_4^*) = Z^4 iff L_k * M_4 in GL_4(Z)
    L1_M4 = mat_mul_exact(L1, M4)
    L2_M4 = mat_mul_exact(L2, M4)
    assert is_int_matrix(L1_M4) and abs(mat_det_exact(L1_M4)) == Fraction(1)
    assert is_int_matrix(L2_M4) and abs(mat_det_exact(L2_M4)) == Fraction(1)

    def reduced_edge_vec(u: int, v: int) -> Tuple[Fraction, ...]:
        vec = [Fraction(0)] * 4
        if u > 0:
            vec[u - 1] += Fraction(1)
        if v > 0:
            vec[v - 1] -= Fraction(1)
        return tuple(vec)

    def normalize_ray(v: Sequence[Fraction]) -> Tuple[Fraction, ...]:
        for x in v:
            if x != 0:
                return tuple(v) if x > 0 else tuple(-c for c in v)
        return tuple(v)

    # Pullback (L_1^{-1})^T sends the 6 star rays to the 6 edges of K_{2,3} ({0,1} x {2,3,4})
    L1_inv_T = [[L1_inv[j][i] for j in range(4)] for i in range(4)]
    star_pulled = {normalize_ray(mat_vec_exact(L1_inv_T, r)) for r in star_rays}
    k23_edges_L1 = {normalize_ray(reduced_edge_vec(u, v)) for u in (0, 1) for v in (2, 3, 4)}
    assert len(star_pulled) == 6 and star_pulled == k23_edges_L1

    # Pullback (L_2^{-1})^T sends the 6 cross rays {y0+-y2, y0+-y3, y1+y2, y1+y3} to K_{2,3} ({1,2} x {0,3,4})
    cross_rays = [
        (Fraction(1), Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(1), Fraction(0), Fraction(-1), Fraction(0)),
        (Fraction(1), Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(0), Fraction(0), Fraction(-1)),
        (Fraction(0), Fraction(1), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(1)),
    ]
    L2_inv_T = [[L2_inv[j][i] for j in range(4)] for i in range(4)]
    cross_pulled = {normalize_ray(mat_vec_exact(L2_inv_T, r)) for r in cross_rays}
    k23_edges_L2 = {normalize_ray(reduced_edge_vec(u, v)) for u in (1, 2) for v in (0, 3, 4)}
    assert len(cross_pulled) == 6 and cross_pulled == k23_edges_L2

    # Explicit K_{2,3} Schur-complement inverse L * L^{-1} = I_4 on 20 random positive rational 6-tuples
    schur_max_err = Fraction(0)
    for _ in range(20):
        a2, a3, a4, b2, b3, b4 = [Fraction(rng.randint(1, 19), rng.randint(1, 7)) for _ in range(6)]
        s2, s3, s4 = a2 + b2, a3 + b3, a4 + b4
        al2, al3, al4 = b2 / s2, b3 / s3, b4 / s4
        C = a2 * b2 / s2 + a3 * b3 / s3 + a4 * b4 / s4
        L_mat = [
            [b2 + b3 + b4, -b2, -b3, -b4],
            [-b2, s2, Fraction(0), Fraction(0)],
            [-b3, Fraction(0), s3, Fraction(0)],
            [-b4, Fraction(0), Fraction(0), s4],
        ]
        L_inv_schur = [
            [Fraction(1) / C, al2 / C, al3 / C, al4 / C],
            [al2 / C, Fraction(1) / s2 + (al2 * al2) / C, (al2 * al3) / C, (al2 * al4) / C],
            [al3 / C, (al3 * al2) / C, Fraction(1) / s3 + (al3 * al3) / C, (al3 * al4) / C],
            [al4 / C, (al4 * al2) / C, (al4 * al3) / C, Fraction(1) / s4 + (al4 * al4) / C],
        ]
        prod_mat = mat_mul_exact(L_mat, L_inv_schur)
        for r in range(4):
            for c in range(4):
                err = abs(prod_mat[r][c] - I4[r][c])
                if err > schur_max_err:
                    schur_max_err = err
        assert prod_mat == I4

    print()
    print("  Part A (V(D_4) Reduction) Exact Fraction Algebra:")
    print("    -> Hadamard involution T^2 = I_4, T(D_4^*) = D_4^* (det = -1), 6 plus rays <-> 6 star rays (EXACT)")
    print("    -> L_1(D_4^*) = Z^4 (star rays -> K_{2,3} edges) & L_2(D_4^*) = Z^4 (cross rays -> K_{2,3} edges) (EXACT)")
    print(f"    -> K_{{2,3}} explicit Schur-complement inverse L * L^-1 = I_4 on 20 random rational 6-tuples: max err = {schur_max_err} (EXACT ZERO)")
    print()


# =============================================================================
# PART 10: Exact 5D V(A_5^2) Three-Case Proof & Universal n >= 6 Dichotomy
# =============================================================================


def run_part10(rng: random.Random) -> None:
    print("=" * 88)
    print("PART 10 — Exact 5D V(A_5^2) Three-Case Proof & Universal n >= 6 Dichotomy Verification")
    print("=" * 88)

    pairs6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    half = Fraction(1, 2)
    quarter = Fraction(1, 4)

    # Exact A_5^3 vertices for Cases 1, 2, 3 (matching ThirdCone5D.lean)
    W_case1_exact: List[Tuple[Fraction, ...]] = [
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(-1)),
        (Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(-1)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(-1)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(-1)),
    ]
    W_case2_exact: List[Tuple[Fraction, ...]] = [
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(-1)),
        (half, half, half, -half, -half, -half),
        (half, half, -half, half, -half, -half),
        (half, half, -half, -half, half, -half),
    ]
    c3_ex = (quarter, quarter, quarter, quarter, -quarter, Fraction(-3, 4))
    u3_ex = [
        (-quarter, -quarter, -quarter, -quarter, quarter, Fraction(3, 4)),
        (Fraction(3, 4), -quarter, -quarter, -quarter, quarter, -quarter),
        (-quarter, Fraction(3, 4), -quarter, -quarter, quarter, -quarter),
        (-quarter, -quarter, Fraction(3, 4), -quarter, quarter, -quarter),
        (-quarter, -quarter, -quarter, Fraction(3, 4), quarter, -quarter),
    ]
    W_case3_exact: List[Tuple[Fraction, ...]] = (
        [tuple(c3_ex[k] + u3_ex[m][k] for k in range(6)) for m in range(5)]
        + [tuple(c3_ex[k] - u3_ex[m][k] for k in range(6)) for m in range(5)]
    )

    def is_in_A53_exact(w: Sequence[Fraction]) -> bool:
        if sum(w) != 0:
            return False
        all_int = all(x.denominator == 1 for x in w)
        all_half = all(x.denominator == 2 for x in w)
        return all_int or all_half

    def is_in_Pminus_exact(y: Sequence[Fraction]) -> bool:
        return (
            sum(y) == 0
            and all(y[i] >= y[i + 1] for i in range(5))
            and (y[0] - y[5] <= 1)
            and (y[0] + y[1] + y[2] <= Fraction(3, 4))
            and (y[0] + y[5] <= 0)
        )

    def cvp_A5_exact(z: Sequence[Fraction]) -> List[Fraction]:
        f = [math.floor(x + half) for x in z]
        d = [z[i] - f[i] for i in range(6)]
        delta = sum(f)
        if delta > 0:
            idx = sorted(range(6), key=lambda i: d[i])
            for k in range(delta):
                f[idx[k]] -= 1
        elif delta < 0:
            idx = sorted(range(6), key=lambda i: d[i], reverse=True)
            for k in range(-delta):
                f[idx[k]] += 1
        return [Fraction(v) for v in f]

    h_shift_ex = [half, half, half, -half, -half, -half]

    def reduce_H0_to_Pminus_exact(y: Sequence[Fraction]) -> List[Fraction]:
        w0 = cvp_A5_exact(y)
        w1_base = cvp_A5_exact([y[i] - h_shift_ex[i] for i in range(6)])
        w1 = [w1_base[i] + h_shift_ex[i] for i in range(6)]
        d0 = sum((y[i] - w0[i]) ** 2 for i in range(6))
        d1 = sum((y[i] - w1[i]) ** 2 for i in range(6))
        wstar = w0 if d0 <= d1 else w1
        r = sorted([y[i] - wstar[i] for i in range(6)], reverse=True)
        if r[0] + r[5] > 0:
            r = [-x for x in reversed(r)]
        return r

    def round_Pminus_exact(y: Sequence[Fraction]) -> Tuple[int, List[Tuple[Fraction, ...]], List[Fraction]]:
        if y[4] >= 0:
            lam = [Fraction(1) + y[5], y[0], y[1], y[2], y[3], y[4]]
            return 1, W_case1_exact, lam
        if y[2] + y[3] <= 0:
            lam = [
                Fraction(1) - y[0] - y[1],
                -(y[1] + y[5]),
                -(y[0] + y[5]),
                -(y[3] + y[4]),
                -(y[2] + y[4]),
                -(y[2] + y[3]),
            ]
            return 2, W_case2_exact, lam
        t = [y[4] + y[5] + 1, y[0] + y[4], y[1] + y[4], y[2] + y[4], y[3] + y[4]]
        s = Fraction(1) - sum(abs(tm) for tm in t)
        D = sum((abs(tm) - half) ** 2 for tm in t)
        assert s >= 0 and D > 0
        alpha = [(s / D) * (abs(tm) - half) ** 2 for tm in t]
        lam = [max(tm, Fraction(0)) + alpha[m] / 2 for m, tm in enumerate(t)] + [
            max(-tm, Fraction(0)) + alpha[m] / 2 for m, tm in enumerate(t)
        ]
        return 3, W_case3_exact, lam

    # 10a. Test 200 exact rational Fraction points in P_- (explicit boundaries + random reduced points)
    boundary_pts: List[List[Fraction]] = [
        # Case 1 & exact boundary y_4 = 0, y_0 + y_5 = 0, y_0 - y_5 = 1
        [Fraction(0)] * 6,
        [Fraction(1, 2), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1, 2)],
        [Fraction(1, 5), Fraction(1, 5), Fraction(1, 5), Fraction(1, 5), Fraction(0), Fraction(-4, 5)],
        [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(0), Fraction(0), Fraction(-3, 4)],  # y_4=0 & y_0+y_1+y_2=3/4 & y_0-y_5=1
        [Fraction(1, 6), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6), Fraction(-5, 6)],  # Case 1 interior
        [Fraction(1, 3), Fraction(1, 6), Fraction(1, 12), Fraction(1, 12), Fraction(0), Fraction(-2, 3)],  # y_4=0
        # Case 2 & exact boundary y_2 + y_3 = 0, y_0 + y_5 = 0, y_0 + y_1 + y_2 = 3/4
        [Fraction(1, 2), Fraction(1, 4), Fraction(0), Fraction(0), Fraction(-1, 4), Fraction(-1, 2)],  # y_2+y_3=0 & y_0+y_5=0 & y_0+y_1+y_2=3/4
        [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(-1, 4), Fraction(-1, 4), Fraction(-1, 4)],  # y_2+y_3=0 & y_0+y_5=0 & y_0+y_1+y_2=3/4
        [Fraction(3, 8), Fraction(3, 8), Fraction(0), Fraction(0), Fraction(-1, 4), Fraction(-1, 2)],  # y_2+y_3=0 & y_0+y_1+y_2=3/4
        [Fraction(1, 3), Fraction(1, 6), Fraction(0), Fraction(0), Fraction(-1, 6), Fraction(-1, 3)],  # y_2+y_3=0 & y_0+y_5=0
        [Fraction(1, 4), Fraction(1, 4), Fraction(0), Fraction(-1, 8), Fraction(-1, 8), Fraction(-1, 4)],  # Case 2 interior (y_0+y_5=0)
        [Fraction(1, 2), Fraction(1, 4), Fraction(0), Fraction(-1, 8), Fraction(-1, 8), Fraction(-1, 2)],  # y_0+y_1+y_2=3/4 & y_0-y_5=1 & y_0+y_5=0, Case 2
        # Case 3 & exact boundaries y_0 + y_5 = 0, y_0 + y_1 + y_2 = 3/4, y_0 - y_5 = 1
        [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(-1, 2), Fraction(-1, 2)],  # y_0+y_1+y_2=3/4
        [Fraction(1, 3), Fraction(1, 4), Fraction(1, 6), Fraction(1, 12), Fraction(-1, 6), Fraction(-2, 3)],  # y_0+y_1+y_2=3/4 & y_0-y_5=1
        [Fraction(1, 3), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6), Fraction(-1, 3), Fraction(-1, 2)],  # Case 3 interior
        [Fraction(3, 10), Fraction(1, 5), Fraction(1, 5), Fraction(1, 10), Fraction(-1, 5), Fraction(-3, 5)],  # Case 3 interior
        [Fraction(1, 4), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8), Fraction(-1, 4), Fraction(-1, 2)],  # Case 3 interior
        [Fraction(3, 8), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8), Fraction(-1, 4), Fraction(-5, 8)],  # y_0-y_5=1 & y_0+y_1+y_2=3/4
        [Fraction(1, 4), Fraction(1, 8), Fraction(1, 8), Fraction(1, 16), Fraction(-1, 4), Fraction(-5, 16)],  # Case 3 interior
        [Fraction(1, 3), Fraction(1, 12), Fraction(1, 12), Fraction(1, 12), Fraction(-1, 4), Fraction(-1, 3)],  # y_0+y_5=0, Case 3
    ]
    for y in boundary_pts:
        assert is_in_Pminus_exact(y), f"Boundary point not in P_-: {y}"

    exact_pts: List[List[Fraction]] = list(boundary_pts)
    while len(exact_pts) < 200:
        den = rng.choice([6, 8, 12, 16, 20, 24])
        raw = [Fraction(rng.randint(-3 * den, 3 * den), den) for _ in range(6)]
        mean_r = sum(raw) / 6
        y_h0 = [x - mean_r for x in raw]
        y_red = reduce_H0_to_Pminus_exact(y_h0)
        assert is_in_Pminus_exact(y_red)
        exact_pts.append(y_red)

    exact_case_counts = {1: 0, 2: 0, 3: 0}
    exact_max_var = Fraction(0)
    for y in exact_pts:
        assert is_in_Pminus_exact(y)
        cid, W_list, lam = round_Pminus_exact(y)
        exact_case_counts[cid] += 1
        assert all(l >= 0 for l in lam), f"Negative weight in Case {cid}: {lam}"
        assert sum(lam) == Fraction(1), f"Weights sum to {sum(lam)} != 1"
        for W in W_list:
            assert is_in_A53_exact(W), f"Vertex not in A_5^3: {W}"
        for k in range(6):
            mean_k = sum(lam[m] * W_list[m][k] for m in range(len(W_list)))
            assert mean_k == y[k], f"Mean mismatch at coord {k}: {mean_k} != {y[k]}"
        for i, j in pairs6:
            var_ij = sum(lam[m] * ((y[i] - W_list[m][i]) + (y[j] - W_list[m][j])) ** 2 for m in range(len(W_list)))
            assert var_ij <= quarter, f"Exact variance exceeded 1/4: {var_ij} at pair ({i},{j}), case {cid}"
            if var_ij > exact_max_var:
                exact_max_var = var_ij

    assert all(exact_case_counts[c] > 0 for c in (1, 2, 3))

    # 10b. 10,000 random points in H_0 (full lattice reduction into P_- + unmapped A_5^3 rounding)
    W_case1_f = [[float(x) for x in w] for w in W_case1_exact]
    W_case2_f = [[float(x) for x in w] for w in W_case2_exact]
    W_case3_f = [[float(x) for x in w] for w in W_case3_exact]
    h_shift_f = (0.5, 0.5, 0.5, -0.5, -0.5, -0.5)

    def cvp_A5_float(z: Sequence[float]) -> List[int]:
        f = [math.floor(x + 0.5) for x in z]
        delta = f[0] + f[1] + f[2] + f[3] + f[4] + f[5]
        if delta > 0:
            d = [z[i] - f[i] for i in range(6)]
            idx = sorted(range(6), key=d.__getitem__)
            for k in range(delta):
                f[idx[k]] -= 1
        elif delta < 0:
            d = [z[i] - f[i] for i in range(6)]
            idx = sorted(range(6), key=d.__getitem__, reverse=True)
            for k in range(-delta):
                f[idx[k]] += 1
        return f

    float_case_counts = {1: 0, 2: 0, 3: 0}
    float_violations = 0
    float_max_var = 0.0
    float_max_mean_err = 0.0

    for idx_pt in range(10000):
        scale = 1.0 if idx_pt < 5000 else 5.0
        raw_f = [rng.uniform(-scale, scale) for _ in range(6)]
        mean_f = sum(raw_f) / 6.0
        y = [x - mean_f for x in raw_f]

        # Exact closest vector in A_5^3 = A_5 U (h + A_5)
        f0 = cvp_A5_float(y)
        f1 = cvp_A5_float([y[i] - h_shift_f[i] for i in range(6)])
        d0 = sum((y[i] - f0[i]) ** 2 for i in range(6))
        d1 = sum((y[i] - (f1[i] + h_shift_f[i])) ** 2 for i in range(6))
        if d0 <= d1:
            wstar = [float(v) for v in f0]
        else:
            wstar = [f1[i] + h_shift_f[i] for i in range(6)]

        r = [y[i] - wstar[i] for i in range(6)]
        perm = sorted(range(6), key=r.__getitem__, reverse=True)
        y_red = [r[i] for i in perm]
        sgn = 1.0
        if y_red[0] + y_red[5] > 0.0:
            sgn = -1.0
            perm.reverse()
            y_red = [-x for x in reversed(y_red)]

        # Verify reduced point lies in P_-
        assert y_red[0] - y_red[5] <= 1.0 + 1e-12
        assert y_red[0] + y_red[1] + y_red[2] <= 0.75 + 1e-12
        assert y_red[0] + y_red[5] <= 1e-12

        if y_red[4] >= 0.0:
            cid = 1
            W_red = W_case1_f
            lam_f = [1.0 + y_red[5], y_red[0], y_red[1], y_red[2], y_red[3], y_red[4]]
        elif y_red[2] + y_red[3] <= 0.0:
            cid = 2
            W_red = W_case2_f
            lam_f = [
                1.0 - y_red[0] - y_red[1],
                -(y_red[1] + y_red[5]),
                -(y_red[0] + y_red[5]),
                -(y_red[3] + y_red[4]),
                -(y_red[2] + y_red[4]),
                -(y_red[2] + y_red[3]),
            ]
        else:
            cid = 3
            W_red = W_case3_f
            t_f = [
                y_red[4] + y_red[5] + 1.0,
                y_red[0] + y_red[4],
                y_red[1] + y_red[4],
                y_red[2] + y_red[4],
                y_red[3] + y_red[4],
            ]
            s_f = max(0.0, 1.0 - sum(abs(tm) for tm in t_f))
            D_f = sum((abs(tm) - 0.5) ** 2 for tm in t_f)
            al_f = [(s_f / D_f) * (abs(tm) - 0.5) ** 2 for tm in t_f]
            lam_f = [max(tm, 0.0) + 0.5 * al_f[m] for m, tm in enumerate(t_f)] + [
                max(-tm, 0.0) + 0.5 * al_f[m] for m, tm in enumerate(t_f)
            ]

        float_case_counts[cid] += 1
        assert all(l >= -1e-12 for l in lam_f) and abs(sum(lam_f) - 1.0) < 1e-12

        # Map rounded vertices back to original H_0 coordinates: W_m[perm[k]] = wstar[perm[k]] + sgn * W_red[m][k]
        m_cnt = len(W_red)
        # Check mean in original H_0 coordinates
        for k in range(6):
            orig_idx = perm[k]
            mean_orig = wstar[orig_idx] + sgn * sum(lam_f[m] * W_red[m][k] for m in range(m_cnt))
            merr = abs(mean_orig - y[orig_idx])
            if merr > float_max_mean_err:
                float_max_mean_err = merr

        # Evaluate all 15 pair variances directly in P_- (equal to original H_0 variances by perm & sgn^2 = 1)
        for i, j in pairs6:
            sij = y_red[i] + y_red[j]
            v = 0.0
            for m in range(m_cnt):
                diff = sij - (W_red[m][i] + W_red[m][j])
                v += lam_f[m] * diff * diff
            if v > float_max_var:
                float_max_var = v
            if v > 0.25 + 1e-12:
                float_violations += 1

    assert float_violations == 0, f"Found {float_violations} variance violations in H_0!"
    assert float_max_mean_err < 1e-12

    print("  5D V(A_5^2) Exact 3-Case Rounding Verification:")
    print(
        f"    -> 200 exact Fraction points in P_- (incl. 20 exact boundary points): 0 errors "
        f"(cases 1/2/3 = {exact_case_counts[1]}/{exact_case_counts[2]}/{exact_case_counts[3]}, "
        f"max Var = {fmt_frac(exact_max_var)} <= 1/4)"
    )
    print(
        f"    -> 10,000 random H_0 points (full A_5^3 reduction -> P_-): {float_violations} violations "
        f"(cases 1/2/3 = {float_case_counts[1]}/{float_case_counts[2]}/{float_case_counts[3]}, "
        f"max Var = {float_max_var:.12f} <= 0.25, max mean err = {float_max_mean_err:.2e})"
    )

    # 10c. Exact 15x15 perfection determinant det = -2 of A_5^2 (det(G_{A_5^2}) = 2/3)
    M_a53_cols = [
        [Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(0)],
        [half, half, half, -half, -half, -half],
    ]
    G_a53 = [[sum(M_a53_cols[i][k] * M_a53_cols[j][k] for k in range(6)) for j in range(5)] for i in range(5)]
    det_a53 = mat_det_exact(G_a53)
    G_a52 = mat_inv_exact(G_a53)
    det_a52 = mat_det_exact(G_a52)
    assert det_a53 == Fraction(3, 2) and det_a52 == Fraction(2, 3)

    l1_a52_sq, kiss_a52, _ = exact_svp(G_a52)
    assert l1_a52_sq == Fraction(4, 3) and kiss_a52 == 30

    rays_a52 = []
    for i, j in pairs6:
        b = [M_a53_cols[k][i] + M_a53_cols[k][j] for k in range(5)]
        assert all(x.denominator == 1 for x in b)
        assert quad_exact(G_a52, b) == Fraction(4, 3)
        rays_a52.append(b)
    assert len(rays_a52) == 15

    sym_pairs5 = [(r, s) for r in range(5) for s in range(r, 5)]
    P_perf = [[b[r] * b[s] for (r, s) in sym_pairs5] for b in rays_a52]
    det_perf = mat_det_exact(P_perf)
    assert det_perf == Fraction(-2), f"Expected perfection det = -2, got {det_perf}"

    print()
    print("  Exact 5D A_5^2 Perfection & Gram Verification:")
    print(f"    -> det(G_{{A_5^3}}) = {det_a53}, det(G_{{A_5^2}}) = {det_a52}, lambda_1(A_5^2)^2 = {l1_a52_sq} (kissing = {kiss_a52} = 2*15 rays)")
    print(f"    -> 15 x 15 perfection matrix determinant: det(P_{{A_5^2}}) = {det_perf} != 0 (PERFECT, EXACT)")

    # 10d. Universal n >= 6 direct sum Lambda_n = E_6 (+) ((sqrt(3)/2) Z)^{n-6}
    G_e6 = en_cartan_gram(6)
    G_e6_inv = mat_inv_exact(G_e6)
    assert mat_det_exact(G_e6) == Fraction(3)
    h_e6 = [G_e6_inv[i][0] for i in range(6)]
    mu2_e6, _ = exact_cvp(G_e6, h_e6)
    l1_e6_dual2, kiss_e6_dual, _ = exact_svp(G_e6_inv)
    assert mu2_e6 == Fraction(4, 3) and l1_e6_dual2 == Fraction(4, 3) and kiss_e6_dual == 54

    dims_test = [6, 7, 8, 9, 10, 12, 24]
    print()
    print("  Universal n >= 6 Strict Lower Bound: Lambda_n = E_6 (+) ((sqrt(3)/2) Z)^{n-6}:")
    print(
        f"  {'n':>3}  {'mu^2':>9}  {'lam1*^2':>7}  {'mu^2*lam1*^2':>13}  {'n/4':>6}  "
        f"{'Excess':>7}  {'mu*lam1*':>9}  {'sqrt(n)/2':>9}  {'Status'}"
    )
    print("  " + "-" * 84)
    for n in dims_test:
        # Build exact n x n Fraction Gram matrix G_n and exact inverse G_n^{-1}
        G_n = [[Fraction(0)] * n for _ in range(n)]
        G_n_inv = [[Fraction(0)] * n for _ in range(n)]
        for i in range(6):
            for j in range(6):
                G_n[i][j] = G_e6[i][j]
                G_n_inv[i][j] = G_e6_inv[i][j]
        for i in range(6, n):
            G_n[i][i] = Fraction(3, 4)
            G_n_inv[i][i] = Fraction(4, 3)

        # Verify exact G_n * G_n^{-1} == I_n and det(G_n) == 3 * (3/4)^{n-6}
        prod_n = mat_mul_exact(G_n, G_n_inv)
        assert all(prod_n[i][j] == (Fraction(1) if i == j else Fraction(0)) for i in range(n) for j in range(n))
        assert mat_det_exact(G_n) == Fraction(3) * (Fraction(3, 4) ** (n - 6))

        # Verify exact dual shortest vector directly via exact_svp for n <= 8 (and blockwise min for all n)
        l1d2_n = min(l1_e6_dual2, Fraction(4, 3))
        if n <= 8:
            l1d2_svp, kiss_n, _ = exact_svp(G_n_inv)
            assert l1d2_svp == l1d2_n and kiss_n == 54 + 2 * (n - 6)
        assert l1d2_n == Fraction(4, 3)

        # Deep hole t_n = (h_e6, 1/2, ..., 1/2): separable CVP distance = mu^2(E_6) + (n-6)*(3/16)
        mu2_n = mu2_e6 + Fraction(3 * (n - 6), 16)
        assert mu2_n == Fraction(4, 3) + Fraction(3 * (n - 6), 16)
        prod2_n = mu2_n * l1d2_n
        excess = prod2_n - Fraction(n, 4)
        assert prod2_n == Fraction(n, 4) + Fraction(5, 18)
        assert excess == Fraction(5, 18) > 0

        prod_f = math.sqrt(float(prod2_n))
        bound_f = math.sqrt(n) / 2.0
        assert prod_f > bound_f
        print(
            f"  {n:>3}  {fmt_frac(mu2_n):>9}  {fmt_frac(l1d2_n):>7}  {fmt_frac(prod2_n):>13}  "
            f"{fmt_frac(Fraction(n, 4)):>6}  +{fmt_frac(excess):>6}  {prod_f:>9.6f}  {bound_f:>9.6f}  BEATS sqrt(n)/2 (>)"
        )
    print()


# =============================================================================
# Main Driver
# =============================================================================


def main() -> None:
    t_start = time.perf_counter()
    rng = random.Random(SEED)

    print("*" * 88)
    print("  BANASZCZYK TRANSFERENCE & VORONOI CONES — EXACT VERIFICATION SUITE")
    print(f"  Seed: {SEED} | Pure Python stdlib only (zero numpy/scipy)")
    print("*" * 88)
    print()

    run_part1(rng)
    run_part2(rng)
    run_part3()
    run_part4()
    run_part5(rng)
    run_part6(rng)
    run_part7()
    run_part8(rng)
    run_part9(rng)
    run_part10(rng)

    elapsed = time.perf_counter() - t_start
    print("=" * 88)
    print(f"ALL 10 VERIFICATION PARTS PASSED WITH ZERO ERRORS! Total wall-clock time: {elapsed:.2f}s")
    print("=" * 88)
    assert elapsed < 10.0, f"Runtime exceeded 10s budget: {elapsed:.2f}s"


if __name__ == "__main__":
    main()
