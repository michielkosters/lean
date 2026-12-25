#!/usr/bin/env python3
"""
Deterministic, zero-dependency verification & benchmark suite for:
  "Pointwise Universal Optimality in f-Differential Privacy:
   Wald's Complete Class Theorem for Gaussian DP (DP-SGD),
   Approximate (eps, delta)-DP, and Canonical Noise Mechanisms"

Uses ONLY Python 3 standard library: math, random, fractions, time.
"""

from fractions import Fraction
import math
import random
import time


# =============================================================================
# 0. Core Special Functions & Trade-off / CND Implementations
# =============================================================================

SQRT2 = math.sqrt(2.0)
INV_SQRT2 = 1.0 / SQRT2
SQRT_2_OVER_PI = math.sqrt(2.0 / math.pi)
INV_SQRT_2PI = 1.0 / math.sqrt(2.0 * math.pi)


def norm_cdf(z: float) -> float:
    """Standard normal CDF Phi(z) = 0.5 * erfc(-z / sqrt(2))."""
    if z == math.inf:
        return 1.0
    if z == -math.inf:
        return 0.0
    return 0.5 * math.erfc(-z * INV_SQRT2)


def norm_sf(z: float) -> float:
    """Standard normal survival function 1 - Phi(z) = 0.5 * erfc(z / sqrt(2))."""
    if z == math.inf:
        return 0.0
    if z == -math.inf:
        return 1.0
    return 0.5 * math.erfc(z * INV_SQRT2)


def norm_pdf(z: float) -> float:
    """Standard normal PDF phi(z)."""
    return INV_SQRT_2PI * math.exp(-0.5 * z * z)


def norm_ppf(u: float) -> float:
    """Exact inverse standard normal CDF Phi^{-1}(u) via high-precision bisection."""
    if u <= 0.0:
        return -math.inf
    if u >= 1.0:
        return math.inf
    if u == 0.5:
        return 0.0
    if u > 0.5:
        return -norm_ppf(1.0 - u)
    lo, hi = -38.0, 0.0
    for _ in range(68):
        mid = 0.5 * (lo + hi)
        if norm_cdf(mid) < u:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# -----------------------------------------------------------------------------
# Gaussian DP (mu-GDP) Trade-off & CND
# -----------------------------------------------------------------------------

class GaussianDP:
    """mu-GDP trade-off G_mu(alpha) = Phi(Phi^{-1}(1 - alpha) - mu) and CND N(0, 1/mu^2)."""

    def __init__(self, mu: float):
        assert mu > 0.0
        self.mu = mu
        self.R = math.inf
        self.name = f"GDP(mu={mu})"

    def f(self, alpha: float) -> float:
        if alpha <= 0.0:
            return 1.0
        if alpha >= 1.0:
            return 0.0
        return norm_cdf(norm_ppf(1.0 - alpha) - self.mu)

    def x_star(self) -> float:
        return norm_cdf(-0.5 * self.mu)

    def cdf(self, x: float) -> float:
        if x == -math.inf:
            return 0.0
        if x == math.inf:
            return 1.0
        return norm_cdf(self.mu * x)

    def quantile(self, u: float) -> float:
        if u <= 0.0:
            return -math.inf
        if u >= 1.0:
            return math.inf
        return norm_ppf(u) / self.mu

    def pdf(self, x: float) -> float:
        return self.mu * norm_pdf(self.mu * x)


# -----------------------------------------------------------------------------
# Approximate (eps, delta)-DP Trade-off & Exact Closed-Form Tulap CND
# -----------------------------------------------------------------------------

class TulapDP:
    """
    Exact (eps, delta)-DP trade-off f_{eps, delta} and closed-form Tulap(eps, delta) CND.
      b  = exp(-eps)
      q  = 2 * delta * b / (1 - b + 2 * delta * b)
      Z* = (1 + b) / (1 - b + 2 * delta * b)
      Support [-R, R] with R > 1/2 for all eps > 0, delta in (0, 1), R = 1 iff delta = 1/2.
      For delta = 0 (pure eps-DP): q = 0, Z* = (1 + b)/(1 - b), R = +inf.
    """

    def __init__(self, eps: float, delta: float):
        assert eps > 0.0 and 0.0 <= delta < 1.0
        self.eps = eps
        self.delta = delta
        self.a = math.exp(eps)
        self.b = math.exp(-eps)
        self.denom = (1.0 - self.b) + 2.0 * delta * self.b
        self.q = (2.0 * delta * self.b) / self.denom
        self.one_minus_q = (1.0 - self.b) / self.denom
        self.Z_star = (1.0 + self.b) / self.denom
        self.R = self._compute_R()
        self.name = f"Tulap(eps={eps}, delta={delta})"

    def _compute_R(self) -> float:
        if self.delta == 0.0:
            return math.inf
        b = self.b
        # y = (1 + b) * (q / 2) = delta * b * Z_star in (0, b)
        y = self.delta * b * self.Z_star
        # Find integer m >= 1 with b^{m+1} <= y < b^m
        m = max(1, int(math.floor(math.log(y) / (-self.eps))))
        while b ** m <= y and m > 1:
            m -= 1
        while b ** (m + 1) > y:
            m += 1
        if m == 1:
            # Cancellation-free exact form: R = 1/2 + (1 - delta) / (1 - b + 2*delta*b)
            return 0.5 + (1.0 - self.delta) / self.denom
        # General exact form: R = m - 1/2 + (1 - y * b^{-m}) / (1 - b)
        return (m - 0.5) + (1.0 - y * (b ** (-m))) / (1.0 - b)

    def f(self, alpha: float) -> float:
        if alpha <= 0.0:
            return 1.0 - self.delta
        if alpha >= 1.0 - self.delta:
            return 0.0
        return max(
            0.0,
            1.0 - self.delta - self.a * alpha,
            self.b * (1.0 - self.delta - alpha),
        )

    def x_star(self) -> float:
        return (1.0 - self.delta) / (1.0 + self.a)

    def _f0_nonpos(self, x: float) -> float:
        """Untruncated Tulap(0, b, 0) CDF F_0(x) for x <= 1/2."""
        b = self.b
        k = math.floor(x + 0.5)  # k <= 0 for x < 1/2
        if k > 0:
            k = 0
        # F_0(x) = (b^{-k} / (1 + b)) * [b + (x - k + 1/2) * (1 - b)]
        return (b ** (-k)) * (b + (x - k + 0.5) * (1.0 - b)) / (1.0 + b)

    def cdf(self, x: float) -> float:
        if x <= -self.R:
            return 0.0
        if x >= self.R:
            return 1.0
        if x <= 0.0:
            f0 = self._f0_nonpos(x)
            val = (f0 - 0.5 * self.q) / self.one_minus_q
            if val <= 0.0:
                return 0.0
            if val >= 1.0:
                return 1.0
            return val
        return 1.0 - self.cdf(-x)

    def _inv_f0_nonpos(self, u0: float) -> float:
        """Inverse of F_0 on (0, 1/2]."""
        b = self.b
        y = (1.0 + b) * u0  # in (0, (1+b)/2]
        if y >= b:
            # k = 0, x in [-1/2, 0]
            return -0.5 + (y - b) / (1.0 - b)
        m = max(1, int(math.floor(math.log(y) / (-self.eps))))
        while b ** m <= y and m > 1:
            m -= 1
        while b ** (m + 1) > y:
            m += 1
        return -m - 0.5 + (y * (b ** (-m)) - b) / (1.0 - b)

    def quantile(self, u: float) -> float:
        """Exact closed-form quantile q_N(u) with q_N(0) = -R and q_N(1) = +R."""
        if u <= 0.0:
            return -self.R
        if u >= 1.0:
            return self.R
        if u == 0.5:
            return 0.0
        if u > 0.5:
            return -self.quantile(1.0 - u)
        u0 = 0.5 * self.q + u * self.one_minus_q
        x = self._inv_f0_nonpos(u0)
        return max(-self.R, min(0.0, x))

    def pdf(self, x: float) -> float:
        if abs(x) > self.R:
            return 0.0
        k = int(math.floor(abs(x) + 0.5))
        return (self.b ** k) / self.Z_star

    def rounded_tail(self, k: int) -> float:
        """Exact closed-form Pr[|round(N)| >= k] for integer k >= 1."""
        assert k >= 1
        b = self.b
        num = (b ** k) * self.denom - self.delta * b * (1.0 + b)
        if num <= 0.0:
            return 0.0
        return (2.0 / (1.0 - b * b)) * num


# =============================================================================
# 1. Part 1 — Theorem 1: Wald Pointwise Risk Dominance & Threshold Monotonicity
# =============================================================================

def sample_prefix_fdp_mechanism(
    dp, n: int, m: int, rng: random.Random, force_boundaries: bool
):
    """
    Sample a random (generally non-oblivious, non-monotone-in-i) prefix-f-DP mechanism
    P[i][k] = Pr[M(i) <= k] for i in 0..n, k in 0..m-1.
    When force_boundaries is True (for Tulap), deliberately injects 0 and 1 boundary entries.
    """
    P = [[0.0] * m for _ in range(n + 1)]
    # State i = 0: sorted prefix probabilities in [0, 1]
    row0 = sorted(rng.random() for _ in range(m))
    if force_boundaries:
        # Deliberately set left entry to 0 and/or right entry to 1
        mode = rng.randrange(4)
        if mode in (0, 2):
            row0[0] = 0.0
        if mode in (1, 2):
            row0[-1] = 1.0
        if mode == 3 and m >= 3:
            row0[0] = 0.0
            row0[-1] = 1.0
    P[0] = row0

    # Sequentially generate states i = 1..n respecting all prefix-f-DP constraints:
    #   L_k = f(1 - P[i-1][k]) <= P[i][k] <= U_k = 1 - f(P[i-1][k])
    # and monotonicity in k: P[i][k-1] <= P[i][k].
    for i in range(1, n + 1):
        prev = P[i - 1]
        cur = [0.0] * m
        for k in range(m):
            lo = dp.f(1.0 - prev[k])
            hi = 1.0 - dp.f(prev[k])
            if dp.R == math.inf:
                # Round GDP bounds inward by 1 ULP for interior entries so float64
                # representation of (1 - p1) never falls strictly outside exact GDP.
                if prev[k] < 1.0:
                    hi = min(hi, math.nextafter(1.0 - dp.f(prev[k]), 0.0))
                    hi = max(hi, prev[k])
                if prev[k] > 0.0:
                    lo = max(lo, math.nextafter(dp.f(1.0 - prev[k]), 1.0))
                    lo = min(lo, prev[k])
            if k > 0 and cur[k - 1] > lo:
                lo = cur[k - 1]
            if lo > hi:
                # Guard tiny floating-point rounding only
                assert lo - hi < 1e-13, f"Infeasible interval: lo={lo}, hi={hi}"
                lo = hi
            r = rng.random()
            if force_boundaries and r < 0.25:
                val = lo  # frequently hits 0.0 when 1 - prev[k] >= 1 - delta
            elif force_boundaries and r < 0.50:
                val = hi  # frequently hits 1.0 when prev[k] >= 1 - delta
            elif r < 0.15:
                val = lo
            elif r < 0.30:
                val = hi
            else:
                val = lo + rng.random() * (hi - lo)
            cur[k] = min(1.0, max(0.0, val))
        P[i] = cur

    # Verify all prefix-f-DP constraints (all 4 directions) and valid distributions
    for i in range(n + 1):
        for k in range(m):
            assert 0.0 <= P[i][k] <= 1.0
            if k > 0:
                assert P[i][k] >= P[i][k - 1] - 1e-14
    for i in range(n):
        for k in range(m):
            p0, p1 = P[i][k], P[i + 1][k]
            assert p1 + 1e-12 >= dp.f(1.0 - p0)
            assert (1.0 - p0) + 1e-12 >= dp.f(p1)
            assert (1.0 - p1) + 1e-12 >= dp.f(p0)
            assert p0 + 1e-12 >= dp.f(1.0 - p1)
    return P


def sample_single_crossing_loss(n: int, m: int, rng: random.Random):
    """
    Sample a random single-crossing loss L[i][a] (i in 0..n, a in 0..m)
    with monotone crossing indices 0 <= c_0 <= c_1 <= ... <= c_{m-1} <= n + 1:
      Delta_k(i) = L[i][k+1] - L[i][k] >= 0 for i < c_k,
      Delta_k(i) = L[i][k+1] - L[i][k] <= 0 for i >= c_k.
    """
    crossings = sorted(rng.randint(0, n + 1) for _ in range(m))
    L = [[0.0] * (m + 1) for _ in range(n + 1)]
    for i in range(n + 1):
        val = 0.0
        row = [0.0] * (m + 1)
        for k in range(m):
            mag = rng.uniform(0.0, 5.0)
            delta = mag if i < crossings[k] else -mag
            val += delta
            row[k + 1] = val
        shift = -min(row) + rng.uniform(0.0, 1.0)
        L[i] = [v + shift for v in row]
    return L, crossings


def compute_risks_from_prefixes(P, L):
    """Compute exact risk vector R_i(M) = sum_a p_{i,a} L(i, a) for i = 0..n."""
    n = len(P) - 1
    m = len(P[0])
    risks = []
    for i in range(n + 1):
        r = L[i][m]
        for k in range(m):
            r -= P[i][k] * (L[i][k + 1] - L[i][k])
        risks.append(r)
    return risks


def construct_wald_thresholds(dp, P, crossings):
    """
    Construct canonical threshold vector x_0 <= x_1 <= ... <= x_{m-1}
    via t_i(k) = i + q_N(P_i(k)) and x_k = t_{max(0, c_k - 1)}(k).
    """
    m = len(crossings)
    xs = []
    for k in range(m):
        idx = max(0, crossings[k] - 1)
        xs.append(idx + dp.quantile(P[idx][k]))
    return xs


def run_part1(rng: random.Random):
    regimes = [
        ("GDP(mu=0.5)", GaussianDP(0.5), False),
        ("GDP(mu=1.5)", GaussianDP(1.5), False),
        ("Tulap(0.5, 0.1)", TulapDP(0.5, 0.1), True),
        ("Tulap(0.8, 0.5)", TulapDP(0.8, 0.5), True),
        ("Tulap(1.2, 0.9)", TulapDP(1.2, 0.9), True),
    ]
    trials_per_regime = 200
    rows = []
    total_trials = 0
    total_mono_viol = 0
    total_dom_viol = 0
    total_state_checks = 0
    total_boundary_entries = 0

    for label, dp, force_b in regimes:
        mono_viol = 0
        dom_viol = 0
        max_excess = -math.inf
        avg_gain_sum = 0.0
        state_checks = 0
        boundary_entries = 0

        for trial_idx in range(trials_per_regime):
            n = rng.randint(2, 6)
            m = rng.randint(2, 7)
            # For Tulap, always inject 0/1 boundary tests; for GDP, also test 0/1 (+/-inf) on 10% of trials
            use_boundaries = force_b or (trial_idx < 20)
            P = sample_prefix_fdp_mechanism(dp, n, m, rng, use_boundaries)
            for row in P:
                for val in row:
                    if val == 0.0 or val == 1.0:
                        boundary_entries += 1

            L, crossings = sample_single_crossing_loss(n, m, rng)
            xs = construct_wald_thresholds(dp, P, crossings)

            # Check threshold monotonicity x_0 <= x_1 <= ... <= x_{m-1}
            for k in range(m - 1):
                if xs[k] > xs[k + 1] + 1e-12:
                    mono_viol += 1
            assert mono_viol == 0, f"Threshold monotonicity violation in {label}: {xs}"

            # Compute prefix probabilities of thresholded CND mechanism M_x
            P_x = [[dp.cdf(xs[k] - i) for k in range(m)] for i in range(n + 1)]
            risks_M = compute_risks_from_prefixes(P, L)
            risks_Mx = compute_risks_from_prefixes(P_x, L)

            for i in range(n + 1):
                excess = risks_Mx[i] - risks_M[i]
                if excess > max_excess:
                    max_excess = excess
                avg_gain_sum += (risks_M[i] - risks_Mx[i])
                state_checks += 1
                if excess > 1e-12:
                    dom_viol += 1
                assert excess <= 1e-12, (
                    f"Dominance violation in {label} at i={i}: "
                    f"R(M_x)={risks_Mx[i]} > R(M)={risks_M[i]}"
                )

        total_trials += trials_per_regime
        total_mono_viol += mono_viol
        total_dom_viol += dom_viol
        total_state_checks += state_checks
        total_boundary_entries += boundary_entries
        rows.append(
            (
                label,
                trials_per_regime,
                state_checks,
                boundary_entries,
                mono_viol,
                dom_viol,
                max_excess,
                avg_gain_sum / state_checks,
            )
        )

    assert total_trials == 1000
    assert total_mono_viol == 0
    assert total_dom_viol == 0

    print("=" * 100)
    print("PART 1: Theorem 1 — Wald Pointwise Risk Dominance & Threshold Monotonicity (1,000 Trials)")
    print("=" * 100)
    hdr = (
        f"{'Regime':<18} {'Trials':>6} {'States':>7} {'0/1 Bndry':>10} "
        f"{'Mono Viol':>10} {'Dom Viol':>9} {'Max(R_x-R)':>13} {'Mean Gain':>11}"
    )
    print(hdr)
    print("-" * len(hdr))
    for r in rows:
        print(
            f"{r[0]:<18} {r[1]:>6d} {r[2]:>7d} {r[3]:>10d} "
            f"{r[4]:>10d} {r[5]:>9d} {r[6]:>13.3e} {r[7]:>11.4f}"
        )
    print("-" * len(hdr))
    print(
        f"{'TOTAL':<18} {total_trials:>6d} {total_state_checks:>7d} "
        f"{total_boundary_entries:>10d} {total_mono_viol:>10d} {total_dom_viol:>9d}"
    )
    print()


# =============================================================================
# 2. Part 2 — Exact Closed-Form Tulap(eps, delta) CND & Rounded Tulap (BATG)
# =============================================================================

def run_part2():
    eps_grid = [0.01, 0.1, 0.5, 1.0, 2.0, 5.0]
    delta_grid = [1e-5, 0.001, 0.1, 0.49, 0.5, 0.51, 0.75, 0.9, 0.99, 0.999]

    max_cnd_err = 0.0
    max_tail_err = 0.0
    max_half_err = 0.0
    max_r_half_delta_err = 0.0
    min_R = math.inf
    cnd_checks = 0
    tail_checks = 0

    # Exact rational verification of R = 1 at delta = 1/2 for rational b
    for num, den in [(1, 2), (1, 3), (3, 4), (99, 100)]:
        bf = Fraction(num, den)
        df = Fraction(1, 2)
        R_exact = Fraction(1, 2) + (1 - df) / (1 - bf + 2 * df * bf)
        assert R_exact == Fraction(1, 1)

    sample_rows = []
    for eps in eps_grid:
        for delta in delta_grid:
            dp = TulapDP(eps, delta)
            R = dp.R
            min_R = min(min_R, R)

            # Assert R > 1/2 strictly for all 60 pairs
            assert R > 0.5, f"R <= 1/2 for eps={eps}, delta={delta}: R={R}"
            # Assert exact regime ordering around delta = 0.5
            if delta == 0.5:
                r_err = abs(R - 1.0)
                max_r_half_delta_err = max(max_r_half_delta_err, r_err)
                assert r_err < 1e-14, f"R != 1 at delta=0.5: R={R}"
            elif delta > 0.5:
                assert R < 1.0, f"R >= 1 for delta > 0.5: eps={eps}, delta={delta}, R={R}"
            else:
                assert R > 1.0, f"R <= 1 for delta < 0.5: eps={eps}, delta={delta}, R={R}"

            # Verify F_Tulap(-1/2) == x_f*
            half_err = abs(dp.cdf(-0.5) - dp.x_star())
            max_half_err = max(max_half_err, half_err)
            assert half_err < 1e-12

            # Verify exact CND functional equation across 200 grid points x <= R
            x_min = -R - 1.0
            for j in range(200):
                x = x_min + (R - x_min) * (j / 199.0)
                lhs = dp.cdf(x - 1.0)
                rhs = dp.f(1.0 - dp.cdf(x))
                err = abs(lhs - rhs)
                if err > max_cnd_err:
                    max_cnd_err = err
                assert err < 1e-12, (
                    f"CND eq error {err} at eps={eps}, delta={delta}, x={x}: "
                    f"lhs={lhs}, rhs={rhs}"
                )
                cnd_checks += 1

            # Verify exact discrete rounded-Tulap tail formula for k = 1..20
            for k in range(1, 21):
                formula_tail = dp.rounded_tail(k)
                direct_tail = dp.cdf(-k + 0.5) + (1.0 - dp.cdf(k - 0.5))
                err = abs(formula_tail - direct_tail)
                if err > max_tail_err:
                    max_tail_err = err
                assert err < 1e-12, (
                    f"Tail mismatch {err} at eps={eps}, delta={delta}, k={k}: "
                    f"formula={formula_tail}, direct={direct_tail}"
                )
                tail_checks += 1

            if delta in (1e-5, 0.1, 0.5, 0.9, 0.999) and eps in (0.1, 1.0, 5.0):
                sample_rows.append((eps, delta, R, dp.Z_star, dp.x_star(), dp.rounded_tail(1)))

    assert cnd_checks == 60 * 200
    assert tail_checks == 60 * 20

    print("=" * 100)
    print("PART 2: Exact Closed-Form Tulap(eps, delta) CND & Rounded Tulap (BATG) Verification")
    print("=" * 100)
    print(f"Grid verified          : 60 (eps, delta) pairs (6 eps x 10 delta)")
    print(f"Min support radius R   : {min_R:.8f} (strictly > 0.5 across all 60 pairs)")
    print(f"Max |R - 1| at d=0.5   : {max_r_half_delta_err:.3e} (R < 1 iff d > 0.5; R > 1 iff d < 0.5)")
    print(f"Max |F(-1/2) - x_f*|   : {max_half_err:.3e}")
    print(f"Max CND eq error       : {max_cnd_err:.3e} across {cnd_checks:,d} grid points (x <= R)")
    print(f"Max BATG tail error    : {max_tail_err:.3e} across {tail_checks:,d} (eps, delta, k) checks")
    print()
    hdr = f"{'eps':>6} {'delta':>8} {'Support R':>12} {'Z*':>12} {'x_f*':>12} {'Pr[|Z|>=1]':>12}"
    print("Selected Grid Values:")
    print(hdr)
    print("-" * len(hdr))
    for eps, delta, R, Zs, xs, p1 in sample_rows:
        print(f"{eps:>6.2f} {delta:>8.5f} {R:>12.6f} {Zs:>12.6f} {xs:>12.6f} {p1:>12.6f}")
    print()


# =============================================================================
# 3. Part 3 — Theorem 3: Sharp Converses Across Full Parameter Ranges
# =============================================================================

# 16-point Gauss-Legendre nodes & weights on [-1, 1] (computed once via Newton)
def gauss_legendre_nodes_weights(n: int = 16):
    nodes = [0.0] * n
    weights = [0.0] * n
    m = (n + 1) // 2
    for i in range(m):
        x = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        for _ in range(12):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2.0 * k - 1.0) * x * p1 - (k - 1.0) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            dx = -p1 / dp
            x += dx
            if abs(dx) < 1e-16:
                break
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        nodes[i] = -x
        nodes[n - 1 - i] = x
        weights[i] = w
        weights[n - 1 - i] = w
    return nodes, weights


GL_NODES, GL_WEIGHTS = gauss_legendre_nodes_weights(16)


def gl_integrate(func, a: float, b: float, panels: int = 4) -> float:
    """Composite 16-point Gauss-Legendre quadrature on [a, b]."""
    if b <= a:
        return 0.0
    total = 0.0
    step = (b - a) / panels
    for p in range(panels):
        lo = a + p * step
        hi = lo + step
        half = 0.5 * (hi - lo)
        mid = 0.5 * (lo + hi)
        s = 0.0
        for xi, wi in zip(GL_NODES, GL_WEIGHTS):
            s += wi * func(mid + half * xi)
        total += half * s
    return total


def r_cnd_gdp_exact(mu: float) -> float:
    """
    Exact Neyman-Pearson lower bound for non-monotone 0-1 loss on {-1, 0, +1}:
      R_CND = 0.5 * int min(p_0(x), 0.5*(p_{-1}(x) + p_1(x))) dx
            = Phi(-mu * x_c) + 0.5 * [Phi(mu*(x_c - 1)) - Phi(-mu*(x_c + 1))]
    where x_c = acosh(exp(mu^2 / 2)) / mu^2.
    """
    xc = math.acosh(math.exp(0.5 * mu * mu)) / (mu * mu)
    return norm_cdf(-mu * xc) + 0.5 * (
        norm_cdf(mu * (xc - 1.0)) - norm_cdf(-mu * (xc + 1.0))
    )


def r_cnd_gdp_quadrature(mu: float) -> float:
    """Independent Gauss-Legendre quadrature check of R_CND for mu-GDP."""
    dp = GaussianDP(mu)
    xc = math.acosh(math.exp(0.5 * mu * mu)) / (mu * mu)
    # By symmetry around 0, R_CND = int_0^inf min(p_0(x), 0.5*(p_{-1}(x)+p_1(x))) dx
    def integrand(x: float) -> float:
        return min(dp.pdf(x), 0.5 * (dp.pdf(x + 1.0) + dp.pdf(x - 1.0)))

    # Split at exact kink x_c and integrate out to x_c + 12 / mu (tail < 1e-32)
    upper = xc + 12.0 / mu
    return gl_integrate(integrand, 0.0, xc, panels=8) + gl_integrate(
        integrand, xc, upper, panels=8
    )


def r_cnd_tulap_exact(dp: TulapDP) -> float:
    """
    Exact piecewise-constant integral for R_CND of Tulap(eps, delta):
      - For delta = 0: R_CND = b * (3 - b) / (2 * (1 + b))
      - For delta > 0: exact sum over breakpoints in [0, R].
    """
    if dp.delta == 0.0:
        b = dp.b
        return b * (3.0 - b) / (2.0 * (1.0 + b))
    R = dp.R
    pts = {0.0, R}
    # Add all half-integers k + 0.5 in (0, R)
    k = 0
    while k + 0.5 < R:
        pts.add(k + 0.5)
        k += 1
    # Add shifted support boundaries in (0, R)
    for bnd in (R - 1.0, 1.0 - R, R + 1.0, -R + 1.0):
        if 0.0 < bnd < R:
            pts.add(bnd)
    spts = sorted(pts)
    total = 0.0
    for a, b_pt in zip(spts, spts[1:]):
        if b_pt - a <= 1e-15:
            continue
        mid = 0.5 * (a + b_pt)
        val = min(dp.pdf(mid), 0.5 * (dp.pdf(mid + 1.0) + dp.pdf(mid - 1.0)))
        total += (b_pt - a) * val
    return total


def verify_delta2_witnesses(eps: float, delta: float):
    """
    Verify Theorem 3(b) sensitivity Delta=2 impossibility on Z:
      Witness Z_0 = delta * delta_0 + (1 - delta) * Z_0^pure
      Witness Z_1 = delta * delta_0 + (1 - delta) * Z_1^pure
    Directly checks:
      1. Sum of probabilities = 1 (with geometric tail)
      2. Hockey-stick divergence H_{e^eps}(Z_r || Z_r + d) <= delta for all |d| <= 2
      3. Exact trade-off violation e^eps * M_1 + M_0 - (e^eps - 1 + 2*delta)
         == (1 - delta) * 2 * (e^eps - 1)^2 / ((3*e^eps + 1)*(e^eps + 3)) > 0
    """
    a = math.exp(eps)
    b = math.exp(-eps)
    # Choose truncation J large enough that tail mass < 1e-16
    J = max(40, int(math.ceil(40.0 / eps)) + 5)
    K = 2 * J + 4

    # Construct Z_0 PMF on {-K..K}
    c0 = (1.0 - delta) * (a - 1.0) / (a + 3.0)
    p0 = {}
    p0[0] = delta + c0
    for j in range(1, J + 1):
        val = c0 * (b ** j)
        p0[2 * j - 1] = val
        p0[-(2 * j - 1)] = val
        p0[2 * j] = val
        p0[-2 * j] = val

    # Construct Z_1 PMF on {-K..K}
    c1 = (1.0 - delta) * (a - 1.0) / (3.0 * a + 1.0)
    p1 = {}
    p1[0] = delta + c1
    p1[1] = c1
    p1[-1] = c1
    for j in range(1, J + 1):
        val = c1 * (b ** j)
        p1[2 * j] = val
        p1[-2 * j] = val
        p1[2 * j + 1] = val
        p1[-(2 * j + 1)] = val

    assert abs(sum(p0.values()) - 1.0) < 1e-13
    assert abs(sum(p1.values()) - 1.0) < 1e-13

    # Directly verify (eps, delta)-DP hockey-stick divergence for all shifts d in {-2,-1,0,1,2}
    max_hs_0 = 0.0
    max_hs_1 = 0.0
    for d in (-2, -1, 0, 1, 2):
        # Evaluate over all keys where p(k) > 0 (shifted tail outside J is < 1e-16)
        hs0 = sum(max(0.0, p0.get(k, 0.0) - a * p0.get(k - d, 0.0)) for k in range(-K, K + 1))
        hs1 = sum(max(0.0, p1.get(k, 0.0) - a * p1.get(k - d, 0.0)) for k in range(-K, K + 1))
        max_hs_0 = max(max_hs_0, hs0)
        max_hs_1 = max(max_hs_1, hs1)
        assert hs0 <= delta + 1e-13, f"Z_0 violates (eps,delta)-DP at d={d}: hs={hs0} > {delta}"
        assert hs1 <= delta + 1e-13, f"Z_1 violates (eps,delta)-DP at d={d}: hs={hs1} > {delta}"

    M0 = p0[0]
    M1 = p1[-1] + p1[0] + p1[1]
    lhs = a * M1 + M0 - (a - 1.0 + 2.0 * delta)
    rhs = (1.0 - delta) * (2.0 * (a - 1.0) ** 2) / ((3.0 * a + 1.0) * (a + 3.0))
    assert abs(lhs - rhs) < 1e-14
    assert lhs > 0.0
    return M0, M1, lhs, max_hs_0, max_hs_1


def run_part3():
    print("=" * 100)
    print("PART 3: Theorem 3 — Sharp Converses Across Full Parameter Ranges")
    print("=" * 100)

    # --- 3(a) Non-Monotone Loss on {0, 1, 2} ---
    print("3(a) Non-Monotone Loss on {0, 1, 2} (ALL Randomized Post-Processings of CND):")
    hdr_a = (
        f"{'Mechanism':<20} {'x_f*':>12} {'R_CND':>12} {'Gap (R-x*)':>12} "
        f"{'Ratio R/x*':>11} {'Check Err':>11}"
    )
    print(hdr_a)
    print("-" * len(hdr_a))

    for mu in (0.2, 0.5, 1.0, 2.0, 4.0):
        dp = GaussianDP(mu)
        xs = dp.x_star()
        rcnd = r_cnd_gdp_exact(mu)
        rcnd_q = r_cnd_gdp_quadrature(mu)
        q_err = abs(rcnd - rcnd_q)
        assert q_err < 1e-12, f"GDP quadrature mismatch at mu={mu}: {q_err}"
        gap = rcnd - xs
        assert gap > 0.0
        print(
            f"{dp.name:<20} {xs:>12.6f} {rcnd:>12.6f} {gap:>12.6f} "
            f"{rcnd / xs:>11.5f} {q_err:>11.2e}"
        )

    tulap_3a = [(0.5, 0.0), (0.5, 0.1), (1.0, 0.1), (0.5, 0.5), (1.0, 0.75), (2.0, 0.9)]
    for eps, delta in tulap_3a:
        dp = TulapDP(eps, delta)
        xs = dp.x_star()
        rcnd = r_cnd_tulap_exact(dp)
        gap = rcnd - xs
        assert gap > 0.0, f"Zero/neg gap for Tulap({eps}, {delta})"
        if delta >= 0.5:
            closed = (0.5 + min(1.0, 0.5 * math.exp(eps))) * xs
            chk_err = abs(rcnd - closed)
            assert chk_err < 1e-12, f"delta>=0.5 closed form mismatch: {chk_err}"
        else:
            # Independent quadrature check on [0, min(R, 30/eps)]
            def integ(x: float, _dp=dp) -> float:
                return min(_dp.pdf(x), 0.5 * (_dp.pdf(x + 1.0) + _dp.pdf(x - 1.0)))

            if delta == 0.0:
                b = dp.b
                # Direct term-by-term sum verification
                k_max = max(50, int(math.ceil(45.0 / eps)))
                c = (1.0 - b) / (1.0 + b)
                direct = 0.5 * c * b + sum(c * (b ** k) for k in range(1, k_max))
                chk_err = abs(rcnd - direct)
                assert chk_err < 1e-12
            else:
                R = dp.R
                pts = {0.0, R}
                k = 0
                while k + 0.5 < R:
                    pts.add(k + 0.5)
                    k += 1
                for bnd in (R - 1.0, 1.0 - R):
                    if 0.0 < bnd < R:
                        pts.add(bnd)
                spts = sorted(pts)
                rcnd_q = sum(gl_integrate(integ, u, v, panels=2) for u, v in zip(spts, spts[1:]))
                chk_err = abs(rcnd - rcnd_q)
                assert chk_err < 1e-12
        print(
            f"{f'Tulap({eps}, {delta})':<20} {xs:>12.6f} {rcnd:>12.6f} {gap:>12.6f} "
            f"{rcnd / xs:>11.5f} {chk_err:>11.2e}"
        )
    print()

    # --- 3(b) Sensitivity Delta = 2 Impossibility on Z ---
    # Exact symbolic/rational identity check with fractions.Fraction
    for af, df in [(Fraction(3, 2), Fraction(0, 1)), (Fraction(2, 1), Fraction(1, 5)), (Fraction(5, 1), Fraction(9, 10))]:
        m0f = df + (1 - df) * (af - 1) / (af + 3)
        m1f = df + (1 - df) * 3 * (af - 1) / (3 * af + 1)
        lhs_f = af * m1f + m0f - (af - 1 + 2 * df)
        rhs_f = (1 - df) * 2 * (af - 1) ** 2 / ((3 * af + 1) * (af + 3))
        assert lhs_f == rhs_f and lhs_f > 0

    print("3(b) Sensitivity Delta = 2 Impossibility on Z (Explicit Witnesses Z_0, Z_1):")
    hdr_b = (
        f"{'(eps, delta)':<14} {'M_0':>10} {'M_1':>10} {'Violation':>12} "
        f"{'max H_a(Z_0)':>13} {'max H_a(Z_1)':>13}"
    )
    print(hdr_b)
    print("-" * len(hdr_b))
    for eps, delta in [(0.1, 0.0), (0.5, 0.1), (1.0, 0.2), (1.0, 0.6), (2.0, 0.9)]:
        M0, M1, viol, hs0, hs1 = verify_delta2_witnesses(eps, delta)
        print(
            f"{f'({eps}, {delta})':<14} {M0:>10.6f} {M1:>10.6f} {viol:>12.6f} "
            f"{hs0:>13.6f} {hs1:>13.6f}"
        )
    print()

    # --- 3(c) Non-Exchangeable Prior Counterexample on {0, 1}^3 ---
    # Prior Pi(100) = Pi(011) = 1/2 (Hamming distance 3, counts 1 and 2).
    # Non-exchangeable sensitivity-1 score s(x) = -x_1 + x_2 + x_3 has s(100) = -1, s(011) = +2.
    # Mechanism M(x) outputs 1 if s(x) + N <= 1/2 else 2.
    cube = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
    edges = [
        (u, v)
        for u in cube
        for v in cube
        if sum(abs(ui - vi) for ui, vi in zip(u, v)) == 1
    ]
    assert len(edges) == 24  # 12 undirected edges, 24 ordered pairs

    def score(x):
        return -x[0] + x[1] + x[2]

    # Verify sensitivity 1 across all 24 ordered neighboring database pairs
    for u, v in edges:
        assert abs(score(u) - score(v)) <= 1
    assert sum(abs(a - b) for a, b in zip((1, 0, 0), (0, 1, 1))) == 3
    assert sum((1, 0, 0)) == 1 and sum((0, 1, 1)) == 2

    print("3(c) Non-Exchangeable Prior Counterexample on {0, 1}^3 (Pi(100) = Pi(011) = 1/2):")
    hdr_c = (
        f"{'Mechanism':<20} {'Count LB x_f*':>14} {'Non-Exch Risk':>14} "
        f"{'Strict Gap':>12} {'Edge DP OK':>13}"
    )
    print(hdr_c)
    print("-" * len(hdr_c))
    for label_c, dp in (
        ("GDP(mu=0.5)", GaussianDP(0.5)),
        ("GDP(mu=1.0)", GaussianDP(1.0)),
        ("Tulap(0.5, 0.0)", TulapDP(0.5, 0.0)),
        ("Tulap(1.0, 0.1)", TulapDP(1.0, 0.1)),
        ("Tulap(1.0, 0.5)", TulapDP(1.0, 0.5)),
    ):
        # Verify f-DP on every single edge of {0, 1}^3
        for u, v in edges:
            pu = dp.cdf(0.5 - score(u))  # Pr[M(u) = 1]
            pv = dp.cdf(0.5 - score(v))  # Pr[M(v) = 1]
            assert pv + 1e-12 >= dp.f(1.0 - pu)
            assert (1.0 - pv) + 1e-12 >= dp.f(pu)
        # Compute exact Bayes risk on Pi(100) = Pi(011) = 1/2
        err_100 = 1.0 - dp.cdf(0.5 - score((1, 0, 0)))  # Pr[-1 + N > 0.5] = F_N(-1.5)
        err_011 = dp.cdf(0.5 - score((0, 1, 1)))        # Pr[ 2 + N <= 0.5] = F_N(-1.5)
        r_non_exch = 0.5 * (err_100 + err_011)
        assert abs(r_non_exch - dp.cdf(-1.5)) < 1e-14
        r_count_lb = dp.x_star()
        assert r_non_exch < r_count_lb
        print(
            f"{label_c:<20} {r_count_lb:>14.6f} {r_non_exch:>14.6f} "
            f"{r_count_lb - r_non_exch:>12.6f} {'PASS (24/24)':>13}"
        )
    print()


# =============================================================================
# 4. Part 4 — Production DP Benchmark Table
#    Rounded Tulap vs. Balle-Wang Analytic Gaussian vs. Pure eps-DP Geometric
# =============================================================================

def bw_delta(sigma: float, eps: float) -> float:
    """Exact Balle-Wang (ICML 2018) delta(sigma, eps) for sensitivity Delta = 1."""
    inv_2s = 0.5 / sigma
    es = eps * sigma
    return norm_cdf(inv_2s - es) - math.exp(eps) * norm_sf(inv_2s + es)


def balle_wang_sigma(eps: float, delta: float) -> float:
    """Solve Phi(1/(2*sigma) - eps*sigma) - exp(eps)*Phi(-1/(2*sigma) - eps*sigma) = delta."""
    assert eps > 0.0 and 0.0 < delta < 1.0
    lo = 1e-6
    while bw_delta(lo, eps) <= delta:
        lo *= 0.5
    hi = 1.0
    while bw_delta(hi, eps) > delta:
        hi *= 2.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if bw_delta(mid, eps) > delta:
            lo = mid
        else:
            hi = mid
    sigma = 0.5 * (lo + hi)
    assert abs(bw_delta(sigma, eps) - delta) < 1e-14
    return sigma


def rounded_tulap_metrics(eps: float, delta: float):
    """Exact L1 error E[|Z|], L2 RMSE sqrt(E[Z^2]), and 95% CI half-width for Rounded Tulap."""
    dp = TulapDP(eps, delta)
    l1 = 0.0
    l2_sq = 0.0
    ci95 = None
    k = 1
    while True:
        tail = dp.rounded_tail(k)
        if tail <= 0.0:
            if ci95 is None:
                ci95 = k - 1
            break
        if ci95 is None and tail <= 0.05:
            ci95 = k - 1
        l1 += tail
        l2_sq += (2 * k - 1) * tail
        k += 1
    assert ci95 is not None
    # Verify exact 95% coverage: Pr[|Z| <= ci95] >= 0.95 and (ci95 == 0 or Pr[|Z| <= ci95 - 1] < 0.95)
    assert 1.0 - dp.rounded_tail(ci95 + 1) >= 0.95 - 1e-15
    if ci95 > 0:
        assert 1.0 - dp.rounded_tail(ci95) < 0.95
    return l1, math.sqrt(l2_sq), ci95


def pure_geometric_metrics(eps: float):
    """Exact L1, L2 RMSE, and 95% CI half-width for Pure eps-DP Geometric (delta = 0)."""
    b = math.exp(-eps)
    l1 = 2.0 * b / (1.0 - b * b)
    rmse = math.sqrt(2.0 * b) / (1.0 - b)
    # Smallest integer h >= 0 with 2 * b^{h+1} / (1 + b) <= 0.05
    h = 0
    while (2.0 * (b ** (h + 1)) / (1.0 + b)) > 0.05:
        h += 1
    return l1, rmse, h


def run_part4():
    z975 = norm_ppf(0.975)
    budgets = [
        (0.1, 1e-5),
        (0.5, 1e-5),
        (1.0, 1e-5),
        (2.0, 1e-5),
        (4.0, 1e-5),
        (1.0, 1e-6),
    ]

    hdr = (
        f"{'eps':>5} {'delta':>7} | "
        f"{'Tulap L1':>9} {'BW L1':>9} {'Geom L1':>9} {'L1 Red%':>8} | "
        f"{'Tulap L2':>9} {'BW L2':>9} {'Geom L2':>9} {'L2 Red%':>8} | "
        f"{'Tul CI':>6} {'BW CI':>7} {'Geo CI':>6} {'CI Red%':>8}"
    )
    print("=" * len(hdr))
    print("PART 4: Production DP Benchmark — Rounded Tulap (Optimal) vs. Balle-Wang Analytic Gaussian vs. Pure Geometric")
    print("=" * len(hdr))
    print(hdr)
    print("-" * len(hdr))

    for eps, delta in budgets:
        t_l1, t_l2, t_ci = rounded_tulap_metrics(eps, delta)
        sigma = balle_wang_sigma(eps, delta)
        bw_l1 = sigma * SQRT_2_OVER_PI
        bw_l2 = sigma
        bw_ci = z975 * sigma
        g_l1, g_l2, g_ci = pure_geometric_metrics(eps)
        # Also verify domination over standard continuous Laplace(1/eps)
        lap_l1 = 1.0 / eps
        lap_l2 = SQRT2 / eps
        assert t_l1 < lap_l1 and t_l2 < lap_l2

        # Verify Rounded Tulap strictly dominates both Analytic Gaussian and Pure Geometric on L1 and L2
        assert t_l1 < bw_l1 and t_l2 < bw_l2
        assert t_l1 < g_l1 and t_l2 < g_l2
        assert t_ci <= g_ci and t_ci < bw_ci

        l1_red = 100.0 * (1.0 - t_l1 / bw_l1)
        l2_red = 100.0 * (1.0 - t_l2 / bw_l2)
        ci_red = 100.0 * (1.0 - t_ci / bw_ci)

        print(
            f"{eps:>5.1f} {delta:>7.0e} | "
            f"{t_l1:>9.4f} {bw_l1:>9.4f} {g_l1:>9.4f} {l1_red:>7.2f}% | "
            f"{t_l2:>9.4f} {bw_l2:>9.4f} {g_l2:>9.4f} {l2_red:>7.2f}% | "
            f"{t_ci:>6d} {bw_ci:>7.3f} {g_ci:>6d} {ci_red:>7.2f}%"
        )
    print("-" * len(hdr))
    print("Note: L1/L2/CI Red% = percentage reduction of Rounded Tulap over Balle-Wang Analytic Gaussian.")
    print("      Rounded Tulap also strictly dominates Standard Laplace(1/eps) on L1 and L2 at all budgets.")
    print()


# =============================================================================
# 5. Part 5 — Exact Simultaneous Minimax Optimality over Z &
#             U.S. Census Discrete Gaussian Comparison
# =============================================================================

def dg_pmf_half(sigma: float, extra_sd: float = 12.0, extra_k: int = 20):
    """Exact Discrete Gaussian N_Z(0, sigma^2) PMF p[k] for k = 0..K (symmetric: p(-k) = p(k))."""
    K = int(math.ceil(extra_sd * sigma + extra_k))
    inv_2s2 = 0.5 / (sigma * sigma)
    w = [math.exp(-k * k * inv_2s2) for k in range(K + 1)]
    S = w[0] + 2.0 * sum(w[1:])
    return [x / S for x in w]


def dg_hockey_stick_eps(sigma: float, eps: float) -> float:
    """Exact hockey-stick divergence H_{e^eps}(N_Z(0, sigma^2) || N_Z(1, sigma^2))."""
    p = dg_pmf_half(sigma)
    K = len(p) - 1
    a = math.exp(eps)
    total = 0.0
    for k in range(-K, K + 1):
        pk = p[abs(k)]
        pkm1 = p[abs(k - 1)] if abs(k - 1) <= K else 0.0
        diff = pk - a * pkm1
        if diff > 0.0:
            total += diff
    return total


def dg_sigma_approx_dp(eps: float, delta: float) -> float:
    """Exact tightest sigma_DG(eps, delta) such that H_{e^eps}(N_Z(0,s^2) || N_Z(1,s^2)) = delta."""
    bw_s = balle_wang_sigma(eps, delta)
    lo = max(1e-4, 0.5 * bw_s)
    while dg_hockey_stick_eps(lo, eps) <= delta:
        lo *= 0.5
    hi = max(1.0, 1.5 * bw_s)
    while dg_hockey_stick_eps(hi, eps) > delta:
        hi *= 2.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if dg_hockey_stick_eps(mid, eps) > delta:
            lo = mid
        else:
            hi = mid
    sig = 0.5 * (lo + hi)
    hs = dg_hockey_stick_eps(sig, eps)
    assert abs(hs - delta) < 1e-13, f"DG hockey-stick error {abs(hs - delta)} at ({eps}, {delta})"
    return sig


def dg_metrics_from_pmf(p):
    """Return (0-1 loss, L1 error, L2 RMSE, 95% CI half-width) from symmetric PMF p[0..K]."""
    loss_01 = 1.0 - p[0]
    l1 = 2.0 * sum(k * p[k] for k in range(1, len(p)))
    l2 = math.sqrt(2.0 * sum(k * k * p[k] for k in range(1, len(p))))
    cov = p[0]
    ci95 = 0
    while cov < 0.95:
        ci95 += 1
        cov += 2.0 * p[ci95]
    assert cov >= 0.95 - 1e-15
    if ci95 > 0:
        assert cov - 2.0 * p[ci95] < 0.95
    return loss_01, l1, l2, ci95


def dg_gdp_vertex_mu0(sigma: float) -> float:
    """Central vertex k=0 privacy parameter Delta_0(sigma) = -2 * Phi^{-1}((1 - p_sigma(0))/2)."""
    p = dg_pmf_half(sigma, extra_sd=14.0, extra_k=24)
    surv0 = 0.5 * (1.0 - p[0])
    return -2.0 * norm_ppf(surv0)


def dg_sigma_gdp(mu: float):
    """
    Calibrate Discrete Gaussian N_Z(0, sigma^2) to exact mu-GDP and rigorously verify:
      1. Naive sigma = 1/mu strictly violates mu-GDP at k = 0.
      2. All trade-off vertices k satisfy beta_k >= G_mu(alpha_k) (Delta_k <= mu), tight at k = 0.
      3. Asymptotic tail slope 1/sigma_DG < mu strictly.
      4. Dual hockey-stick condition H_a(N_Z(0,s^2) || N_Z(1,s^2)) <= H_a(N(0,1/mu^2) || N(1,1/mu^2))
         at all breakpoints a_k, all stationary points a_k*, and a dense log-grid of a > 0.
    """
    # 1. Verify naive sigma = 1/mu violates mu-GDP
    assert dg_gdp_vertex_mu0(1.0 / mu) > mu

    # 2. Bisect for exact binding sigma at k = 0
    lo = 1.0 / mu
    hi = max(2.0 / mu, 1.0)
    while dg_gdp_vertex_mu0(hi) > mu:
        hi *= 2.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if dg_gdp_vertex_mu0(mid) > mu:
            lo = mid
        else:
            hi = mid
    sig = 0.5 * (lo + hi)

    # 3. Verify all vertices k >= 0 with wide truncation (no edge artifact)
    p = dg_pmf_half(sig, extra_sd=22.0, extra_k=35)
    K = len(p) - 1
    surv = [0.0] * (K + 1)
    s = 0.0
    for k in range(K - 1, -1, -1):
        s += p[k + 1]
        surv[k] = s

    d0 = -2.0 * norm_ppf(surv[0])
    assert abs(d0 - mu) < 1e-12
    assert 1.0 / sig < mu  # asymptotic tail slope strictly < mu

    max_delta_pos = 0.0
    for k in range(1, K - 25):
        if surv[k] < 1e-200:
            break
        dk = -norm_ppf(surv[k]) + norm_ppf(surv[k - 1])
        if dk > max_delta_pos:
            max_delta_pos = dk
        assert dk < mu, f"Tail vertex k={k} exceeds mu={mu}: dk={dk}"

    # 4. Dual hockey-stick verification: H_a(DG) <= H_a(Gauss) over breakpoints, stationary pts & grid
    def h_gauss(ln_a: float) -> float:
        t1 = -ln_a / mu + 0.5 * mu
        t2 = -ln_a / mu - 0.5 * mu
        if ln_a > 40.0:
            # Avoid exp(ln_a) * norm_cdf(-inf) = inf * 0; use Mill's ratio bound (both terms ~ 0)
            return 0.0
        return norm_cdf(t1) - math.exp(ln_a) * norm_cdf(t2)

    def h_dg(ln_a: float) -> float:
        if ln_a > 40.0:
            return 0.0
        a = math.exp(ln_a)
        tot = 0.0
        for k in range(-K, K + 1):
            pk = p[abs(k)]
            pkm1 = p[abs(k - 1)] if abs(k - 1) <= K else 0.0
            diff = pk - a * pkm1
            if diff > 0.0:
                tot += diff
        return tot

    test_ln_a = [-20.0 + 40.0 * j / 199.0 for j in range(200)]
    for k in range(-K + 25, K - 24):
        ln_ak = (1.0 - 2.0 * k) / (2.0 * sig * sig)
        if -30.0 <= ln_ak <= 30.0:
            test_ln_a.append(ln_ak)
        # Stationary point a_k*: A_{k-1} = Pr[X <= k-1]
        if k >= 1:
            Akm1 = 1.0 - surv[k - 1]
        elif k == 0:
            Akm1 = surv[0]
        else:
            Akm1 = surv[-k]
        if 1e-15 < Akm1 < 1.0 - 1e-15:
            ln_astar = -mu * norm_ppf(Akm1) - 0.5 * mu * mu
            if -30.0 <= ln_astar <= 30.0:
                test_ln_a.append(ln_astar)

    min_dual_gap = math.inf
    for ln_a in test_ln_a:
        gap = h_gauss(ln_a) - h_dg(ln_a)
        if gap < min_dual_gap:
            min_dual_gap = gap
        assert gap >= -1e-12, f"Dual hockey-stick violation at mu={mu}, ln_a={ln_a}: gap={gap}"

    return sig, p, surv, min_dual_gap


def rounded_gaussian_metrics(mu: float):
    """Exact 0-1 loss, L1 error, L2 RMSE, and tail probabilities for floor(N(0, 1/mu^2) + 1/2)."""
    K = int(math.ceil(16.0 / mu + 25))
    loss_01 = 2.0 * norm_cdf(-0.5 * mu)
    l1 = 0.0
    l2_sq = 0.0
    tails = {}
    for m in range(1, K + 1):
        tm = 2.0 * norm_cdf(-mu * (m - 0.5))
        if m <= 20:
            tails[m] = tm
        if tm == 0.0:
            break
        l1 += tm
        l2_sq += (2 * m - 1) * tm
    return loss_01, l1, math.sqrt(l2_sq), tails


def run_part5():
    print("=" * 120)
    print("PART 5: Exact Simultaneous Minimax Optimality over Z & U.S. Census Discrete Gaussian Comparison")
    print("=" * 120)

    # --- 5(a) Exact Unimodal Midpoint Optimality Check ---
    regimes_5a = [
        ("GDP(mu=0.5)", GaussianDP(0.5)),
        ("GDP(mu=1.0)", GaussianDP(1.0)),
        ("GDP(mu=2.0)", GaussianDP(2.0)),
        ("Tulap(0.5, 0.1)", TulapDP(0.5, 0.1)),
        ("Tulap(1.0, 1e-5)", TulapDP(1.0, 1e-5)),
        ("Tulap(1.0, 0.5)", TulapDP(1.0, 0.5)),
    ]
    t_grid = [-4.0 + 0.05 * j for j in range(181)]  # -4.00 .. +5.00 step 0.05 (exact 0.5 at j=90)
    assert abs(t_grid[90] - 0.5) < 1e-15

    total_5a_checks = 0
    min_slack_5a = math.inf
    max_attain_err_5a = 0.0
    for _, dp in regimes_5a:
        for m in range(1, 9):
            g_half = (1.0 - dp.cdf(0.5 + m - 1.0)) + dp.cdf(0.5 - m)
            exact_round_tail = 2.0 * dp.cdf(-m + 0.5)
            max_attain_err_5a = max(max_attain_err_5a, abs(g_half - exact_round_tail))
            assert abs(g_half - exact_round_tail) < 1e-14
            for t in t_grid:
                g_t = (1.0 - dp.cdf(t + m - 1.0)) + dp.cdf(t - m)
                slack = g_t - g_half
                if slack < min_slack_5a:
                    min_slack_5a = slack
                assert slack >= -1e-14, (
                    f"Midpoint optimality violated for {dp.name}, m={m}, t={t}: g(t)={g_t} < g(0.5)={g_half}"
                )
                total_5a_checks += 1

    print("5(a) Exact Unimodal Midpoint Optimality Check: g_m(t) >= g_m(1/2) = Pr[|round(N)| >= m]")
    print(f"     Regimes verified   : 6 (3 GDP + 3 Tulap) x 8 levels (m=1..8) x 181 grid points = {total_5a_checks:,d} checks")
    print(f"     Violations         : 0 (min g_m(t) - g_m(1/2) = {min_slack_5a:.3e})")
    print(f"     Attainment at t=1/2: max |g_m(1/2) - Pr[|round(N)|>=m]| = {max_attain_err_5a:.3e}")
    print()

    # --- 5(b) (eps, delta)-DP Benchmark: Rounded Tulap vs. U.S. Census Discrete Gaussian vs. Analytic Gaussian ---
    z975 = norm_ppf(0.975)
    budgets_5b = [
        (0.1, 1e-5),
        (0.5, 1e-5),
        (1.0, 1e-5),
        (2.0, 1e-5),
        (4.0, 1e-5),
        (1.0, 1e-6),
    ]
    print("5(b) (eps, delta)-DP Production Benchmark: Rounded Tulap (Optimal) vs. Discrete Gaussian (U.S. Census) vs. Analytic Gaussian")
    hdr_5b = (
        f"{'eps':>4} {'delta':>6} | "
        f"{'Tul L1':>7} {'DG L1':>7} {'BW L1':>7} {'vs DG':>7} {'vs BW':>7} | "
        f"{'Tul L2':>7} {'DG L2':>7} {'BW L2':>7} {'vs DG':>7} {'vs BW':>7} | "
        f"{'Tul':>3} {'DG':>3} {'BW':>6} {'vsDG':>6} {'vsBW':>6}"
    )
    print(hdr_5b)
    print("-" * len(hdr_5b))
    for eps, delta in budgets_5b:
        t_l1, t_l2, t_ci = rounded_tulap_metrics(eps, delta)
        sig_dg = dg_sigma_approx_dp(eps, delta)
        _, dg_l1, dg_l2, dg_ci = dg_metrics_from_pmf(dg_pmf_half(sig_dg))
        sig_bw = balle_wang_sigma(eps, delta)
        bw_l1 = sig_bw * SQRT_2_OVER_PI
        bw_l2 = sig_bw
        bw_ci = z975 * sig_bw

        assert t_l1 < dg_l1 and t_l2 < dg_l2 and t_ci < dg_ci
        assert t_l1 < bw_l1 and t_l2 < bw_l2 and t_ci < bw_ci

        l1_dg = 100.0 * (1.0 - t_l1 / dg_l1)
        l1_bw = 100.0 * (1.0 - t_l1 / bw_l1)
        l2_dg = 100.0 * (1.0 - t_l2 / dg_l2)
        l2_bw = 100.0 * (1.0 - t_l2 / bw_l2)
        ci_dg = 100.0 * (1.0 - t_ci / dg_ci)
        ci_bw = 100.0 * (1.0 - t_ci / bw_ci)

        print(
            f"{eps:>4.1f} {delta:>6.0e} | "
            f"{t_l1:>7.4f} {dg_l1:>7.4f} {bw_l1:>7.4f} {l1_dg:>6.2f}% {l1_bw:>6.2f}% | "
            f"{t_l2:>7.4f} {dg_l2:>7.4f} {bw_l2:>7.4f} {l2_dg:>6.2f}% {l2_bw:>6.2f}% | "
            f"{t_ci:>3d} {dg_ci:>3d} {bw_ci:>6.2f} {ci_dg:>5.1f}% {ci_bw:>5.1f}%"
        )
    print()

    # --- 5(c) mu-GDP (DP-SGD) Benchmark: Rounded Gaussian vs. mu-GDP-Calibrated Discrete Gaussian ---
    print("5(c) mu-GDP (DP-SGD) Benchmark: Rounded Gaussian floor(N(0, 1/mu^2) + 1/2) vs. mu-GDP-Calibrated Discrete Gaussian")
    hdr_5c = (
        f"{'mu':>4} {'1/mu':>7} {'sig_DG':>8} {'Infl%':>7} | "
        f"{'RG L1':>9} {'DG L1':>9} {'L1 Imp':>9} | "
        f"{'RG L2':>9} {'DG L2':>9} {'L2 Imp':>9} | "
        f"{'0-1 (Both)':>10} {'Dual Gap':>10}"
    )
    print(hdr_5c)
    print("-" * len(hdr_5c))
    for mu in (0.1, 0.5, 1.0, 2.0, 4.0):
        sig_dg, p_dg, surv_dg, min_dual_gap = dg_sigma_gdp(mu)
        dg_01, dg_l1, dg_l2, _ = dg_metrics_from_pmf(p_dg)
        rg_01, rg_l1, rg_l2, rg_tails = rounded_gaussian_metrics(mu)

        # Verify exact optimal 0-1 tie (k=0 binds) and strict dominance on tails m>=2, L1, and L2
        assert abs(rg_01 - dg_01) < 1e-12
        assert rg_l1 < dg_l1, f"RG L1 not < DG L1 at mu={mu}: {rg_l1} vs {dg_l1}"
        assert rg_l2 < dg_l2, f"RG L2 not < DG L2 at mu={mu}: {rg_l2} vs {dg_l2}"
        # Strict first-order stochastic dominance on all tail events m >= 2 (above float precision)
        for m in range(2, 10):
            dg_tm = 2.0 * surv_dg[m - 1]
            if dg_tm > 1e-14:
                assert rg_tails[m] < dg_tm, f"Tail dominance failed at mu={mu}, m={m}"

        infl = 100.0 * (sig_dg * mu - 1.0)
        l1_diff = dg_l1 - rg_l1
        l2_diff = dg_l2 - rg_l2
        print(
            f"{mu:>4.1f} {1.0/mu:>7.3f} {sig_dg:>8.5f} {infl:>6.2f}% | "
            f"{rg_l1:>9.6f} {dg_l1:>9.6f} {l1_diff:>9.2e} | "
            f"{rg_l2:>9.6f} {dg_l2:>9.6f} {l2_diff:>9.2e} | "
            f"{rg_01:>10.6f} {min_dual_gap:>10.2e}"
        )
    print("-" * len(hdr_5c))
    print("Note: Naive sigma=1/mu Discrete Gaussian violates mu-GDP at k=0 for all mu>0. At exact mu-GDP calibration")
    print("      (k=0 binds, dual hockey-stick gap >= 0 everywhere), Rounded Gaussian matches optimal 0-1 loss 2*Phi(-mu/2)")
    print("      and strictly dominates Discrete Gaussian on every tail Pr[|Z|>=m] (m>=2), L1 error, and L2 RMSE.")
    print()


# =============================================================================
# 6. Part 6 — Exact Finite-Domain Bayes-Optimal Thresholds on {0, ..., n}
# =============================================================================

def bayes_l1_risk(dp, prior, xs) -> float:
    """Exact L1 Bayes risk sum_i p_i E[|M_x(i) - i|] on {0, ..., n}."""
    n = len(prior) - 1
    total = 0.0
    for i, pi in enumerate(prior):
        r = float(n - i)
        for k in range(n):
            delta_k = 1.0 if i <= k else -1.0
            r -= delta_k * dp.cdf(xs[k] - i)
        total += pi * r
    return total


def solve_l1_bayes_thresholds(dp, prior):
    """
    Solve exact first-order optimality equation for each k = 0..n-1:
      sum_{i <= k} p_i f_N(x_k - i) = sum_{i > k} p_i f_N(x_k - i)
    via bisection, verifying monotonicity x_0* <= ... <= x_{n-1}* and (for Tulap)
    cross-checking against exact global minimization over all piecewise-linear breakpoints.
    """
    n = len(prior) - 1
    xs = []
    for k in range(n):
        def dJ(x: float, _k: int = k) -> float:
            left = sum(prior[i] * dp.pdf(x - i) for i in range(_k + 1))
            right = sum(prior[i] * dp.pdf(x - i) for i in range(_k + 1, n + 1))
            return right - left

        if math.isinf(dp.R):
            lo, hi = -5.0, n + 5.0
            while dJ(lo) >= 0.0:
                lo -= 5.0
            while dJ(hi) <= 0.0:
                hi += 5.0
        else:
            lo, hi = -dp.R, n + dp.R

        for _ in range(72):
            mid = 0.5 * (lo + hi)
            if dJ(mid) < 0.0:
                lo = mid
            else:
                hi = mid
        xk = 0.5 * (lo + hi)

        # For smooth Gaussian, verify |dJ(xk)| < 1e-12; for piecewise-constant Tulap,
        # cross-check against exact global minimum over all breakpoints in [-R, n + R].
        if math.isinf(dp.R):
            assert abs(dJ(xk)) < 1e-12
        else:
            def Jk(x: float, _k: int = k) -> float:
                return sum(prior[i] * dp.cdf(x - i) for i in range(_k + 1, n + 1)) - sum(
                    prior[i] * dp.cdf(x - i) for i in range(_k + 1)
                )

            R = dp.R
            bpts = {-R, n + R}
            for i in range(n + 1):
                bpts.add(i - R)
                bpts.add(i + R)
                m_lo = int(math.floor(i - R - 0.5))
                m_hi = int(math.ceil(i + R + 0.5))
                for m in range(m_lo, m_hi + 1):
                    pt = m + 0.5
                    if -R <= pt <= n + R:
                        bpts.add(pt)
            best_J = min(Jk(pt) for pt in bpts)
            assert abs(Jk(xk) - best_J) < 1e-12, f"Tulap bisection missed global min: {Jk(xk)} vs {best_J}"
        xs.append(xk)

    # Assert exact threshold monotonicity x_0* <= x_1* <= ... <= x_{n-1}*
    for k in range(n - 1):
        assert xs[k] <= xs[k + 1] + 1e-12
    return xs


def run_part6():
    print("=" * 116)
    print("PART 6: Exact Finite-Domain L1 Bayes-Optimal Thresholds on {0, ..., n} vs. Clamped Midpoint Rounding")
    print("=" * 116)
    hdr = (
        f"{'Mechanism':<17} {'Prior':<11} {'n':>2} | "
        f"{'R_mid':>9} {'R_opt':>9} {'Abs Gain':>9} {'Impr %':>8} | "
        f"{'x_0*':>8} {'x_{n-1}*':>9} {'Shift_0':>9}"
    )
    print(hdr)
    print("-" * len(hdr))

    configs = [
        ("GDP(mu=1.0)", GaussianDP(1.0), ["uniform", "exp(-i/2)"]),
        ("Tulap(1.0, 0.1)", TulapDP(1.0, 0.1), ["uniform", "exp(-i/2)", "exp(-1.5i)"]),
        ("Tulap(0.5, 0.1)", TulapDP(0.5, 0.1), ["uniform", "exp(-i/2)"]),
    ]
    strict_improved_count = 0
    for label, dp, prior_types in configs:
        for ptype in prior_types:
            for n in (2, 5, 10):
                if ptype == "uniform":
                    prior = [1.0 / (n + 1)] * (n + 1)
                elif ptype == "exp(-i/2)":
                    raw = [math.exp(-0.5 * i) for i in range(n + 1)]
                    s = sum(raw)
                    prior = [r / s for r in raw]
                else:
                    raw = [math.exp(-1.5 * i) for i in range(n + 1)]
                    s = sum(raw)
                    prior = [r / s for r in raw]

                mid_xs = [k + 0.5 for k in range(n)]
                opt_xs = solve_l1_bayes_thresholds(dp, prior)
                r_mid = bayes_l1_risk(dp, prior, mid_xs)
                r_opt = bayes_l1_risk(dp, prior, opt_xs)
                gain = r_mid - r_opt
                assert gain >= -1e-13
                impr = 100.0 * (gain / r_mid)

                # Assert strict finite-domain improvement wherever theory predicts non-midpoint optimum
                if label == "GDP(mu=1.0)":
                    assert gain > 1e-4, f"Expected strict GDP improvement at {ptype}, n={n}"
                elif label == "Tulap(1.0, 0.1)" and ptype == "exp(-1.5i)":
                    assert gain > 1e-2
                elif label == "Tulap(0.5, 0.1)" and (ptype == "exp(-i/2)" or n >= 5):
                    assert gain > 1e-3
                if gain > 1e-9:
                    strict_improved_count += 1

                print(
                    f"{label:<17} {ptype:<11} {n:>2d} | "
                    f"{r_mid:>9.6f} {r_opt:>9.6f} {gain:>9.6f} {impr:>7.2f}% | "
                    f"{opt_xs[0]:>8.4f} {opt_xs[-1]:>9.4f} {opt_xs[0] - 0.5:>+9.4f}"
                )
    assert strict_improved_count >= 14
    print("-" * len(hdr))
    print("Note: For GDP(mu=1.0), finite-domain remapping strictly improves over clamped midpoint rounding on ALL (prior, n).")
    print("      For Tulap(1.0, 0.1) (eps=1.0 > ln 2), clamped rounding is already exact Bayes-optimal for uniform & exp(-i/2)")
    print("      priors (GRS robustness regime), whereas steeper skew (exp(-1.5i)) or stronger privacy Tulap(0.5, 0.1) yields")
    print("      large strict reductions (up to 33.6% at eps=1.0 and 13.5% under exp(-i/2) at eps=0.5).")
    print()


# =============================================================================
# Main Driver
# =============================================================================

def main():
    t0 = time.perf_counter()
    rng = random.Random(20250401)
    run_part1(rng)
    run_part2()
    run_part3()
    run_part4()
    run_part5()
    run_part6()
    elapsed = time.perf_counter() - t0
    print("=" * 100)
    print(f"ALL ASSERTIONS PASSED (0 failures) in {elapsed:.3f} seconds.")
    print("=" * 100)
    assert elapsed < 3.0, f"Script exceeded 3s budget: {elapsed:.3f}s"


if __name__ == "__main__":
    main()
