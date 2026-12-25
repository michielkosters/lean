#!/usr/bin/env python3
"""
Deterministic, zero-external-dependency verification and computation script for:
  *Global Uniqueness and Integral Rigidity of the Barreto--Naehrig
   Pairing-Friendly Family* (barreto_naehrig_uniqueness)

Verifies every algebraic, number-theoretic, local-obstruction, and cryptographic
claim across Parts I, II, and III using exact Python 3 stdlib + fractions.Fraction
arithmetic, and prints publication-ready tables.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple


# =============================================================================
# 0. Exact Algebraic & Number-Theoretic Primitives (stdlib + Fraction only)
# =============================================================================

ASSERTION_COUNT = 0


def check(cond: bool, msg: str = "") -> None:
    """Counted assertion so we report the exact number of verified checks."""
    global ASSERTION_COUNT
    if not cond:
        raise AssertionError(f"Verification failed: {msg}")
    ASSERTION_COUNT += 1


class QF:
    """Exact element re + im * sqrt(-D0) of the imaginary quadratic field Q(sqrt(-D0))."""

    __slots__ = ("re", "im", "D0")

    def __init__(self, re: Fraction | int, im: Fraction | int, D0: int) -> None:
        self.re = Fraction(re)
        self.im = Fraction(im)
        self.D0 = D0

    def _same(self, other: "QF") -> None:
        if self.D0 != other.D0:
            raise ValueError(f"Mismatched fields Q(sqrt(-{self.D0})) vs Q(sqrt(-{other.D0}))")

    def __add__(self, other: "QF") -> "QF":
        self._same(other)
        return QF(self.re + other.re, self.im + other.im, self.D0)

    def __sub__(self, other: "QF") -> "QF":
        self._same(other)
        return QF(self.re - other.re, self.im - other.im, self.D0)

    def __neg__(self) -> "QF":
        return QF(-self.re, -self.im, self.D0)

    def __mul__(self, other: "QF") -> "QF":
        self._same(other)
        return QF(
            self.re * other.re - self.D0 * self.im * other.im,
            self.re * other.im + self.im * other.re,
            self.D0,
        )

    def scale(self, c: Fraction | int) -> "QF":
        c = Fraction(c)
        return QF(self.re * c, self.im * c, self.D0)

    def conj(self) -> "QF":
        return QF(self.re, -self.im, self.D0)

    def norm(self) -> Fraction:
        return self.re * self.re + self.D0 * self.im * self.im

    def __truediv__(self, other: "QF") -> "QF":
        self._same(other)
        n = other.norm()
        if n == 0:
            raise ZeroDivisionError("Division by zero in Q(sqrt(-D0))")
        p = self * other.conj()
        return QF(p.re / n, p.im / n, self.D0)

    def __pow__(self, e: int) -> "QF":
        if e < 0:
            return (QF(1, 0, self.D0) / self) ** (-e)
        res = QF(1, 0, self.D0)
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QF):
            return False
        return self.D0 == other.D0 and self.re == other.re and self.im == other.im

    def fmt(self) -> str:
        s = "i" if self.D0 == 1 else f"√-{self.D0}"
        if self.im == 0:
            return fmt_frac(self.re)
        if self.re == 0:
            if self.im == 1:
                return s
            if self.im == -1:
                return f"-{s}"
            return f"{fmt_frac(self.im)}{s}"
        sign = "+" if self.im > 0 else "-"
        aim = abs(self.im)
        im_str = s if aim == 1 else f"{fmt_frac(aim)}{s}"
        return f"{fmt_frac(self.re)} {sign} {im_str}"


def fmt_frac(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


# Univariate polynomials over Q represented as ascending lists [c_0, c_1, ..., c_d]
Poly = List[Fraction]


def poly_trim(p: Sequence[Fraction | int]) -> Poly:
    res = [Fraction(c) for c in p]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res or [Fraction(0)]


def poly_deg(p: Poly) -> int:
    p = poly_trim(p)
    if len(p) == 1 and p[0] == 0:
        return -1
    return len(p) - 1


def poly_add(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)]
    return poly_trim(res)


def poly_sub(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)]
    return poly_trim(res)


def poly_scale(a: Poly, s: Fraction | int) -> Poly:
    s = Fraction(s)
    return poly_trim([c * s for c in a])


def poly_mul(a: Poly, b: Poly) -> Poly:
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            res[i + j] += x * y
    return poly_trim(res)


def poly_divmod(a: Poly, b: Poly) -> Tuple[Poly, Poly]:
    a = poly_trim(a)
    b = poly_trim(b)
    if poly_deg(b) < 0:
        raise ZeroDivisionError("Polynomial division by zero")
    if len(a) < len(b):
        return [Fraction(0)], a
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    lb = b[-1]
    for i in range(len(a) - len(b), -1, -1):
        c = a[i + len(b) - 1] / lb
        q[i] = c
        if c != 0:
            for j in range(len(b)):
                a[i + j] -= c * b[j]
    return poly_trim(q), poly_trim(a)


def poly_monic(a: Poly) -> Poly:
    a = poly_trim(a)
    if poly_deg(a) < 0:
        return a
    return poly_scale(a, Fraction(1) / a[-1])


def poly_deriv(a: Poly) -> Poly:
    if len(a) <= 1:
        return [Fraction(0)]
    return poly_trim([a[i] * i for i in range(1, len(a))])


def poly_gcd(a: Poly, b: Poly) -> Poly:
    a, b = poly_trim(a), poly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod(a, b)
        a, b = b, r
    return poly_monic(a)


def poly_compose(p: Poly, g: Poly) -> Poly:
    res = [Fraction(0)]
    pw = [Fraction(1)]
    for c in p:
        if c != 0:
            res = poly_add(res, poly_scale(pw, c))
        pw = poly_mul(pw, g)
    return poly_trim(res)


def poly_eval(p: Poly, x: Fraction) -> Fraction:
    s = Fraction(0)
    for c in reversed(p):
        s = s * x + c
    return s


def poly_eval_qf(p: Poly, z: QF) -> QF:
    s = QF(0, 0, z.D0)
    for c in reversed(p):
        s = s * z + QF(c, 0, z.D0)
    return s


def qf_poly_mul(a: Sequence[QF], b: Sequence[QF]) -> List[QF]:
    D0 = a[0].D0
    res = [QF(0, 0, D0) for _ in range(len(a) + len(b) - 1)]
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = res[i + j] + x * y
    return res


def poly_fmt(p: Poly, var: str = "x") -> str:
    p = poly_trim(p)
    terms: List[str] = []
    for deg in range(len(p) - 1, -1, -1):
        c = p[deg]
        if c == 0:
            continue
        sign = "-" if c < 0 else "+"
        ac = abs(c)
        if deg == 0:
            body = fmt_frac(ac)
        elif deg == 1:
            if ac == 1:
                body = var
            elif ac.denominator == 1:
                body = f"{ac.numerator}{var}"
            else:
                body = f"({fmt_frac(ac)}){var}"
        else:
            if ac == 1:
                body = f"{var}^{deg}"
            elif ac.denominator == 1:
                body = f"{ac.numerator}{var}^{deg}"
            else:
                body = f"({fmt_frac(ac)}){var}^{deg}"
        if not terms:
            terms.append(f"-{body}" if sign == "-" else body)
        else:
            terms.append(f" {sign} {body}")
    return "".join(terms) if terms else "0"


def cyclotomic_poly(k: int) -> Poly:
    """Compute the k-th cyclotomic polynomial Phi_k(z) exactly in Q[z]."""
    # z^k - 1
    num = [Fraction(-1)] + [Fraction(0)] * (k - 1) + [Fraction(1)]
    for d in range(1, k):
        if k % d == 0:
            num, rem = poly_divmod(num, cyclotomic_poly(d))
            check(rem == [Fraction(0)], f"Phi_{d} must divide z^{k} - 1")
    return poly_trim(num)


def int_divisors(n: int) -> List[int]:
    """Return all positive and negative integer divisors of nonzero n."""
    n = abs(n)
    divs: List[int] = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            divs.append(d)
            divs.append(-d)
            if d * d != n:
                divs.append(n // d)
                divs.append(-(n // d))
        d += 1
    return divs


def is_irreducible_quartic(f: Poly) -> bool:
    """
    Exact irreducibility proof over Q[x] for a degree-4 polynomial f in Q[x].
    Scales x = y / N so F(y) = N^4 * monic(f)(y/N) is monic in Z[y], then by
    Gauss's lemma checks:
      (1) no integer root (linear factor), and
      (2) no factorization into two monic quadratics in Z[y].
    """
    m = poly_monic(f)
    if poly_deg(m) != 4:
        return False
    # Choose N = lcm of denominators of c_3, c_2, c_1, c_0
    N = 1
    for c in m[:4]:
        N = math.lcm(N, c.denominator)
    A = int(m[3] * N)
    B = int(m[2] * (N ** 2))
    C = int(m[1] * (N ** 3))
    D = int(m[0] * (N ** 4))
    if D == 0:
        return False
    # (1) Linear factor check: integer root r | D
    for r in int_divisors(D):
        if (((r + A) * r + B) * r + C) * r + D == 0:
            return False
    # (2) Quadratic factorization check: (y^2 + a y + b)(y^2 + c y + d)
    #     b*d = D, a + c = A, a*c + b + d = B, a*d + b*c = C
    for b in int_divisors(D):
        d = D // b
        if b < d:
            continue  # symmetry (b, d) <-> (d, b)
        if b != d:
            num = C - A * b
            den = d - b
            if num % den != 0:
                continue
            a = num // den
            c = A - a
            if a * c + b + d == B and a * d + b * c == C:
                return False
        else:
            if C != A * b:
                continue
            # a(A - a) = B - 2b  <=>  a^2 - A*a + (B - 2b) = 0
            disc = A * A - 4 * (B - 2 * b)
            if disc >= 0:
                s = math.isqrt(disc)
                if s * s == disc and (A + s) % 2 == 0:
                    return False
    return True


def euler_phi(n: int) -> int:
    res = n
    p = 2
    m = n
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            res -= res // p
        p += 1
    if m > 1:
        res -= res // m
    return res


def is_squarefree(n: int) -> bool:
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def v_p_int(n: int, p: int) -> int:
    if n == 0:
        raise ValueError("v_p(0) is infinite")
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def v_p_frac(x: Fraction, p: int) -> int:
    if x == 0:
        raise ValueError("v_p(0) is infinite")
    return v_p_int(x.numerator, p) - v_p_int(x.denominator, p)


def prime_factors(n: int) -> List[int]:
    n = abs(n)
    res: List[int] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            res.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        res.append(n)
    return res


def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin with the first 25 prime bases (exact for all n < 3.31e24,
    and cryptographically decisive for 254..638-bit primes)."""
    if n < 2:
        return False
    bases = (
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
        41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    )
    for p in bases:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def print_header(title: str) -> None:
    bar = "=" * 86
    print(f"\n{bar}\n{title}\n{bar}")


# =============================================================================
# 1. PART I: All-Degree Impossibility for (k, D0) in {(3,3), (4,1), (6,3)}
# =============================================================================

def verify_part_i() -> None:
    print_header("PART I: ALL-DEGREE IMPOSSIBILITY FOR (k, D0) in {(3,3), (4,1), (6,3)}")
    print("Verifying all 12 combinations of (k, D0, eps, delta) in exact Q(sqrt(-D0)) arithmetic.")
    print("Here t(alpha) = 1 + zeta, Y(alpha) = delta * (zeta - 1) / sqrt(-D0),")
    print("det_Q(1+zeta, Y) = Re_F(1+zeta)*Im_F(Y) - Im_F(1+zeta)*Re_F(Y), c = Y / (1+zeta).\n")

    header = (
        f"{'k':>2} | {'D0':>2} | {'eps':>3} | {'del':>3} | {'zeta':>13} | "
        f"{'t(a)=1+zeta':>13} | {'Y(alpha)':>14} | {'det_Q':>5} | {'c=Y/t':>5} | {'q(x)':>10}"
    )
    print(header)
    print("-" * len(header))

    cases = [
        (3, 3, lambda eps: QF(Fraction(-1, 2), Fraction(eps, 2), 3)),
        (4, 1, lambda eps: QF(0, eps, 1)),
        (6, 3, lambda eps: QF(Fraction(1, 2), Fraction(eps, 2), 3)),
    ]

    total = 0
    for k, D0, zeta_fn in cases:
        phi_k = cyclotomic_poly(k)
        sqrt_mD0 = QF(0, 1, D0)
        one = QF(1, 0, D0)
        for eps in (+1, -1):
            zeta = zeta_fn(eps)
            # Check zeta is a primitive k-th root of unity
            check(poly_eval_qf(phi_k, zeta) == QF(0, 0, D0), f"Phi_{k}(zeta) != 0")
            check(zeta ** k == one, f"zeta^{k} != 1")
            for d in range(1, k):
                if k % d == 0:
                    check(zeta ** d != one, f"zeta^{d} == 1 for proper divisor {d} | {k}")
            t_alpha = one + zeta
            for delta in (+1, -1):
                total += 1
                Y_alpha = ((zeta - one) / sqrt_mD0).scale(delta)
                # Verify CM norm equation: (1+zeta)^2 + D0 * Y(alpha)^2 = 4*zeta
                lhs = t_alpha * t_alpha + (Y_alpha * Y_alpha).scale(D0)
                rhs = zeta.scale(4)
                check(lhs == rhs, f"CM norm identity failed for ({k},{D0},{eps},{delta})")
                # Verify Im_F(1+zeta) != 0 and Im_F(Y(alpha)) != 0
                check(t_alpha.im != 0, f"Im_F(1+zeta) == 0 for ({k},{D0},{eps},{delta})")
                check(Y_alpha.im != 0, f"Im_F(Y(alpha)) == 0 for ({k},{D0},{eps},{delta})")
                # Verify det_Q(1+zeta, Y(alpha)) = 0 identically
                det_q = t_alpha.re * Y_alpha.im - t_alpha.im * Y_alpha.re
                check(det_q == 0, f"det_Q != 0 for ({k},{D0},{eps},{delta}): {det_q}")
                # Rational proportionality c = Y(alpha) / t(alpha) in Q*
                c = Y_alpha.im / t_alpha.im
                check(Y_alpha == t_alpha.scale(c), f"Y(alpha) != c*(1+zeta)")
                # Resulting forced q(x) = ((1 + D0*c^2)/4) * t(x)^2 whenever rho < 2
                lam = (Fraction(1) + D0 * c * c) / 4
                expected_lam = {3: Fraction(1), 4: Fraction(1, 2), 6: Fraction(1, 3)}[k]
                check(lam == expected_lam, f"Unexpected lambda={lam} for k={k}")
                q_str = "t(x)^2" if lam == 1 else f"({fmt_frac(lam)})t(x)^2"
                print(
                    f"{k:2d} | {D0:2d} | {eps:+3d} | {delta:+3d} | {zeta.fmt():>13} | "
                    f"{t_alpha.fmt():>13} | {Y_alpha.fmt():>14} | {fmt_frac(det_q):>5} | "
                    f"{fmt_frac(c):>5} | {q_str:>10}"
                )

    check(total == 12, "Must verify all 12 combinations in Part I")
    print(f"\n[OK] All {total}/12 Part I cases verified: det_Q = 0 identically => Y = c*t, q = lam*t^2 (all deg >= 1, rho < 2).")


# =============================================================================
# 2. PART II: Complete Classification of deg r <= 4 Rational rho = 1 Families
# =============================================================================

def verify_part_ii_totient_and_k8() -> None:
    print_header("PART II.A: TOTIENT FILTER (phi(k) | 4) & k = 8 QUADRATIC OBSTRUCTION")

    # 1. Verify phi(k) | 4 <=> k in {1, 2, 3, 4, 5, 6, 8, 10, 12} for 1 <= k <= 100
    expected_k = [1, 2, 3, 4, 5, 6, 8, 10, 12]
    found_k = [k for k in range(1, 101) if 4 % euler_phi(k) == 0]
    check(found_k == expected_k, f"phi(k) | 4 mismatch: {found_k} != {expected_k}")
    print(f"Verified for 1 <= k <= 100: phi(k) | 4  <=>  k in {found_k}")

    # Verify k in {5, 10} has unique quadratic subfield Q(sqrt(5)) (totally real)
    # Using Gauss period eta = z + z^4 mod Phi_5(z) = z^4 + z^3 + z^2 + z + 1:
    # eta^2 + eta - 1 = (z^2 + 2z^5 + z^8) + (z + z^4) - 1 = 0 mod Phi_5(z)
    phi5 = cyclotomic_poly(5)
    check(phi5 == [Fraction(1)] * 5, "Phi_5 mismatch")
    eta = [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(1)]  # z + z^4
    eta_eq = poly_sub(poly_add(poly_mul(eta, eta), eta), [Fraction(1)])
    _, rem5 = poly_divmod(eta_eq, phi5)
    check(rem5 == [Fraction(0)], "eta^2 + eta - 1 != 0 mod Phi_5")
    disc_q5 = 1 - 4 * (-1)  # = 5 > 0
    check(disc_q5 == 5 and disc_q5 > 0, "Unique quadratic subfield of Q(zeta_5) is Q(sqrt(5)) > 0")
    print("Verified k in {5, 10}: Q(zeta_5) = Q(zeta_10) has unique quadratic subfield Q(sqrt(5)) (real) => [Q(zeta_k, sqrt(-D0)):Q] = 8 > 4.")

    # 2. Verify k = 8, D0 in {1, 2}: Delta/4 = N_{F/Q}(P(1)) = Phi_8(1) = 2 (non-square in Q)
    phi8 = cyclotomic_poly(8)
    check(phi8 == [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(1)], "Phi_8 != z^4 + 1")
    phi8_at_1 = poly_eval(phi8, Fraction(1))
    check(phi8_at_1 == 2, f"Phi_8(1) = {phi8_at_1} != 2")

    print("\nk = 8 Factorization of Phi_8(z) = z^4 + 1 = P(z) * P_bar(z) over F = Q(sqrt(-D0)):")
    k8_hdr = f"{'D0':>2} | {'P(z) in F[z]':>24} | {'P(1)':>10} | {'N_{F/Q}(P(1))':>13} | {'Delta/4':>7} | {'Rational sq?':>12}"
    print(k8_hdr)
    print("-" * len(k8_hdr))

    k8_cases = [
        (1, [QF(0, -1, 1), QF(0, 0, 1), QF(1, 0, 1)], "z^2 - i"),
        (2, [QF(-1, 0, 2), QF(0, -1, 2), QF(1, 0, 2)], "z^2 - sqrt(-2)z - 1"),
    ]
    for D0, P_coeffs, P_str in k8_cases:
        P_bar = [c.conj() for c in P_coeffs]
        prod = qf_poly_mul(P_coeffs, P_bar)
        check(len(prod) == 5, "Degree of P*P_bar must be 4")
        for i in range(5):
            check(prod[i].im == 0 and prod[i].re == phi8[i], f"P*P_bar != Phi_8 at deg {i}")
        P1 = P_coeffs[0] + P_coeffs[1] + P_coeffs[2]
        norm_P1 = P1.norm()
        # Equation Im_F((u + v*sqrt(-D0))^2 * P(1)) = 0
        # = P1.im * u^2 + (2 * P1.re) * u*v + (-D0 * P1.im) * v^2 = 0
        # Discriminant Delta = (2*P1.re)^2 - 4*(P1.im)*(-D0*P1.im) = 4*(P1.re^2 + D0*P1.im^2) = 4*N(P(1))
        a_q = P1.im
        b_q = Fraction(2) * P1.re
        c_q = Fraction(-D0) * P1.im
        disc_quarter = (b_q * b_q - 4 * a_q * c_q) / 4
        check(norm_P1 == phi8_at_1 == 2, f"N(P(1)) != 2 for D0={D0}")
        check(disc_quarter == norm_P1 == 2, f"Delta/4 != 2 for D0={D0}")
        check(v_p_frac(disc_quarter, 2) % 2 == 1, "2 must have odd 2-adic valuation (not a rational square)")
        print(f"{D0:2d} | {P_str:>24} | {P1.fmt():>10} | {fmt_frac(norm_P1):>13} | {fmt_frac(disc_quarter):>7} | {'NO (v_2=1)':>12}")

    print("\n[OK] k = 8 ruled out for both D0 in {1, 2}: Delta/4 = N_{F/Q}(P(1)) = Phi_8(1) = 2 not in (Q*)^2.")


def verify_part_ii_k346() -> List[Dict[str, object]]:
    print_header("PART II.B: BIQUADRATIC FAMILIES k in {3, 4, 6}, sqrt(-D0) not in Q(zeta_k)")
    print("t(Z) = m_k*D0*Z^2 + 1,  Y(Z) = m_k*Z,  q(Z) = ((m_k*D0*Z^2 + 1)^2 + m_k^2*D0*Z^2)/4")
    print("Testing ALL squarefree 1 <= D0 <= 30 with sqrt(-D0) not in Q(zeta_k) and coprime |a|, b <= 40.\n")

    mk_map = {3: 3, 4: 2, 6: 1}
    excluded_D0 = {3: 3, 4: 1, 6: 3}

    # Precompute coprime pairs (a, b) with |a| <= 40, 1 <= b <= 40
    coprime_40 = [
        (a, b)
        for b in range(1, 41)
        for a in range(-40, 41)
        if math.gcd(abs(a), b) == 1
    ]
    squarefree_30 = [d for d in range(1, 31) if is_squarefree(d)]

    summary_rows: List[Dict[str, object]] = []
    hdr = (
        f"{'k':>2} | {'m_k':>3} | {'Valid D0<=30':>12} | {'Pairs/D0':>8} | "
        f"{'All r irred':>11} | {'All q sqfree':>12} | {'max v_2(q)':>10} | {'2-adic obs.':>12}"
    )
    print(hdr)
    print("-" * len(hdr))

    for k in (3, 4, 6):
        mk = mk_map[k]
        phi_k = cyclotomic_poly(k)
        valid_D0s = [d for d in squarefree_30 if d != excluded_D0[k]]
        max_v2 = -999
        for D0 in valid_D0s:
            t_poly = poly_trim([1, 0, mk * D0])
            Y_poly = poly_trim([0, mk])
            q_poly = poly_scale(
                poly_add(poly_mul(t_poly, t_poly), poly_scale(poly_mul(Y_poly, Y_poly), D0)),
                Fraction(1, 4),
            )
            t_minus_1 = poly_sub(t_poly, [Fraction(1)])
            phi_comp = poly_compose(phi_k, t_minus_1)
            r_poly = poly_monic(phi_comp)

            # Algebraic assertions
            check(poly_deg(r_poly) == 4, f"deg(r) != 4 for k={k}, D0={D0}")
            check(poly_deg(q_poly) == 4, f"deg(q) != 4 for k={k}, D0={D0}")
            # 4q = t^2 + D0*Y^2
            check(
                poly_scale(q_poly, 4) == poly_add(poly_mul(t_poly, t_poly), poly_scale(poly_mul(Y_poly, Y_poly), D0)),
                f"CM equation failed for k={k}, D0={D0}",
            )
            # r | Phi_k(t - 1)
            _, rem_phi = poly_divmod(phi_comp, r_poly)
            check(rem_phi == [Fraction(0)], f"r does not divide Phi_{k}(t-1) for D0={D0}")
            # r | (q + 1 - t)
            n_poly = poly_sub(poly_add(q_poly, [Fraction(1)]), t_poly)
            _, rem_n = poly_divmod(n_poly, r_poly)
            check(rem_n == [Fraction(0)], f"r does not divide q+1-t for k={k}, D0={D0}")
            # r irreducible over Q
            check(is_irreducible_quartic(r_poly), f"r reducible for k={k}, D0={D0}")
            # q is squarefree (hence not a constant multiple of a square)
            check(poly_gcd(q_poly, poly_deriv(q_poly)) == [Fraction(1)], f"q not squarefree for k={k}, D0={D0}")

            # 2-adic obstruction across all coprime |a|, b <= 40:
            # q(a/b) = ((mk*D0*a^2 + b^2)^2 + mk^2*D0*a^2*b^2) / (4 * b^4)
            mk_D0 = mk * D0
            mk2_D0 = mk * mk * D0
            for a, b in coprime_40:
                a2 = a * a
                b2 = b * b
                s = mk_D0 * a2 + b2
                num = s * s + mk2_D0 * a2 * b2
                den = 4 * b2 * b2
                v2 = v_p_int(num, 2) - v_p_int(den, 2)
                if v2 > max_v2:
                    max_v2 = v2
                check(v2 <= -1, f"2-adic obstruction failed: k={k}, D0={D0}, a={a}, b={b}, v2={v2}")
            # Cross-check exact Fraction evaluation on boundary sample
            for a, b in ((-3, 2), (-1, 1), (0, 1), (1, 1), (1, 2), (3, 4), (7, 8)):
                val = poly_eval(q_poly, Fraction(a, b))
                check(v_p_frac(val, 2) <= -1, f"Fraction v_2 check failed for k={k}, D0={D0}, {a}/{b}")

        print(
            f"{k:2d} | {mk:3d} | {len(valid_D0s):12d} | {len(coprime_40):8d} | "
            f"{'YES (exact)':>11} | {'YES (gcd=1)':>12} | {max_v2:10d} | {'v_2 <= -1':>12}"
        )
        summary_rows.append(
            {
                "family": f"k={k}, D0 sqfree != {excluded_D0[k]}",
                "k": k,
                "D0": f"sqfree != {excluded_D0[k]}",
                "q_str": f"((({mk}D0 Z^2 + 1)^2 + {mk*mk}D0 Z^2)/4)",
                "obstruction": f"2-adic (max v_2 = {max_v2} <= -1)",
                "survives": "NO",
            }
        )

    total_instances = sum(len([d for d in squarefree_30 if d != excluded_D0[k]]) for k in (3, 4, 6))
    print(
        f"\n[OK] Verified all {total_instances} squarefree (k, D0) instances (D0 <= 30) across "
        f"{len(coprime_40)} coprime pairs each ({total_instances * len(coprime_40):,} evaluations): v_2(q(a/b)) <= -1 always."
    )
    return summary_rows


def derive_k12_branch(D0: int, s: QF, p: QF, cprime: QF) -> Dict[str, object]:
    """
    Derive (M(X), lambda, t(X), Y(X), q(X), r(X)) directly from the quadratic factor
    P(z) = z^2 + s*z + p of Phi_12(z) over F = Q(sqrt(-D0)) and the branch parameter c'.
    """
    one = QF(1, 0, D0)
    two = QF(2, 0, D0)
    P_coeffs = [p, s, one]
    P_bar = [c.conj() for c in P_coeffs]
    # Verify P * P_bar = Phi_12
    phi12 = cyclotomic_poly(12)
    prod = qf_poly_mul(P_coeffs, P_bar)
    for i in range(5):
        check(prod[i].im == 0 and prod[i].re == phi12[i], f"P*P_bar != Phi_12 for D0={D0}")

    P1 = one + s + p
    check(P1.norm() == 1, f"N(P(1)) != Phi_12(1) = 1 for D0={D0}")

    # M(X) = X^2 + B*X + C with B = c'*(2+s), C = c'^2 * P(1) in Q*
    B = cprime * (two + s)
    C = cprime * cprime * P1
    check(C.im == 0 and C.re != 0, f"C = c'^2 * P(1) not in Q* : {C.fmt()}")
    check(B.im != 0, f"B must lie outside Q: {B.fmt()}")

    # lambda = 2 / (c' * (B_bar - B)), g(X) = lambda * M_bar(X) + 2 = t(X) + sqrt(-D0)*Y(X)
    lam = two / (cprime * (B.conj() - B))
    g0 = lam * C.conj() + two
    g1 = lam * B.conj()
    g2 = lam

    t_poly = poly_trim([g0.re, g1.re, g2.re])
    Y_poly = poly_trim([g0.im, g1.im, g2.im])
    q_poly = poly_scale(
        poly_add(poly_mul(t_poly, t_poly), poly_scale(poly_mul(Y_poly, Y_poly), D0)),
        Fraction(1, 4),
    )

    # r(X) = M(X) * M_bar(X) (monic degree 4 in Q[X])
    M_coeffs = [C, B, one]
    M_bar = [c.conj() for c in M_coeffs]
    r_qf = qf_poly_mul(M_coeffs, M_bar)
    for c in r_qf:
        check(c.im == 0, f"r(X) has non-zero imaginary part: {c.fmt()}")
    r_poly = poly_trim([c.re for c in r_qf])

    # Verify all pairing-friendly family axioms in Q[X]
    check(poly_deg(r_poly) == 4 and poly_deg(q_poly) == 4, "deg(r) and deg(q) must be 4")
    check(
        poly_scale(q_poly, 4) == poly_add(poly_mul(t_poly, t_poly), poly_scale(poly_mul(Y_poly, Y_poly), D0)),
        "4q != t^2 + D0*Y^2",
    )
    n_poly = poly_sub(poly_add(q_poly, [Fraction(1)]), t_poly)
    q_div_r, rem_n = poly_divmod(n_poly, r_poly)
    check(rem_n == [Fraction(0)], "r does not divide q + 1 - t")
    phi12_comp = poly_compose(phi12, poly_sub(t_poly, [Fraction(1)]))
    cofactor_phi, rem_phi = poly_divmod(phi12_comp, r_poly)
    check(rem_phi == [Fraction(0)], "r does not divide Phi_12(t - 1)")
    check(is_irreducible_quartic(r_poly), "r(X) is not irreducible over Q")
    check(poly_gcd(q_poly, poly_deriv(q_poly)) == [Fraction(1)], "q(X) is not squarefree")

    return {
        "D0": D0,
        "cprime": cprime,
        "B": B,
        "C": C.re,
        "lam": lam,
        "t": t_poly,
        "Y": Y_poly,
        "q": q_poly,
        "r": r_poly,
        "n_over_r": q_div_r,
        "phi12_cofactor": cofactor_phi,
    }


def verify_part_ii_k12(k346_rows: List[Dict[str, object]]) -> Tuple[Poly, Poly, Poly, Poly]:
    print_header("PART II.C: THE FOUR k = 12 BRANCHES (D0 in {1, 3}) & DERIVATION OF BARRETO-NAEHRIG")

    coprime_50 = [
        (a, b)
        for b in range(1, 51)
        for a in range(-50, 51)
        if math.gcd(abs(a), b) == 1
    ]

    # Branch specifications: (label, D0, s, p, cprime, expected_q_num, expected_q_den, prime_obs)
    specs = [
        (
            "k=12, D0=1, Branch 1",
            1,
            QF(0, -1, 1),
            QF(-1, 0, 1),
            QF(-1, 1, 1),
            [52, -44, 18, -2, 1],
            72,
            2,
        ),
        (
            "k=12, D0=1, Branch 2",
            1,
            QF(0, -1, 1),
            QF(-1, 0, 1),
            QF(1, 1, 1),
            [20, 28, 18, 6, 1],
            8,
            2,
        ),
        (
            "k=12, D0=3, Branch 1",
            3,
            QF(0, 0, 3),
            QF(Fraction(-1, 2), Fraction(-1, 2), 3),
            QF(-1, 1, 3),
            [112, -80, 32, -4, 1],
            192,
            3,
        ),
        (
            "k=12, D0=3, Branch 2 (BN)",
            3,
            QF(0, 0, 3),
            QF(Fraction(-1, 2), Fraction(-1, 2), 3),
            QF(3, 1, 3),
            [1008, 432, 96, 12, 1],
            576,
            None,
        ),
    ]

    k12_rows: List[Dict[str, object]] = []
    bn_branch: Dict[str, object] = {}

    for label, D0, s, p, cprime, exp_num, exp_den, p_obs in specs:
        res = derive_k12_branch(D0, s, p, cprime)
        exp_q = poly_trim([Fraction(c, exp_den) for c in exp_num])
        check(res["q"] == exp_q, f"{label}: derived q(X) != expected {exp_q}")

        c_val = res["C"]
        c_term = f"+ {fmt_frac(c_val)}" if c_val >= 0 else f"- {fmt_frac(-c_val)}"
        print(f"--- {label} (c' = {cprime.fmt()}) ---")
        print(f"  M(X) = X^2 + ({res['B'].fmt()})X {c_term}")
        print(f"  t(X) = {poly_fmt(res['t'], 'X')}")
        print(f"  Y(X) = {poly_fmt(res['Y'], 'X')}")
        print(f"  q(X) = (1/{exp_den})({poly_fmt([Fraction(c) for c in exp_num], 'X')})")
        print(f"  r(X) = {poly_fmt(res['r'], 'X')}  [irreducible over Q: YES]")

        if p_obs is not None:
            # Verify p_obs-adic obstruction across all coprime |a|, b <= 50
            c0, c1, c2, c3, c4 = exp_num
            max_vp = -999
            for a, b in coprime_50:
                b2 = b * b
                b3 = b2 * b
                b4 = b2 * b2
                a2 = a * a
                a3 = a2 * a
                a4 = a2 * a2
                num = c4 * a4 + c3 * a3 * b + c2 * a2 * b2 + c1 * a * b3 + c0 * b4
                den = exp_den * b4
                vp = v_p_int(num, p_obs) - v_p_int(den, p_obs)
                if vp > max_vp:
                    max_vp = vp
                check(vp <= -1, f"{label}: {p_obs}-adic obstruction failed at {a}/{b}: v_{p_obs}={vp}")
            # Cross-check with exact Fraction evaluation on sample points
            for a, b in ((-5, 3), (-2, 1), (-1, 1), (0, 1), (1, 1), (1, 2), (2, 3), (5, 6)):
                val = poly_eval(res["q"], Fraction(a, b))
                check(v_p_frac(val, p_obs) <= -1, f"{label}: Fraction v_{p_obs} failed at {a}/{b}")
            print(
                f"  Local obstruction: v_{p_obs}(q(a/b)) <= -1 verified across all "
                f"{len(coprime_50)} coprime |a|, b <= 50 (max v_{p_obs} = {max_vp})."
            )
            obs_str = f"{p_obs}-adic (max v_{p_obs} = {max_vp} <= -1)"
            surv = "NO"
        else:
            bn_branch = res
            obs_str = "NONE (integral on Z)"
            surv = "YES (UNIQUE)"

        k12_rows.append(
            {
                "family": label,
                "k": 12,
                "D0": str(D0),
                "q_str": f"(1/{exp_den})({poly_fmt([Fraction(c) for c in exp_num], 'X')})",
                "obstruction": obs_str,
                "survives": surv,
            }
        )

    # Explicit mod-3 homogeneous form table for (k=12, D0=3, Branch 1)
    print("\nMod-3 Homogeneous Form Verification for (k=12, D0=3, Branch 1):")
    print("  F(a, b) = a^4 - 4a^3*b + 32a^2*b^2 - 80a*b^3 + 112b^4  (den = 192 b^4, v_3(192) = 1)")
    mod3_hdr = f"  {'(a mod 3, b mod 3)':>18} | {'F(a,b) mod 3':>12} | {'v_3(F(a,b))':>11} | {'v_3(q(a/b))':>14}"
    print(mod3_hdr)
    print("  " + "-" * (len(mod3_hdr) - 2))
    nonzero_f3 = [(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
    check(len(nonzero_f3) == 8, "Must have 8 nonzero pairs in F_3^2")
    for a, b in nonzero_f3:
        val_mod3 = (a**4 - 4 * a**3 * b + 32 * a**2 * b**2 - 80 * a * b**3 + 112 * b**4) % 3
        check(val_mod3 == 1, f"F({a},{b}) mod 3 = {val_mod3} != 1")
        v3_expr = "-1 - 4v_3(b)"
        print(f"  {f'({a}, {b})':>18} | {val_mod3:12d} | {0:11d} | {v3_expr:>14}")
    print("  [OK] F(a, b) == 1 (mod 3) on all 8 points of F_3^2 \\ {(0,0)} => v_3(q(a/b)) = -(1 + 4v_3(b)) <= -1 for all a/b in Q.")

    # Change of variable X = -12u - 6 on Branch (12, 3, B2) -> EXACT Barreto-Naehrig
    print("\nApplying X = -12u - 6 to Branch (k=12, D0=3, Branch 2; c' = 3 + sqrt(-3)):")
    X_of_u = poly_trim([-6, -12])
    t_bn = poly_compose(bn_branch["t"], X_of_u)
    Y_bn = poly_compose(bn_branch["Y"], X_of_u)
    q_bn = poly_compose(bn_branch["q"], X_of_u)
    r_bn = poly_scale(poly_compose(bn_branch["r"], X_of_u), Fraction(1, 576))

    exp_t_bn = poly_trim([1, 0, 6])
    exp_Y_bn = poly_trim([1, 4, 6])
    exp_q_bn = poly_trim([1, 6, 24, 36, 36])
    exp_r_bn = poly_trim([1, 6, 18, 36, 36])

    check(t_bn == exp_t_bn, f"t_BN mismatch: {t_bn}")
    check(Y_bn == exp_Y_bn, f"Y_BN mismatch: {Y_bn}")
    check(q_bn == exp_q_bn, f"q_BN mismatch: {q_bn}")
    check(r_bn == exp_r_bn, f"r_BN mismatch: {r_bn}")
    check(
        poly_scale(q_bn, 4) == poly_add(poly_mul(t_bn, t_bn), poly_scale(poly_mul(Y_bn, Y_bn), 3)),
        "4*q_BN != t_BN^2 + 3*Y_BN^2",
    )
    check(r_bn == poly_sub(poly_add(q_bn, [Fraction(1)]), t_bn), "r_BN != q_BN + 1 - t_BN")
    check(is_irreducible_quartic(r_bn), "r_BN not irreducible")

    phi12 = cyclotomic_poly(12)
    phi12_bn = poly_compose(phi12, poly_sub(t_bn, [Fraction(1)]))
    bn_cofactor, bn_rem = poly_divmod(phi12_bn, r_bn)
    check(bn_rem == [Fraction(0)], "r_BN does not divide Phi_12(t_BN - 1)")
    r_bn_neg = poly_compose(r_bn, poly_trim([0, -1]))
    check(bn_cofactor == r_bn_neg, "Phi_12(t_BN(u) - 1) / r_BN(u) != r_BN(-u)")

    print(f"  t_BN(u) = {poly_fmt(t_bn, 'u')}")
    print(f"  Y_BN(u) = {poly_fmt(Y_bn, 'u')}")
    print(f"  q_BN(u) = {poly_fmt(q_bn, 'u')}")
    print(f"  r_BN(u) = {poly_fmt(r_bn, 'u')}")
    print(f"  4*q_BN(u) == t_BN(u)^2 + 3*Y_BN(u)^2 : EXACT")
    print(f"  r_BN(u) == q_BN(u) + 1 - t_BN(u)     : EXACT")
    print(f"  Phi_12(t_BN(u) - 1) = {poly_fmt(phi12_bn, 'u')}")
    print(f"                      = r_BN(u) * ({poly_fmt(bn_cofactor, 'u')}) = r_BN(u) * r_BN(-u)")

    # Print Master Classification Summary Table
    print("\nMASTER CLASSIFICATION TABLE: ALL deg r <= 4 RATIONAL rho = 1 FAMILIES OVER Q[x]")
    m_hdr = f"{'Family':<26} | {'k':>2} | {'D0':<12} | {'Local Obstruction':<30} | {'Prime-Rep?':<12}"
    print(m_hdr)
    print("-" * len(m_hdr))
    for row in k346_rows + k12_rows:
        print(
            f"{str(row['family']):<26} | {int(row['k']):2d} | {str(row['D0']):<12} | "
            f"{str(row['obstruction']):<30} | {str(row['survives']):<12}"
        )

    return t_bn, Y_bn, q_bn, r_bn


# =============================================================================
# 3. PART III: Integral Rigidity, Trivial Automorphisms & Deployed BN Curves
# =============================================================================

def verify_part_iii(t_bn: Poly, Y_bn: Poly, q_bn: Poly, r_bn: Poly) -> None:
    print_header("PART III: INTEGRAL RIGIDITY, TRIVIAL AUTOMORPHISMS & DEPLOYED BN CURVES")

    # 3.1 Depressed quartic q_BN(w - 1/4)
    depressed = poly_compose(q_bn, [Fraction(-1, 4), Fraction(1)])
    expected_dep = [Fraction(37, 64), Fraction(-3, 2), Fraction(21, 2), Fraction(0), Fraction(36)]
    check(depressed == expected_dep, f"Depressed quartic mismatch: {depressed}")
    check(depressed[3] == 0, "Cubic coefficient of depressed quartic must be 0")
    check(depressed[1] == Fraction(-3, 2) and depressed[1] != 0, "Linear coefficient must be -3/2 != 0")
    print("3.1 Depressed Quartic & Trivial Affine Automorphism Group:")
    print(f"  q_BN(w - 1/4) = {poly_fmt(depressed, 'w')}")
    print(f"  Cubic coeff = 0, Linear coeff = {fmt_frac(depressed[1])} != 0  =>  Aut_{{Aff_1(C)}}(q_BN) = {{id}}.")

    # 3.2 Integral Rigidity across all coprime |a| <= 100, 1 <= b <= 60
    print("\n3.2 Integral Rigidity Verification (|a| <= 100, 1 <= b <= 60, gcd(|a|, b) = 1):")
    total_pairs = 0
    b_eq_1_cnt = 0
    div2_cnt = 0
    div3_cnt = 0
    div_ge5_cnt = 0

    for b in range(1, 61):
        v2_b = v_p_int(b, 2)
        v3_b = v_p_int(b, 3)
        ge5_primes = [p for p in prime_factors(b) if p >= 5]
        b2 = b * b
        b3 = b2 * b
        b4 = b2 * b2
        for a in range(-100, 101):
            if math.gcd(abs(a), b) != 1:
                continue
            total_pairs += 1
            a2 = a * a
            a3 = a2 * a
            a4 = a2 * a2
            t4 = 36 * a4
            t3 = 36 * a3 * b
            t2 = 24 * a2 * b2
            t1 = 6 * a * b3
            t0 = b4
            num = t4 + t3 + t2 + t1 + t0
            is_int = (num % b4 == 0)
            check(is_int == (b == 1), f"Integral rigidity failed at {a}/{b}: q={Fraction(num, b4)}")
            if b == 1:
                b_eq_1_cnt += 1
            if v2_b >= 1:
                div2_cnt += 1
                # Term-by-term strict unique minimum at 36*a^4 (v_2 = 2)
                vt4 = v_p_int(t4, 2)
                check(vt4 == 2, f"v_2(36 a^4) != 2 for odd a={a}")
                for term in (t3, t2, t1, t0):
                    if term != 0:
                        check(v_p_int(term, 2) > 2, f"Strict 2-adic min violated at {a}/{b}")
                v2_q = v_p_int(num, 2) - 4 * v2_b
                check(v2_q == 2 - 4 * v2_b and v2_q <= -2, f"v_2(q_BN({a}/{b})) = {v2_q} != {2 - 4*v2_b}")
            if v3_b >= 1:
                div3_cnt += 1
                # Term-by-term strict unique minimum at 36*a^4 (v_3 = 2)
                vt4 = v_p_int(t4, 3)
                check(vt4 == 2, f"v_3(36 a^4) != 2 for 3 !| a={a}")
                for term in (t3, t2, t1, t0):
                    if term != 0:
                        check(v_p_int(term, 3) > 2, f"Strict 3-adic min violated at {a}/{b}")
                v3_q = v_p_int(num, 3) - 4 * v3_b
                check(v3_q == 2 - 4 * v3_b and v3_q <= -2, f"v_3(q_BN({a}/{b})) = {v3_q} != {2 - 4*v3_b}")
            for p in ge5_primes:
                div_ge5_cnt += 1
                vp_b = v_p_int(b, p)
                vp_q = v_p_int(num, p) - 4 * vp_b
                check(vp_q == -4 * vp_b and vp_q <= -4, f"v_{p}(q_BN({a}/{b})) = {vp_q} != {-4*vp_b}")

    # Cross-check exact Fraction evaluations on representative non-integer rationals
    for a, b in ((-5, 2), (-1, 2), (1, 2), (1, 3), (-2, 3), (1, 6), (5, 12), (7, 30)):
        val = poly_eval(q_bn, Fraction(a, b))
        check(val.denominator > 1, f"q_BN({a}/{b}) unexpectedly integral")

    print(f"  Checked {total_pairs:,} coprime pairs (|a| <= 100, 1 <= b <= 60):")
    print(f"    b = 1  (integral)        : {b_eq_1_cnt:,} pairs  => ALL q_BN(a) in Z")
    print(f"    b > 1  (non-integral)    : {total_pairs - b_eq_1_cnt:,} pairs  => ZERO integral values")
    print(f"    2 | b  (strict min v_2=2): {div2_cnt:,} pairs  => v_2(q_BN(a/b)) = 2 - 4*v_2(b) <= -2 EXACT")
    print(f"    3 | b  (strict min v_3=2): {div3_cnt:,} pairs  => v_3(q_BN(a/b)) = 2 - 4*v_3(b) <= -2 EXACT")
    print(f"    p >= 5 dividing b        : {div_ge5_cnt:,} checks => v_p(q_BN(a/b)) = -4*v_p(b) <= -4 EXACT")

    # 3.3 Famous Deployed BN Curves & Small BN Primes
    def eval_bn(u: int) -> Tuple[int, int, int, int]:
        u2 = u * u
        u3 = u2 * u
        u4 = u2 * u2
        t = 6 * u2 + 1
        Y = 6 * u2 + 4 * u + 1
        q = 36 * u4 + 36 * u3 + 24 * u2 + 6 * u + 1
        r = 36 * u4 + 36 * u3 + 18 * u2 + 6 * u + 1
        return t, Y, q, r

    def verify_curve(u: int) -> Tuple[int, int, int, int]:
        t, Y, q, r = eval_bn(u)
        check(4 * q == t * t + 3 * Y * Y, f"CM identity failed at u={u}")
        check(r == q + 1 - t, f"Group order identity failed at u={u}")
        check(is_prime(q), f"q_BN({u}) = {q} is not prime")
        check(is_prime(r), f"r_BN({u}) = {r} is not prime")
        check(pow(q, 12, r) == 1, f"r_BN({u}) does not divide q_BN({u})^12 - 1")
        for d in (1, 2, 3, 4, 6):
            check(pow(q, d, r) != 1, f"Embedding degree < 12 (divides {d}) at u={u}")
        return t, Y, q, r

    print("\n3.3 Small Barreto-Naehrig Prime Instances (all u in [-20, 20] with q, r both prime):")
    small_us = [u for u in range(-20, 21) if is_prime(eval_bn(u)[2]) and is_prime(eval_bn(u)[3])]
    check(small_us == [-15, -7, -3, -2, -1, 1, 5, 6, 7, 20], f"Unexpected small BN seeds: {small_us}")
    s_hdr = f"  {'u':>4} | {'t_BN(u)':>8} | {'Y_BN(u)':>8} | {'q_BN(u)':>10} | {'r_BN(u)':>10} | {'bits':>4} | {'q,r prime':>9} | {'emb deg':>7}"
    print(s_hdr)
    print("  " + "-" * (len(s_hdr) - 2))
    for u in small_us:
        t, Y, q, r = verify_curve(u)
        print(f"  {u:4d} | {t:8d} | {Y:8d} | {q:10d} | {r:10d} | {q.bit_length():4d} | {'YES':>9} | {'12':>7}")

    print("\n3.4 Famous Deployed & Standardized Barreto-Naehrig Cryptographic Curves:")
    deployed = [
        ("BN128 (128-bit field)", 1610613660, "2^30 + 2^29 + 924"),
        ("BN254 / alt_bn128 (Ethereum)", 4965661367192848881, "4965661367192848881"),
        ("BN254 (Nogami / RELIC / ISO)", -(2**62 + 2**55 + 1), "-(2^62 + 2^55 + 1)"),
        ("BN256 (Go / Cloudflare bn256)", 6518589491078791937, "6518589491078791937"),
        ("BN382 (RELIC BN-P382)", -(2**94 + 2**76 + 2**72 + 1), "-(2^94 + 2^76 + 2^72 + 1)"),
        ("BN462 (Barreto-Naehrig/MIRACL)", 2**114 + 2**101 - 2**14 - 1, "2^114 + 2^101 - 2^14 - 1"),
        ("BN638 (RELIC BN-P638)", 2**158 - 2**128 - 2**68 + 1, "2^158 - 2^128 - 2^68 + 1"),
    ]
    d_hdr = f"  {'Curve':<30} | {'Seed u':<25} | {'q bits':>6} | {'r bits':>6} | {'q,r prime':>9} | {'k=12 exact':>10}"
    print(d_hdr)
    print("  " + "-" * (len(d_hdr) - 2))
    for name, u, u_expr in deployed:
        _, _, q, r = verify_curve(u)
        print(f"  {name:<30} | {u_expr:<25} | {q.bit_length():6d} | {r.bit_length():6d} | {'YES':>9} | {'YES':>10}")


# =============================================================================
# Main Entrypoint
# =============================================================================

def main() -> None:
    t0 = time.perf_counter()
    verify_part_i()
    verify_part_ii_totient_and_k8()
    k346_rows = verify_part_ii_k346()
    t_bn, Y_bn, q_bn, r_bn = verify_part_ii_k12(k346_rows)
    verify_part_iii(t_bn, Y_bn, q_bn, r_bn)
    elapsed = time.perf_counter() - t0

    print_header("VERIFICATION SUMMARY")
    print(f"  Total exact assertions passed : {ASSERTION_COUNT:,}")
    print(f"  Failures                      : 0")
    print(f"  Elapsed wall-clock time       : {elapsed:.4f} s (< 3.0000 s target)")
    check(elapsed < 3.0, f"Script exceeded 3-second budget: {elapsed:.4f} s")


if __name__ == "__main__":
    main()
