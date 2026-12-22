"""Verify CLM vs. Malle moments, rank distributions, Scholz cross-moment,
and binary-quintic Hessian-cube identities over Z[i] and Z[omega].
"""

from fractions import Fraction
import math


def q_binom(q: Fraction, k: int, j: int) -> Fraction:
    """Gaussian q-binomial coefficient via q-Pascal recurrence."""
    if j == 0:
        return Fraction(1)
    if k == 0 or j > k or j < 0:
        return Fraction(0)
    return q_binom(q, k - 1, j) + q ** (k - j) * q_binom(q, k - 1, j - 1)


def clm_moment(ell: int, u: int, k: int) -> Fraction:
    q = Fraction(ell)
    return sum(q_binom(q, k, j) * q ** (-u * j) for j in range(k + 1))


def malle_moment(ell: int, u: int, k: int) -> Fraction:
    q = Fraction(ell)
    return sum(
        q_binom(q, k, j) * q ** (j * (j - 1) // 2) * q ** (-u * j)
        for j in range(k + 1)
    )


def malle_moment_prod(ell: int, u: int, k: int) -> Fraction:
    q = Fraction(ell)
    res = Fraction(1)
    for j in range(k):
        res *= 1 + q ** (j - u)
    return res


def verify_moments() -> None:
    print("=== 1. CLM vs. Malle Exact Moments ===")
    expected = [
        (3, 1, 1, Fraction(4, 3), Fraction(4, 3)),
        (3, 1, 2, Fraction(22, 9), Fraction(8, 3)),
        (3, 1, 3, Fraction(184, 27), Fraction(32, 3)),
        (3, 0, 1, Fraction(2, 1), Fraction(2, 1)),
        (3, 0, 2, Fraction(6, 1), Fraction(8, 1)),
        (3, 0, 3, Fraction(28, 1), Fraction(80, 1)),
        (5, 1, 1, Fraction(6, 5), Fraction(6, 5)),
        (5, 1, 2, Fraction(56, 25), Fraction(12, 5)),
    ]
    for ell, u, k, exp_clm, exp_malle in expected:
        c = clm_moment(ell, u, k)
        m = malle_moment(ell, u, k)
        mp = malle_moment_prod(ell, u, k)
        assert c == exp_clm, f"CLM({ell},{u},{k}) = {c} != {exp_clm}"
        assert m == exp_malle, f"Malle({ell},{u},{k}) = {m} != {exp_malle}"
        assert m == mp, f"Product mismatch at ({ell},{u},{k}): {m} != {mp}"
        if k == 1:
            assert m == c, f"First-moment invariance failed at ({ell},{u})"
        if k == 2:
            shift = Fraction(ell - 1) * Fraction(ell) ** (-2 * u)
            assert m - c == shift, f"Second-moment shift failed at ({ell},{u})"
        print(f"  ell={ell}, u={u}, k={k}: CLM={c}, Malle={m}, diff={m - c}")


def clm_rank_prob(ell: int, u: int, r: int, terms: int = 80) -> float:
    """CLM probability P(r_ell = r) for unit rank u."""
    eta_inf_u = math.prod(1.0 - ell ** (-(i + u)) for i in range(1, terms + 1))
    denom = math.prod((1.0 - ell ** (-i)) * (1.0 - ell ** (-(i + u))) for i in range(1, r + 1))
    return (ell ** (-(r * (r + u)))) * eta_inf_u / denom


def malle_rank_prob(ell: int, u: int, r: int, terms: int = 80) -> float:
    """Discrete q-series distribution realizing the exact Malle moments prod_{j=0}^{k-1}(1 + ell^{j-u})."""
    norm = math.prod(1.0 + ell ** (-(u + j)) for j in range(1, terms + 1))
    denom = math.prod(1.0 - ell ** (-i) for i in range(1, r + 1))
    return (ell ** (-(r * (r + 1) // 2 + r * u))) / (denom * norm)


def verify_distributions() -> None:
    print("\n=== 2. Rank Probability Distributions & Moments ===")
    ell, u = 3, 1
    max_r = 25
    clm_p = [clm_rank_prob(ell, u, r) for r in range(max_r)]
    malle_p = [malle_rank_prob(ell, u, r) for r in range(max_r)]

    assert abs(sum(clm_p) - 1.0) < 1e-12
    assert abs(sum(malle_p) - 1.0) < 1e-12
    print(f"  CLM   (ell=3, u=1): sum P(r) = {sum(clm_p):.15f}")
    print(f"  Malle (ell=3, u=1): sum P(r) = {sum(malle_p):.15f}")

    for k, exp_c, exp_m in [
        (1, Fraction(4, 3), Fraction(4, 3)),
        (2, Fraction(22, 9), Fraction(8, 3)),
        (3, Fraction(184, 27), Fraction(32, 3)),
    ]:
        mc = sum(p * (ell ** (k * r)) for r, p in enumerate(clm_p))
        mm = sum(p * (ell ** (k * r)) for r, p in enumerate(malle_p))
        assert abs(mc - float(exp_c)) < 1e-9, f"CLM k={k}: {mc} vs {float(exp_c)}"
        assert abs(mm - float(exp_m)) < 1e-9, f"Malle k={k}: {mm} vs {float(exp_m)}"
        print(f"  k={k}: E_CLM[3^{k}r]={mc:.12f} ({exp_c}), E_Malle[3^{k}r]={mm:.12f} ({exp_m})")

    print("  First few probabilities (ell=3, u=1):")
    for r in range(5):
        print(f"    r={r}: P_CLM={clm_p[r]:.10f}, P_Malle={malle_p[r]:.10f}")


def verify_scholz() -> None:
    print("\n=== 3. Scholz Reflection Cross-Moment ===")
    for rp in range(6):
        for rm in (rp, rp + 1):
            lhs = Fraction(3) ** rp * Fraction(3) ** rm
            rhs = (3 * (Fraction(3) ** rp) ** 2 + (Fraction(3) ** rm) ** 2) / 4
            assert lhs == rhs
    cross = (3 * clm_moment(3, 1, 2) + clm_moment(3, 0, 2)) / 4
    assert cross == Fraction(10, 3)
    print(f"  Pointwise identity verified for r+ in 0..5, r- in {{r+, r+ + 1}}")
    print(f"  Cross-moment = (3 * {clm_moment(3, 1, 2)} + {clm_moment(3, 0, 2)}) / 4 = {cross}")


def poly_mul(p: dict[tuple[int, int], complex], q: dict[tuple[int, int], complex]) -> dict[tuple[int, int], complex]:
    out: dict[tuple[int, int], complex] = {}
    for (ax, ay), av in p.items():
        for (bx, by), bv in q.items():
            key = (ax + bx, ay + by)
            out[key] = out.get(key, 0) + av * bv
    return out


def poly_pow(p: dict[tuple[int, int], complex], n: int) -> dict[tuple[int, int], complex]:
    res: dict[tuple[int, int], complex] = {(0, 0): 1}
    for _ in range(n):
        res = poly_mul(res, p)
    return res


def poly_hessian(f: dict[tuple[int, int], complex]) -> dict[tuple[int, int], complex]:
    def deriv_x(p):
        return {(i - 1, j): i * v for (i, j), v in p.items() if i > 0}

    def deriv_y(p):
        return {(i, j - 1): j * v for (i, j), v in p.items() if j > 0}

    fxx = deriv_x(deriv_x(f))
    fxy = deriv_x(deriv_y(f))
    fyy = deriv_y(deriv_y(f))
    term1 = poly_mul(fxx, fyy)
    term2 = poly_mul(fxy, fxy)
    out: dict[tuple[int, int], complex] = {}
    for k in set(term1) | set(term2):
        out[k] = term1.get(k, 0) - term2.get(k, 0)
    return out


def poly_close(p: dict[tuple[int, int], complex], q: dict[tuple[int, int], complex], tol: float = 1e-9) -> bool:
    for k in set(p) | set(q):
        if abs(p.get(k, 0) - q.get(k, 0)) > tol:
            return False
    return True


def verify_quintic_hessian_cubes() -> None:
    """Verify Hess(a*u^5 + b*v^5) = 400*a*b*(det[u,v])^2 * (u*v)^3 over Z[i] and Z[omega]."""
    print("\n=== 4. Binary-Quintic Hessian-Cube Identities ===")

    # Example 1: Over Z[i], u = x + i*y, v = x - i*y => q = u*v = x^2 + y^2
    i_unit = 1j
    u_i = {(1, 0): 1, (0, 1): i_unit}
    v_i = {(1, 0): 1, (0, 1): -i_unit}
    det_i = 1 * (-i_unit) - i_unit * 1  # -2i
    a_i, b_i = 1 + 2j, 1 - 2j  # conjugate pair in Z[i] so f in Z[x,y]
    u5_i, v5_i = poly_pow(u_i, 5), poly_pow(v_i, 5)
    f_i = {k: a_i * u5_i.get(k, 0) + b_i * v5_i.get(k, 0) for k in set(u5_i) | set(v5_i)}
    q_i = poly_mul(u_i, v_i)
    q3_i = poly_pow(q_i, 3)
    scale_i = 400 * a_i * b_i * (det_i ** 2)
    rhs_i = {k: scale_i * v for k, v in q3_i.items()}
    assert poly_close(poly_hessian(f_i), rhs_i)
    # Check integer coefficients
    assert all(abs(v.imag) < 1e-9 and abs(v.real - round(v.real)) < 1e-9 for v in f_i.values())
    print(f"  Z[i]  f = Re((1+2i)(x+iy)^5)*2: Hess(f) = {int(round(scale_i.real))} * (x^2 + y^2)^3")

    # Example 2: Over Z[i] with a = 1/2, b = 1/2 => x^5 - 10x^3y^2 + 5xy^4
    f_i2 = {k: 0.5 * u5_i.get(k, 0) + 0.5 * v5_i.get(k, 0) for k in set(u5_i) | set(v5_i)}
    scale_i2 = 400 * 0.25 * (det_i ** 2)
    rhs_i2 = {k: scale_i2 * v for k, v in q3_i.items()}
    assert poly_close(poly_hessian(f_i2), rhs_i2)
    print(f"  Z[i]  f = x^5 - 10x^3y^2 + 5xy^4: Hess(f) = {int(round(scale_i2.real))} * (x^2 + y^2)^3")

    # Example 3: Over Z[omega], omega = (-1 + i*sqrt(3))/2, u = x + omega*y, v = x + omega^2*y
    omega = complex(-0.5, math.sqrt(3) / 2)
    omega2 = omega ** 2
    u_w = {(1, 0): 1, (0, 1): omega}
    v_w = {(1, 0): 1, (0, 1): omega2}
    det_w = 1 * omega2 - omega * 1  # det^2 = -3
    u5_w, v5_w = poly_pow(u_w, 5), poly_pow(v_w, 5)
    f_w = {k: u5_w.get(k, 0) + v5_w.get(k, 0) for k in set(u5_w) | set(v5_w)}
    q_w = poly_mul(u_w, v_w)  # x^2 - xy + y^2
    q3_w = poly_pow(q_w, 3)
    scale_w = 400 * 1 * 1 * (det_w ** 2)
    rhs_w = {k: scale_w * v for k, v in q3_w.items()}
    assert poly_close(poly_hessian(f_w), rhs_w)
    assert all(abs(v.imag) < 1e-9 and abs(v.real - round(v.real)) < 1e-9 for v in f_w.values())
    print(f"  Z[w]  f = (x+wy)^5 + (x+w^2y)^5: Hess(f) = {int(round(scale_w.real))} * (x^2 - xy + y^2)^3")

    # Example 4: Over Z[omega] with non-real conjugate pair a = 1 + w, b = 1 + w^2 (norm 1)
    a_w, b_w = 1 + omega, 1 + omega2
    f_w2 = {k: a_w * u5_w.get(k, 0) + b_w * v5_w.get(k, 0) for k in set(u5_w) | set(v5_w)}
    scale_w2 = 400 * a_w * b_w * (det_w ** 2)
    rhs_w2 = {k: scale_w2 * v for k, v in q3_w.items()}
    assert poly_close(poly_hessian(f_w2), rhs_w2)
    assert all(abs(v.imag) < 1e-9 and abs(v.real - round(v.real)) < 1e-9 for v in f_w2.values())
    print(f"  Z[w]  f = (1+w)(x+wy)^5 + (1+w^2)(x+w^2y)^5: Hess(f) = {int(round(scale_w2.real))} * (x^2 - xy + y^2)^3")


if __name__ == "__main__":
    verify_moments()
    verify_distributions()
    verify_scholz()
    verify_quintic_hessian_cubes()
    print("\nALL CHECKS PASSED (100%).")
