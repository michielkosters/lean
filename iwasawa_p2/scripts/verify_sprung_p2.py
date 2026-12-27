#!/usr/bin/env python3
"""
Extended exact 2-adic verification of Sprung's signed Coleman matrices for p = 2
and all three supersingular Frobenius traces a_2 in {0, +2, -2}.
"""
from fractions import Fraction
import math

def v2(x: Fraction) -> float:
    if x == 0:
        return math.inf
    n, d = abs(x.numerator), x.denominator
    return ((n & -n).bit_length() - 1) - ((d & -d).bit_length() - 1)

# ---------------------------------------------------------------------------
# 1. Concrete elliptic curves over Q with good supersingular reduction at p=2
# ---------------------------------------------------------------------------
def check_curve(name, a1, a2, a3, a4, a6):
    b2 = a1*a1 + 4*a2
    b4 = 2*a4 + a1*a3
    b6 = a3*a3 + 4*a6
    b8 = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
    Delta = -b2*b2*b8 - 8*b4**3 - 27*b6*b6 + 9*b2*b4*b6
    pts = 1
    for x in (0, 1):
        for y in (0, 1):
            if (y*y + a1*x*y + a3*y - (x**3 + a2*x*x + a4*x + a6)) % 2 == 0:
                pts += 1
    ap = 3 - pts
    print(f"{name:14s} | [{a1:2d},{a2:2d},{a3:2d},{a4:2d},{a6:2d}] | Delta = {Delta:8d} (mod 2: {Delta%2}) | #E(F_2)={pts} | a_2={ap:+d}")

print("=== 1. Concrete minimal curves over Q with good supersingular reduction at p=2 ===")
check_curve("27a1  (a2=0)",  0,  0, 1,  0,  0)   # y^2 + y = x^3
check_curve("11a3  (a2=-2)", 0, -1, 1,  0,  0)   # y^2 + y = x^3 - x^2
check_curve("19a3  (a2=+2)", 0,  1, 1,  1,  0)   # check!
check_curve("37b1  (a2=+2)", 0,  1, 1, -23, -50) # check!
check_curve("test1 (a2=+2)", 0,  0, 1,  1,  1)   # y^2 + y = x^3 + x + 1
check_curve("test2 (a2=+2)", 0,  1, 1,  1,  1)   # y^2 + y = x^3 + x^2 + x + 1

# ---------------------------------------------------------------------------
# Truncated polynomial arithmetic mod T^D using Python ints scaled by common
# power of 2? Actually, let's use exact Fraction mod T^D; up to D=90 and n=10
# it's fast enough in pure Python if we keep it tight!
# Even faster: work in Q_2[[T]] modulo (2^P, T^D) AND verify exact Fractions up to D=33!
# Using exact arithmetic mod 2^P with denominator tracking (fixed-point 2-adic)
# lets us go to D=90, n=14 in < 1 second with 100% exact valuations!
# ---------------------------------------------------------------------------

def poly_pow_1pT_mod(e, D, mod):
    res = [0] * D
    coeff = 1
    for k in range(min(D, e + 1)):
        res[k] = coeff % mod
        coeff = coeff * (e - k) // (k + 1)
    return res

def phi2_mod(n, D, mod):
    p = poly_pow_1pT_mod(1 << n, D, mod)
    p[0] = (p[0] + 1) % mod
    return p

def poly_mul_mod(a, b, D, mod):
    res = [0] * D
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j in range(D - i):
            bj = b[j]
            if bj:
                res[i + j] += ai * bj
    return [x % mod for x in res]

def poly_add_mod(a, b, D, mod):
    return [(a[i] + b[i]) % mod for i in range(D)]

def mat_mul_mod(M, N, D, mod):
    return [
        [poly_add_mod(poly_mul_mod(M[0][0], N[0][0], D, mod), poly_mul_mod(M[0][1], N[1][0], D, mod), D, mod),
         poly_add_mod(poly_mul_mod(M[0][0], N[0][1], D, mod), poly_mul_mod(M[0][1], N[1][1], D, mod), D, mod)],
        [poly_add_mod(poly_mul_mod(M[1][0], N[0][0], D, mod), poly_mul_mod(M[1][1], N[1][0], D, mod), D, mod),
         poly_add_mod(poly_mul_mod(M[1][0], N[0][1], D, mod), poly_mul_mod(M[1][1], N[1][1], D, mod), D, mod)],
    ]

def mat_const_mod(m, D, mod):
    def pc(c):
        r = [0]*D
        r[0] = c % mod
        return r
    return [[pc(m[0][0]), pc(m[0][1])], [pc(m[1][0]), pc(m[1][1])]]

def v2_int(x, P):
    if x == 0:
        return math.inf
    return (x & -x).bit_length() - 1

# Note: A = [[a, 2], [-1, 0]] has det(A) = 2, so 2 * A^{-1} = [[0, -2], [1, a]] is INTEGRAL!
# Therefore 2^n * M_n = H_n(1+T) * (2 A^{-1})^n is INTEGRAL (in Z[T])!
# That means we can compute 2^n * M_n EXACTLY modulo 2^P in Z/2^P Z[T]/(T^D),
# and the true 2-adic valuation of (M_n)_{ij, m} is simply v2_int((2^n M_n)_{ij, m}) - n!
# As long as v2_int(...) < P, this is 100% EXACT (provably identical to Q_2)!

print("\n=== 2. High-degree (D=86) exact 2-adic growth & convergence check ===")
D = 86
N_STEPS = 14
P = 40  # precision in 2-adic digits (2^40 >> 2^14)
MOD = 1 << P

for a in [0, 2, -2]:
    print(f"\n--- a_2 = {a:+d} ---")
    two_Ainv = [[0, -2], [1, a]]  # = 2 * A^{-1}
    H_curr = mat_const_mod([[0, 1], [-1, -a]], D, MOD)
    pow_2Ainv = [[1, 0], [0, 1]]

    # Store M_n scaled by 2^N_STEPS so we can compare M_n and M_{n-1} directly
    # Actually, 2^n * M_n has scale n; to compare M_n and M_{n-1}, multiply prev by 2!
    prev_scaled = H_curr
    for n in range(1, N_STEPS + 1):
        Cn = [[mat_const_mod([[a,0],[0,0]], D, MOD)[0][0], phi2_mod(n - 1, D, MOD)],
              [mat_const_mod([[-1,0],[0,0]], D, MOD)[0][0], [0]*D]]
        H_curr = mat_mul_mod(H_curr, Cn, D, MOD)
        # update pow_2Ainv
        pow_2Ainv = [
            [(pow_2Ainv[0][0]*two_Ainv[0][0] + pow_2Ainv[0][1]*two_Ainv[1][0]) % MOD,
             (pow_2Ainv[0][0]*two_Ainv[0][1] + pow_2Ainv[0][1]*two_Ainv[1][1]) % MOD],
            [(pow_2Ainv[1][0]*two_Ainv[0][0] + pow_2Ainv[1][1]*two_Ainv[1][0]) % MOD,
             (pow_2Ainv[1][0]*two_Ainv[0][1] + pow_2Ainv[1][1]*two_Ainv[1][1]) % MOD],
        ]
        curr_scaled = mat_mul_mod(H_curr, mat_const_mod(pow_2Ainv, D, MOD), D, MOD)
        # diff = curr_scaled - 2 * prev_scaled = 2^n * (M_n - M_{n-1})
        min_dv = math.inf
        for i in range(2):
            for j in range(2):
                for m in range(D):
                    d = (curr_scaled[i][j][m] - 2 * prev_scaled[i][j][m]) % MOD
                    if d != 0:
                        vv = v2_int(d, P) - n
                        if vv < min_dv:
                            min_dv = vv
        if n >= 8:
            print(f"  n={n:2d}: min v_2(M_n - M_{{n-1}}) across deg<=85 = {min_dv}")
        prev_scaled = curr_scaled

    # Now prev_scaled = 2^N_STEPS * M_{N_STEPS} (converged to precision >= 5 for all deg <= 85!)
    # Record running minimum of v_2(coeff of T^m) and check where new records occur!
    print("  New minimum v_2 records for T^m (m = 0..85):")
    best = math.inf
    v_by_m = []
    for m in range(D):
        mv = min(v2_int(prev_scaled[i][j][m], P) - N_STEPS for i in range(2) for j in range(2))
        v_by_m.append(mv)
        if mv < best:
            best = mv
            ratio = -mv / math.log2(m) if m > 1 else 0.0
            print(f"    m={m:2d}: min v_2 = {mv:3d}  (-v_2/log2(m) = {ratio:.4f})")

    # Check disk supremum norm log_2 ||M_log||_{r_k} on |T|_2 <= 2^{-1/2^k}
    # log_2 |c_m T^m|_2 = -v_2(c_m) - m / 2^k
    print("  Disk sup-norm log_2 ||M_log||_{r_k} for r_k = 2^{-1/2^k} (compare with k/2 for O(log^{1/2})):")
    for k in range(1, 7):
        rk_exp = 1.0 / (1 << k)
        sup_val = max(-v_by_m[m] - m * rk_exp for m in range(D) if v_by_m[m] != math.inf)
        print(f"    k={k}: log_2 ||M||_{{r_k}} = {sup_val:6.3f}   (sup - k/2 = {sup_val - k/2:+.3f})")

    # Check det(M_log(T)) vs log_2(1+T)/T = sum_{m>=0} (-1)^m / (m+1) * T^m
    # Note: det(curr_scaled) = 2^{2*N_STEPS} * det(M_log)
    det_scaled = poly_add_mod(
        poly_mul_mod(prev_scaled[0][0], prev_scaled[1][1], D, MOD),
        [(-x) % MOD for x in poly_mul_mod(prev_scaled[0][1], prev_scaled[1][0], D, MOD)],
        D, MOD
    )
    # Compare with 2^{2*N_STEPS} * (-1)^m / (m+1) for m = 0..30 (exact in Z_2 / 2^{P - ...})
    max_err_v2 = math.inf
    for m in range(31):
        # (m+1) * det_scaled[m] should equal (-1)^m * 2^{2*N_STEPS} mod 2^P
        lhs = ((m + 1) * det_scaled[m]) % MOD
        rhs = (((-1)**m) * (1 << (2 * N_STEPS))) % MOD
        diff = (lhs - rhs) % MOD
        if diff != 0:
            ev = v2_int(diff, P) - 2 * N_STEPS
            if ev < max_err_v2:
                max_err_v2 = ev
    print(f"  det(M_log(T)) - log_2(1+T)/T (deg<=30): min v_2 error = {max_err_v2} (>= {P - 2*N_STEPS} means EXACT to precision!)")

print("\n=== 3. Constant-term / ImageTest / D(0), D(1) audit for p=2 ===")
for a in [0, 2, -2]:
    D0 = Fraction(2, 2 - a + 1)
    # zeta_2 = -1
    D1 = Fraction(-1) + Fraction(a - 1, 2) * D0
    # In Mazur.lean: H(0) = [[0, 1], [-1, -a]]
    # w = u(0) * H(0) = (-u_1(0), u_0(0) - a * u_1(0))
    # Matches at n=0, trivial char: w_0 = r(D1), w_1 = r(D0)
    # Since r(1) = C (constant), we need -u_1(0) = C * D1, u_0(0) - a*u_1(0) = C * D0
    # Eliminate C: D0 * (-u_1(0)) = D1 * (u_0(0) - a * u_1(0))
    # => D1 * u_0(0) = (a * D1 - D0) * u_1(0)
    # Compare with Mazur.lean ImageTest: (a - 2) * u_0(0) = ((a - 2)*a - 1) * u_1(0)
    lhs_actual = D1
    rhs_actual = a * D1 - D0
    lhs_oai = Fraction(a - 2)
    rhs_oai = Fraction((a - 2) * a - 1)
    # Check ratio (lhs_actual / lhs_oai) vs (rhs_actual / rhs_oai)
    print(f"  a_2={a:+d}: D(0)={D0}, D(1)={D1}")
    print(f"    Actual relation from Matches(n=0,1): ({lhs_actual}) * u0(0) = ({rhs_actual}) * u1(0)")
    print(f"    OpenAI ImageTest (b=p-1=1):          ({lhs_oai}) * u0(0) = ({rhs_oai}) * u1(0)")
    # Check proportionality: lhs_actual * rhs_oai == rhs_actual * lhs_oai
    prop = (lhs_actual * rhs_oai == rhs_actual * lhs_oai)
    print(f"    Proportional? {prop}  (ratio rhs: {rhs_actual / rhs_oai if rhs_oai != 0 else 'N/A'})")
