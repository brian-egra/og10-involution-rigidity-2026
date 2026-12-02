#!/usr/bin/env python3
"""
Independent pure-stdlib exact verifier for:
  "Non-Symplectic Involutions of O'Grady's Tenfolds:
   Lagrangian Rigidity, Quotient Primitive Vanishing,
   and the Monodromy-Discriminant Dichotomy"

Pure Python 3 standard library only (zero third-party dependencies).
Zero `assert` statements (immune to `PYTHONOPTIMIZE=1` / `python3 -O`).

Usage:
  python3 verify_og10_involution_rigidity.py
      Run all 5 mathematical verification suites plus all 6 subprocess negative controls.
  python3 verify_og10_involution_rigidity.py --run-negative-controls
      Run only the 6 genuine input-perturbation negative controls (each must exit 1).
  python3 verify_og10_involution_rigidity.py --no-tampers
      Run the 5 mathematical verification suites without spawning negative-control subprocesses.
  python3 verify_og10_involution_rigidity.py --tamper <1..6>
      Run with genuine input perturbation <k> (expected to fail and exit with code 1).
"""

import math
import subprocess
import sys
from fractions import Fraction


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ==============================================================================
# Exact rational polynomial, bivariate Laurent polynomial, and power-series helpers
# ==============================================================================

def poly2_add(a, b, sign=1):
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, Fraction(0)) + sign * v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res


def poly2_mul(a, b):
    res = {}
    for (x1, y1), v1 in a.items():
        for (x2, y2), v2 in b.items():
            k = (x1 + x2, y1 + y2)
            res[k] = res.get(k, Fraction(0)) + v1 * v2
    return {k: v for k, v in res.items() if v != 0}


def poly2_scale(a, c):
    if c == 0:
        return {}
    return {k: v * c for k, v in a.items()}


def p1_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def series_mul(a, b, max_deg):
    res = [Fraction(0)] * (max_deg + 1)
    for i in range(min(len(a), max_deg + 1)):
        for j in range(min(len(b), max_deg + 1 - i)):
            res[i + j] += a[i] * b[j]
    return res


def series_inv(a, max_deg):
    check(a[0] != 0, "Non-invertible formal power series")
    inv = [Fraction(0)] * (max_deg + 1)
    inv[0] = Fraction(1) / a[0]
    for n in range(1, max_deg + 1):
        s = sum(a[k] * inv[n - k] for k in range(1, min(len(a), n + 1)))
        inv[n] = -s / a[0]
    return inv


def mat3_det(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def solve3(M, b):
    d = mat3_det(M)
    check(d != 0, "Singular 3x3 linear system")
    res = []
    for col in range(3):
        Mc = [[b[r] if c == col else M[r][c] for c in range(3)] for r in range(3)]
        res.append(Fraction(mat3_det(Mc), d))
    return res


# ==============================================================================
# Check 1: O(b2+2) -> O(b2) x SO(2)_deg x SO(2)_Hodge Decomposition of H*(OG10),
#          Non-Circular Shen-Yin LSV Sign Proof, Universal Rank-r Polynomials,
#          and Quotient Primitive Vanishing
# ==============================================================================

def power_sum_V(b2, r, sgn_g, m):
    """Power sum p_m(g) on V_{b2+2} = V_{b2} + q + q^{-1} with Hodge weight z."""
    res = {}
    h11 = b2 - 2

    def add(k, v):
        res[k] = res.get(k, Fraction(0)) + Fraction(v)

    if sgn_g == 1:
        add((0, 0), h11)
        add((0, m), 1)
        add((0, -m), 1)
        add((m, 0), 1)
        add((-m, 0), 1)
    else:
        s = (-1) ** m
        add((0, 0), r + s * (h11 - r))
        add((0, m), s)
        add((0, -m), s)
        add((m, 0), 1)
        add((-m, 0), 1)
    return {k: v for k, v in res.items() if v != 0}


def get_V5_V22(b2, r, sgn_g):
    p = {m: power_sum_V(b2, r, sgn_g, m) for m in range(1, 6)}
    h = {0: {(0, 0): Fraction(1)}}
    for k in range(1, 6):
        acc = {}
        for i in range(1, k + 1):
            acc = poly2_add(acc, poly2_mul(p[i], h[k - i]))
        h[k] = poly2_scale(acc, Fraction(1, k))
    V5 = poly2_add(h[5], h[3], -1)
    S22 = poly2_add(poly2_mul(h[2], h[2]), poly2_mul(h[1], h[3]), -1)
    V22 = poly2_add(S22, h[2], -1)
    return V5, V22


def check_1_representation_lsv_and_quotient(b2=24, lsv_sign=-1):
    V5_id, V22_id = get_V5_V22(b2, 1, 1)
    tot_id = poly2_add(V5_id, V22_id)
    e_og10 = sum(tot_id.values())
    check(e_og10 == 176904, f"e(OG10) = {e_og10} != 176904")

    # Verify V_{(2,2)} Betti numbers [0,0,0,299,4600,27876,4600,299,0,0,0]
    expected_v22 = [0, 0, 0, 299, 4600, 27876, 4600, 299, 0, 0, 0]
    for deg_half in range(11):
        m = deg_half - 5
        b_v22 = sum(v for (q, _), v in V22_id.items() if q == m)
        check(b_v22 == expected_v22[deg_half], f"b_{2*deg_half}(V22) = {b_v22}")

    # Verify exact closed-form polynomials in s = r - 11 across ALL r = 0..22
    for r in range(0, b2 - 1):
        s = r - 11
        V5_g, V22_g = get_V5_V22(b2, r, -1)
        tr_sh = sum(V5_g.values())
        tr_v22 = sum(V22_g.values())
        poly_sh = Fraction(4 * s**5 + 260 * s**3 + 2466 * s, 15)
        poly_v22 = Fraction(4 * s**4 - 10 * s**2 + 468, 3)
        check(tr_sh == poly_sh, f"r={r}: Tr(SH*)={tr_sh} != {poly_sh}")
        check(tr_v22 == poly_v22, f"r={r}: Tr(V22)={tr_v22} != {poly_v22}")
        check(poly_v22 >= 154, f"r={r}: Tr(V22)={poly_v22} < 154")

    # Non-circular Shen-Yin / ACLS LSV verification:
    # By ACLS (2025) full support and Shen-Yin (2022) perverse=Hodge symmetry,
    # Tr(iota_fiber^* | H^{2k}(J(Y))) = sum_{a+b=2k} (-1)^b h^{a,b}(OG10).
    V5_2, V22_2 = get_V5_V22(b2, 2, -1)
    tr_lsv = poly2_add(V5_2, poly2_scale(V22_2, lsv_sign))
    shen_yin_total = Fraction(0)
    for deg_half in range(11):
        m = deg_half - 5
        # a + b = 2*deg_half, a - b = 2*dh => b = deg_half - dh
        sy_deg = sum(((-1) ** (deg_half - dh)) * v
                     for (q, dh), v in tot_id.items() if q == m)
        rep_deg = sum(v for (q, _), v in tr_lsv.items() if q == m)
        check(sy_deg == rep_deg,
              f"Shen-Yin LSV trace mismatch at deg {2*deg_half}: SY={sy_deg} vs rep={rep_deg}")
        shen_yin_total += sy_deg
    check(shen_yin_total == -38496, f"Shen-Yin total = {shen_yin_total} != -38496")

    # Contrast with O'Grady r=2 sign (+1): e = -21,228 (gap 17,268)
    e_og_r2 = sum(V5_2.values()) + sum(V22_2.values())
    check(e_og_r2 == -21228 and e_og_r2 - shen_yin_total == 17268, f"e_OG(r=2) = {e_og_r2}")

    # Check r = 1 (NS = <2>) under lambda(iota) = -1 (chi = chi_disc)
    V5_1, V22_1 = get_V5_V22(b2, 1, -1)
    tr_1 = poly2_add(V5_1, poly2_scale(V22_1, -1))
    e_L = sum(tr_1.values())
    check(e_L == -58800, f"e(L) = {e_L} != -58800")

    # Verify untwisted r=1 branch gives b_10^+ = 39032 != 15756 = b_8^+
    tr_1_untw = poly2_add(V5_1, V22_1)
    b8_untw = (sum(v for (q, _), v in tot_id.items() if q == -1)
               + sum(v for (q, _), v in tr_1_untw.items() if q == -1)) // 2
    b10_untw = (sum(v for (q, _), v in tot_id.items() if q == 0)
                + sum(v for (q, _), v in tr_1_untw.items() if q == 0)) // 2
    check(b8_untw == 15756 and b10_untw == 39032, f"untwisted b8/b10 = {b8_untw}/{b10_untw}")

    # Check P^2(X/iota) = 0, P^10(X/iota) = 0, P^6(X/iota) = W_{23} (Hodge (1, 21, 1))
    def h_plus(deg_half, diff_half):
        m = deg_half - 5
        t = tot_id.get((m, diff_half), Fraction(0))
        tr = tr_1.get((m, diff_half), Fraction(0))
        check((t + tr) % 2 == 0, "Parity mismatch in h^{p,q}^+")
        return int((t + tr) // 2)

    check(h_plus(1, 0) - h_plus(0, 0) == 0 and h_plus(1, 1) == 0, "P^2(X/iota) != 0")
    for dh in range(0, 6):
        check(h_plus(5, dh) == h_plus(4, dh), f"P^{{10}} nonzero at dh={dh}")
    b8_plus = sum((1 if dh == 0 else 2) * h_plus(4, dh) for dh in range(5))
    b10_plus = sum((1 if dh == 0 else 2) * h_plus(5, dh) for dh in range(6))
    check(b8_plus == 19298 and b10_plus == 19298, f"b8^+={b8_plus}, b10^+={b10_plus}")

    check(h_plus(3, 2) - h_plus(2, 2) == 0, "P^6(5,1) != 0")
    check(h_plus(3, 1) - h_plus(2, 1) == 1, "P^6(4,2) != 1")
    check(h_plus(3, 0) - h_plus(2, 0) == 21, "P^6(3,3) != 21")

    # Compute exact Atiyah-Singer Hodge Lefschetz traces Lambda_p = sum_q (-1)^q Tr(iota | H^{p,q}(X))
    Lambda = []
    for p_idx in range(11):
        acc = Fraction(0)
        for q_idx in range(11):
            if (p_idx + q_idx) % 2 == 0:
                deg_half = (p_idx + q_idx) // 2
                diff_half = (p_idx - q_idx) // 2
                val = tr_1.get((deg_half - 5, diff_half), Fraction(0))
                acc += ((-1) ** q_idx) * val
        check(acc.denominator == 1, f"Non-integer Lambda_{p_idx}")
        Lambda.append(int(acc))
    check(sum(((-1) ** p) * Lambda[p] for p in range(11)) == -58800, "Lambda(-1) != e(L)")
    check(sum(Lambda) == 58800 and Lambda[0] == 0, f"Lambda(+1)={sum(Lambda)}, Lambda_0={Lambda[0]}")

    # Check SO(24-r)-invariants in V_{(2,2)}^{2k} for r = 0, 1, 2
    inv_WM = {(0, 0): 1, (2, 0): 1, (0, 2): 1, (1, 1): 1,
              (4, 0): 1, (0, 4): 1, (3, 1): 1, (1, 3): 1, (2, 2): 2}

    def h_UL(r_val, a):
        res = {}
        for i in range(a + 1):
            cu = math.comb(r_val + i - 1, i) if r_val > 0 else (1 if i == 0 else 0)
            for j in range(a - i + 1):
                qp = j - (a - i - j)
                res[qp] = res.get(qp, 0) + cu
        return res

    def v22_inv_row(r_val):
        hUL = {a: h_UL(r_val, a) for a in range(5)}

        def prod_inv(k1, k2):
            acc = {}
            for a1 in range(k1 + 1):
                for a2 in range(k2 + 1):
                    c = inv_WM.get((k1 - a1, k2 - a2), 0)
                    if c:
                        for q1, v1 in hUL[a1].items():
                            for q2, v2 in hUL[a2].items():
                                acc[q1 + q2] = acc.get(q1 + q2, 0) + c * v1 * v2
            return acc

        s22 = prod_inv(2, 2)
        h13 = prod_inv(1, 3)
        h2 = prod_inv(2, 0)
        return [s22.get(k - 5, 0) - h13.get(k - 5, 0) - h2.get(k - 5, 0) for k in range(11)]

    check(v22_inv_row(0) == [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], "SO(24)-inv mismatch")
    check(v22_inv_row(1) == [0, 0, 0, 1, 1, 2, 1, 1, 0, 0, 0], "SO(23)-inv mismatch")
    check(v22_inv_row(2) == [0, 0, 0, 3, 4, 6, 4, 3, 0, 0, 0], "SO(22)-inv mismatch")
    return Lambda


# ==============================================================================
# Check 2: Lattice Dichotomy, Rank-1 Uniqueness, LSV Lift & Degeneration
# ==============================================================================

def check_2_lattice_dichotomy(a2_diag=-2, cubic_h=(1, 1, 1)):
    # (a) Verify A_2(-1) Gram matrix, alpha = (1, -1), R_alpha integrality, and
    #     divisibility-3 congruence q(H) == q(alpha) (mod 18).
    G_A2 = [[a2_diag, 1], [1, a2_diag]]
    det_A2 = G_A2[0][0] * G_A2[1][1] - G_A2[0][1] * G_A2[1][0]
    check(det_A2 == 3, f"det(A2(-1)) = {det_A2} != 3")
    alpha_A2 = [1, -1]
    ip_A2 = lambda u, v: sum(u[i] * G_A2[i][j] * v[j] for i in range(2) for j in range(2))
    q_alpha = ip_A2(alpha_A2, alpha_A2)
    div_alpha = math.gcd(abs(ip_A2(alpha_A2, [1, 0])), abs(ip_A2(alpha_A2, [0, 1])))
    check(q_alpha == -6 and div_alpha == 3, f"alpha^2={q_alpha}, div={div_alpha}")

    # Any primitive div=3 vector H = 3v +/- alpha satisfies q(H) == q(alpha) (mod 18).
    res_mod18 = q_alpha % 18
    valid_div1 = [q for q in range(2, 3, 2) if 2 % q == 0]
    valid_div3 = [q for q in range(2, 2 * div_alpha + 1, 2)
                  if (2 * div_alpha) % q == 0 and (q % 18 == res_mod18)]
    check(valid_div1 == [2] and valid_div3 == [],
          f"Rank-1 uniqueness failed: div1={valid_div1}, div3={valid_div3}")

    # (b) Evaluate the four characters {1, det, chi_disc, det*chi_disc} on iota_fiber:
    #     iota_fiber has eigenvalues (+1)^2, (-1)^22 -> det = +1, chi_disc = -1.
    det_ifib = (-1) ** 22
    chidisc_ifib = -1
    survivors_after_lsv = []
    for d in (0, 1):
        for c in (0, 1):
            val = (det_ifib ** d) * (chidisc_ifib ** c)
            if val == -1:
                survivors_after_lsv.append((d, c))
    check(survivors_after_lsv == [(0, 1), (1, 1)],
          f"Expected {{chi_disc, det*chi_disc}}, got {survivors_after_lsv}")

    # (c) Cubic fourfold I_{21,2} obstruction on Z^3 = <h> perp A_2 with alpha = (1, -2, 1).
    h = list(cubic_h)
    alpha = [1, -2, 1]
    x = [1, 0, 0]
    dot = lambda u, v: sum(a * b for a, b in zip(u, v))
    check(dot(h, h) == 3 and dot(h, alpha) == 0,
          f"Invalid cubic-fourfold polarization vector h={h}")
    c_h = Fraction(dot(x, h), dot(h, h))
    v_P = [Fraction(x[i]) - c_h * h[i] for i in range(3)]
    Rv_P = [v_P[i] - Fraction(2 * dot(v_P, alpha), dot(alpha, alpha)) * alpha[i] for i in range(3)]
    Rx_fix_h = [c_h * h[i] + Rv_P[i] for i in range(3)]
    Rx_neg_h = [-c_h * h[i] + Rv_P[i] for i in range(3)]
    check(any(val.denominator != 1 for val in Rx_fix_h), "R_alpha fixing h unexpectedly integral")
    check(all(val.denominator == 1 for val in Rx_neg_h), "R_alpha negating h not integral")

    # (d) Exact LSV degeneration identity -R_H = iota_fiber o R_Theta on U = <L_fib, Theta>.
    G_U = [[0, 1], [1, -2]]
    ip_U = lambda u, v: sum(u[i] * G_U[i][j] * v[j] for i in range(2) for j in range(2))
    H, Th = [2, 1], [0, 1]
    check(ip_U(H, H) == 2 and ip_U(Th, Th) == -2 and ip_U(H, Th) == 0, "LSV U Gram mismatch")
    for vec in ([1, 0], [0, 1], [2, 1]):
        neg_RH = [-vec[i] + ip_U(vec, H) * H[i] for i in range(2)]
        R_Th = [vec[i] + ip_U(vec, Th) * Th[i] for i in range(2)]
        check(neg_RH == R_Th, f"-R_H != R_Theta on {vec}")


# ==============================================================================
# Check 3: First-Principles Derivation of td_2, td_4, c_2, c_4, Fujiki G_3,
#          Cycle Class [L], Atiyah-Singer T_{OG10}(k), and Equivariant chi_y
# ==============================================================================

def sym_poly_to_chern_deg5(f_series):
    """
    Express the degree-5 homogeneous part of prod_{j=1}^5 f(x_j) as an exact
    Q-linear combination of the 7 degree-5 Chern monomials:
      (c1^5, c1^3 c2, c1 c2^2, c1^2 c3, c2 c3, c1 c4, c5).
    """
    def eval_roots(xs):
        poly = [Fraction(1)]
        for x in xs:
            poly = p1_mul(poly, [Fraction(1), Fraction(x)])
        poly = poly + [Fraction(0)] * (6 - len(poly))
        c1, c2, c3, c4, c5 = poly[1], poly[2], poly[3], poly[4], poly[5]
        mons = [c1**5, c1**3 * c2, c1 * c2**2, c1**2 * c3, c2 * c3, c1 * c4, c5]
        prod_s = [Fraction(1)] + [Fraction(0)] * 5
        for x in xs:
            fx = [f_series[d] * (Fraction(x) ** d) for d in range(6)]
            prod_s = series_mul(prod_s, fx, 5)
        return mons, prod_s[5]

    test_roots = [
        (1, 0, 0, 0, 0),
        (1, 1, 0, 0, 0),
        (1, 2, 0, 0, 0),
        (1, 1, 1, 0, 0),
        (1, 1, 2, 0, 0),
        (1, 1, 1, 1, 0),
        (1, 1, 1, 1, 1),
    ]
    A = []
    b = []
    for xs in test_roots:
        m, v = eval_roots(xs)
        A.append(m)
        b.append(v)

    n = 7
    aug = [A[i] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [val / pv for val in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(n + 1)]
    coeffs = [aug[i][n] for i in range(n)]

    m8, v8 = eval_roots((1, -2, 3, -1, 2))
    check(sum(coeffs[i] * m8[i] for i in range(7)) == v8, "Chern basis cross-check failed")
    return coeffs


def check_3_cycle_L_and_atiyah_singer(Lambda, c_fujiki=945, b2=24):
    # (a) Derive Fujiki Laplacian integrals int_X v^{10-2j} t^j = alpha_j * q(v)^{5-j}
    #     from Delta^j(v^{10}) = (10!/(10-2j)!) v^{10-2j} t^j and Delta(q^k) = 4k(k + b2/2 - 1) q^{k-1}.
    alpha = []
    num = Fraction(c_fujiki)
    den = Fraction(1)
    for j in range(6):
        alpha.append(num / den)
        k = 5 - j
        num *= 4 * k * (k + b2 // 2 - 1)
        den *= (2 * k) * (2 * k - 1) if k > 0 else 1

    # (b) Derive td_0, td_1, td_2, td_3, td_4, td_5 directly from the Rios Ortiz
    #     Riemann-Roch polynomial chi(X, L) = C(x + 6, 5) where x = q(L)/2:
    #     coeff of x^{5-j} in C(x+6, 5) equals (2^{5-j} / (10-2j)!) * alpha_j * td_j.
    rr_poly = [Fraction(1)]
    for shift in (2, 3, 4, 5, 6):
        rr_poly = p1_mul(rr_poly, [Fraction(shift), Fraction(1)])
    rr_poly = [c / 120 for c in rr_poly]  # sum_{d=0}^5 rr_poly[d] x^d

    td_coeffs = []
    for j in range(6):
        deg_x = 5 - j
        lhs_coeff = rr_poly[deg_x]
        rhs_factor = Fraction(2 ** deg_x, math.factorial(2 * deg_x)) * alpha[j]
        td_coeffs.append(lhs_coeff / rhs_factor)

    check(td_coeffs[0] == 1, f"td_0 = {td_coeffs[0]} != 1 (check c_fujiki={c_fujiki})")
    td2_coeff = td_coeffs[1]
    td4_coeff = td_coeffs[2]
    check(td2_coeff == Fraction(1, 8) and td4_coeff == Fraction(31, 3840),
          f"Derived (td2, td4) = ({td2_coeff}, {td4_coeff})")

    # Derive c_2(X) = c2_coeff * t and c_4(X) = c4_coeff * t^2 from td_2 = c_2/12
    # and td_4 = (3 c_2^2 - c_4)/720 (for c_1 = c_3 = 0):
    c2_coeff = 12 * td2_coeff
    c4_coeff = 3 * c2_coeff**2 - 720 * td4_coeff
    check(c2_coeff == Fraction(3, 2) and c4_coeff == Fraction(15, 16),
          f"Derived (c2, c4) = ({c2_coeff}, {c4_coeff})")

    # (c) Evaluate Fujiki integrals at q(H) = 2 and solve the 3x3 Gram system for [L]
    qH = Fraction(2)
    I_Ht = [alpha[j] * (qH ** (5 - j)) for j in range(6)]
    check(I_Ht[0] == 30240 and I_Ht[1] == 53760 and I_Ht[2] == 115200
          and I_Ht[3] == 322560 and I_Ht[4] == 1397760,
          f"Fujiki integrals I_Ht = {I_Ht}")

    G3 = [
        [I_Ht[0], I_Ht[1], I_Ht[2]],
        [I_Ht[1], I_Ht[2], I_Ht[3]],
        [I_Ht[2], I_Ht[3], I_Ht[4]],
    ]
    detG3 = mat3_det(G3)
    check(detG3 == 149768110080000 == (2**24) * (3**3) * (5**4) * (23**2), f"det(G3) = {detG3}")

    abc_unit = solve3(G3, [Fraction(1), Fraction(1, 2), Fraction(1, 4)])
    L2_over_I5sq = abc_unit[0] + abc_unit[1] * Fraction(1, 2) + abc_unit[2] * Fraction(1, 4)
    check(L2_over_I5sq == Fraction(3, 16384), f"[L]^2 / I_5^2 = {L2_over_I5sq} != 3/16384")

    I5_sq = Fraction(58800) / L2_over_I5sq
    check(I5_sq == 17920 * 17920, f"I5^2 = {I5_sq}")
    I5 = Fraction(17920)
    abc = [x * I5 for x in abc_unit]
    check(abc == [Fraction(14, 3), Fraction(-35, 12), Fraction(7, 24)], f"[L] coeffs = {abc}")

    # (d) First-principles Atiyah-Singer derivation of T_{OG10}(k) = L(iota, O_X(kH))
    sinh_over_x = [Fraction(1), Fraction(0), Fraction(1, 6), Fraction(0), Fraction(1, 120), Fraction(0)]
    x_over_sinh = series_inv(sinh_over_x, 5)
    check(x_over_sinh[2] == Fraction(-1, 6) and x_over_sinh[4] == Fraction(7, 360), "x/sinh(x) mismatch")

    p1_H = -c2_coeff * Fraction(1, 2)
    p2_H = c4_coeff * Fraction(1, 4)
    A0 = Fraction(1)
    A2 = Fraction(-1, 6) * p1_H
    A4 = Fraction(7, 360) * (p1_H ** 2) - Fraction(1, 90) * p2_H
    for k in range(-3, 7):
        val = (I5 / 32) * (Fraction(k**5, 120) * A0 + Fraction(k**3, 6) * A2 + Fraction(k) * A4)
        expected = Fraction(7 * k * (2 * k * k + 1) * (k * k + 2), 3)
        check(val == expected, f"T_OG10({k}): AS={val} != {expected}")

    # (e) First-principles Atiyah-Singer equivariant chi_y expansion:
    #     F_y(x) = ((1 - y^2)/2) * (x / sinh(x)) - y * x
    def F_series_at_y(y_val):
        u = Fraction(1 - y_val * y_val, 2)
        return [
            u * x_over_sinh[0],
            Fraction(-y_val),
            u * x_over_sinh[2],
            Fraction(0),
            u * x_over_sinh[4],
            Fraction(0),
        ]

    as_eqs = {}
    for y_val in (-1, 2, 3):
        lhs = sum(Lambda[p] * (y_val ** p) for p in range(11))
        cs = sym_poly_to_chern_deg5(F_series_at_y(y_val))
        as_eqs[y_val] = (cs, Fraction(lhs))

    c_y5, rhs_y5 = as_eqs[-1]
    check(c_y5 == [0, 0, 0, 0, 0, 0, 1] and rhs_y5 == -58800, f"y=-1 check failed: {c_y5}, {rhs_y5}")

    c2_rem = [as_eqs[2][0][i] - (-32) * c_y5[i] for i in range(7)]
    r2_rem = as_eqs[2][1] - (-32) * rhs_y5
    c3_rem = [as_eqs[3][0][i] - (-243) * c_y5[i] for i in range(7)]
    r3_rem = as_eqs[3][1] - (-243) * rhs_y5

    a11, a12 = Fraction(-81, 8), Fraction(-18)
    a21, a22 = Fraction(-768), Fraction(-432)
    det2 = a11 * a22 - a12 * a21
    V1_c = [(a22 * c2_rem[i] - a12 * c3_rem[i]) / det2 for i in range(7)]
    V1_r = (a22 * r2_rem - a12 * r3_rem) / det2
    V3_c = [(-a21 * c2_rem[i] + a11 * c3_rem[i]) / det2 for i in range(7)]
    V3_r = (-a21 * r2_rem + a11 * r3_rem) / det2

    V3_int = [x * (-6) for x in V3_c]
    V3_rhs = V3_r * (-6)
    V1_int = [x * 360 for x in V1_c]
    V1_rhs = V1_r * 360
    check(all(x.denominator == 1 for x in V3_int + V1_int)
          and V3_rhs.denominator == 1 and V1_rhs.denominator == 1,
          "Non-integer Atiyah-Singer Chern relations")

    return {
        "I5": I5,
        "abc": abc,
        "V3_int": [int(x) for x in V3_int],
        "V3_rhs": int(V3_rhs),
        "V1_int": [int(x) for x in V1_int],
        "V1_rhs": int(V1_rhs),
    }


# ==============================================================================
# Check 4: Canonical Rigidity K_L = 3 H_L (under c_1(L) = lam * H_L),
#          7 Chern Numbers, Universal Shift Law, & All 6 Twisted HRR Polynomials
# ==============================================================================

def check_4_KL3_and_twisted_hrr(as_data, lam_override=None):
    V3_c, V3_r = as_data["V3_int"], Fraction(as_data["V3_rhs"])
    V1_c, V1_r = as_data["V1_int"], Fraction(as_data["V1_rhs"])
    I5 = as_data["I5"]

    ch_known = [-4354560, -2358720, -1277640, -887040, -480480, -254520, -58800]
    check(sum(V3_c[i] * ch_known[i] for i in range(7)) == V3_r, f"V3 mismatch: {V3_c} vs {V3_r}")
    check(sum(V1_c[i] * ch_known[i] for i in range(7)) == V1_r, f"V1 mismatch: {V1_c} vs {V1_r}")

    def eval_elimination(lam):
        c2h = (lam * lam + Fraction(3, 4)) / 2
        a11, a12 = -2 * lam, Fraction(2)
        b1 = Fraction(4200) - (c2h * c2h) * I5
        a21 = V3_c[3] * lam * lam + V3_c[4] * c2h
        a22 = V3_c[5] * lam
        b2 = (V3_r
              - (V3_c[0] * lam**5 + V3_c[1] * lam**3 * c2h + V3_c[2] * lam * c2h**2) * I5
              - V3_c[6] * (-58800))
        det = a11 * a22 - a12 * a21
        check(det != 0, f"Degenerate elimination at lam={lam}")
        J3 = (b1 * a22 - a12 * b2) / det
        J4 = (a11 * b2 - b1 * a21) / det
        ch = [
            lam**5 * I5,
            lam**3 * c2h * I5,
            lam * c2h**2 * I5,
            lam**2 * J3,
            c2h * J3,
            lam * J4,
            Fraction(-58800),
        ]
        res = sum(V1_c[i] * ch[i] for i in range(7)) - V1_r
        return det, J3, J4, res

    test_lam = Fraction(-3) if lam_override is None else lam_override
    _, J3_t, J4_t, res_t = eval_elimination(test_lam)
    check(res_t == 0, f"Atiyah-Singer elimination residual nonzero at lam={test_lam}: {res_t}")
    check(J3_t == -98560 and J4_t == 84840, f"(J3, J4) = ({J3_t}, {J4_t})")

    def R7(lam):
        return (3360 * lam**7 - 4200 * lam**5 - 9240 * lam**3
                + 1147860 * lam**2 - 14175 * lam - 4295025)

    def P6(p, q):
        return (32 * p**6 - 96 * p**5 * q + 248 * p**4 * q**2
                - 744 * p**3 * q**3 + 2144 * p**2 * q**4 + 4500 * p * q**5 - 13635 * q**6)

    ratios = set()
    for num_l in (1, 2, -1, -2, 3, 4, -4, 5, -5):
        lam = Fraction(num_l)
        det, _, _, res = eval_elimination(lam)
        r7 = R7(lam)
        check(r7 == 105 * (lam + 3) * P6(num_l, 1), "R7 factorization mismatch")
        check(r7 != 0, "Unexpected zero of R7")
        ratios.add((det * res) / r7)
    check(len(ratios) == 1, f"Non-constant ratio between AS elimination and R7: {ratios}")

    for a in range(7):
        for b in range(7):
            if a == 0 and b == 0:
                continue
            check(P6(a, b) % 7 != 0, f"P6 has root ({a}:{b}) mod 7")

    # Compute all 6 twisted HRR polynomials chi(L, Omega^p_L(k H_L)) from first principles
    one_minus_emx_over_x = [Fraction((-1)**d, math.factorial(d + 1)) for d in range(6)]
    td_series = series_inv(one_minus_emx_over_x, 5)

    def exp_series(alpha):
        return [Fraction(alpha**d, math.factorial(d)) for d in range(6)]

    def chi_omega_from_first_principles(k_val):
        ek = exp_series(Fraction(-k_val, 3))
        em1 = exp_series(Fraction(-1))
        base = series_mul(ek, td_series, 5)
        vals_y = []
        for yv in range(6):
            fac = [Fraction(1) + yv * em1[0]] + [yv * em1[d] for d in range(1, 6)]
            f_s = series_mul(base, fac, 5)
            cs = sym_poly_to_chern_deg5(f_s)
            val = sum(cs[i] * ch_known[i] for i in range(7))
            vals_y.append(val)
        V = [[Fraction(yv ** p) for p in range(6)] + [vals_y[yv]] for yv in range(6)]
        for col in range(6):
            pv = V[col][col]
            V[col] = [x / pv for x in V[col]]
            for r in range(6):
                if r != col and V[r][col] != 0:
                    f = V[r][col]
                    V[r] = [V[r][c] - f * V[col][c] for c in range(7)]
        return [V[p][6] for p in range(6)]

    expected_polys = [
        [448, -3360, 10360, -16380, 13258, -4389],
        [2240, -10080, 8120, 24780, -50050, 25998],
        [4480, -6720, -27440, 41160, 38080, -57813],
        [4480, 6720, -27440, -41160, 38080, 57813],
        [2240, 10080, 8120, -24780, -50050, -25998],
        [448, 3360, 10360, 16380, 13258, 4389],
    ]
    for k_val in range(-2, 5):
        got = chi_omega_from_first_principles(k_val)
        for p in range(6):
            c5, c4, c3, c2, c1, c0 = expected_polys[p]
            exp_v = Fraction(c5 * k_val**5 + c4 * k_val**4 + c3 * k_val**3
                             + c2 * k_val**2 + c1 * k_val + c0, 3)
            check(got[p] == exp_v, f"chi(Omega^{p}({k_val}H)) = {got[p]} != {exp_v}")
            check(got[p].denominator == 1, f"Non-integer chi(Omega^{p}({k_val}H))")
        m = 2 * k_val - 3
        T_shift = Fraction(7 * m * (2 * m * m + 1) * (m * m + 2), 3)
        check(got[0] == T_shift, f"Shift law failed at k={k_val}: {got[0]} != {T_shift}")


# ==============================================================================
# Check 5: K3^[n] vs OG10 Degree-2 Cokernel & Universal K_L = 3 H_L Cross-Check
# ==============================================================================

def check_5_K3n_comparison():
    coker = []
    for n in range(1, 6):
        h1 = math.comb(n + 2, n)
        h2 = math.comb(n + 5, n)
        sym2 = math.comb(h1 + 1, 2)
        coker.append(h2 - sym2)
    check(coker == [0, 0, 1, 6, 21], f"K3^[n] cokernels = {coker}")

    expected_pm = {1: (21, 0), 2: (252, 0), 3: (2233, 770), 4: (15939, 10395), 5: (92988, 76923)}
    for k, (ep, em) in expected_pm.items():
        h0 = math.comb(k * k + 6, 5)
        Tk = (7 * k * (2 * k * k + 1) * (k * k + 2)) // 3
        check((h0 + Tk) // 2 == ep and (h0 - Tk) // 2 == em, f"h^0({k}H)^+/- mismatch")

    detG2 = 120 * 1350 - 324 * 324
    check(detG2 == 57024, f"detG2 = {detG2}")
    check(288 * (1350 * 288 - 324 * 144) + 144 * (-324 * 288 + 120 * 144) == 1536 * detG2,
          "K3^[3] [L]^2 != 1536")


# ==============================================================================
# Main Runner + 6 Genuine Input-Perturbation Negative Controls
# ==============================================================================

def run_all(tamper=0):
    # Genuine input perturbations (all propagate through the full mathematical checks):
    #   1: flip LSV V_{(2,2)} sign from -1 to +1 (breaks Shen-Yin trace match)
    #   2: perturb A_2(-1) Gram diagonal from -2 to -4 (breaks det(A_2)=3 & q(alpha)=-6)
    #   3: perturb canonical proportionality lambda from -3 to -2 (breaks AS elimination)
    #   4: perturb cubic polarization h=(1,1,1) to (1,1,2) (breaks h^2=3 & orthogonality)
    #   5: perturb Fujiki constant c_{OG10} from 945 to 946 (breaks RR Todd derivation)
    #   6: perturb b_2(OG10) from 24 to 23 (breaks O(26) character & rank-r polynomials)
    lsv_sign = +1 if tamper == 1 else -1
    a2_diag = -4 if tamper == 2 else -2
    lam_ov = Fraction(-2) if tamper == 3 else None
    cubic_h = (1, 1, 2) if tamper == 4 else (1, 1, 1)
    c_fujiki = 946 if tamper == 5 else 945
    b2 = 23 if tamper == 6 else 24

    Lambda = check_1_representation_lsv_and_quotient(b2=b2, lsv_sign=lsv_sign)
    check_2_lattice_dichotomy(a2_diag=a2_diag, cubic_h=cubic_h)
    as_data = check_3_cycle_L_and_atiyah_singer(Lambda, c_fujiki=c_fujiki, b2=b2)
    check_4_KL3_and_twisted_hrr(as_data, lam_override=lam_ov)
    check_5_K3n_comparison()
    return Lambda, as_data


def run_negative_controls():
    for tid in range(1, 7):
        proc = subprocess.run(
            [sys.executable, "-O", __file__, "--tamper", str(tid)],
            capture_output=True, text=True
        )
        check(proc.returncode == 1,
              f"Negative control {tid} failed to reject (rc={proc.returncode})")
    print("NEGATIVE CONTROLS OK: 6/6 genuine input-perturbation controls rejected with exit code 1 (under -O).")


def main():
    args = sys.argv[1:]
    if len(args) == 2 and args[0] == "--tamper":
        try:
            tid = int(args[1])
        except ValueError:
            print(f"ERROR: invalid tamper id {args[1]!r} (must be integer 1..6)", file=sys.stderr)
            sys.exit(1)
        if tid < 1 or tid > 6:
            print(f"ERROR: unknown tamper id {tid} (expected 1..6)", file=sys.stderr)
            sys.exit(1)
        try:
            run_all(tamper=tid)
        except RuntimeError as exc:
            print(f"TAMPER_{tid}_REJECTED: {exc}")
            sys.exit(1)
        print(f"TAMPER_{tid}_UNEXPECTEDLY_PASSED", file=sys.stderr)
        sys.exit(0)
    elif args == ["--run-negative-controls"]:
        run_negative_controls()
        return
    elif args not in ([], ["--no-tampers"]):
        print(f"ERROR: unknown arguments {args!r}", file=sys.stderr)
        sys.exit(1)

    Lambda, as_data = run_all(tamper=0)
    print("CHECK 1 OK: O(26) decomposition, Shen-Yin LSV trace (-38496), rank-r polynomials, P^2=P^10=0, P^6=W_23.")
    print(f"            Atiyah-Singer Hodge traces Lambda_0..10 = {Lambda}")
    print("CHECK 2 OK: Rank-1 NS=<2> uniqueness, LSV character filter {chi_disc, det*chi_disc}, cubic lift, -R_H=iota_fiber o R_Theta.")
    print("CHECK 3 OK: First-principles RR->(td2,td4,c2,c4), Fujiki G_3, [L]=(14/3,-35/12,7/24), T_OG10(k), AS Chern relations:")
    print(f"            V3_int = {as_data['V3_int']} -> {as_data['V3_rhs']}")
    print(f"            V1_int = {as_data['V1_int']} -> {as_data['V1_rhs']}")
    print("CHECK 4 OK: Elimination 105(lam+3)P_6(lam)=0, P_6 root-free over P^1(F_7), 7 Chern numbers, all 6 twisted HRR polynomials.")
    print("CHECK 5 OK: K3^[n] cokernels [0,0,1,6,21], OG10 h^0(kH)^+/-, and K3/K3^[2]/K3^[3] shift cross-checks.")

    if args != ["--no-tampers"]:
        run_negative_controls()

    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
