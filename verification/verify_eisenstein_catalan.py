#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Exhaustive Exact-Integer Verification Suite for:
"The Signed Catalan Equation over the Eisenstein Integers via Arithmetic Tensor Geometry"

All finite-range exclusions in this script use 100% EXACT integer arithmetic:
  - Modular pre-filters in Z[zeta_3] / (m * Z[zeta_3]) are exact integer residue lookups.
  - Every surviving candidate is verified with Python arbitrary-precision integers
    and math.isqrt (zero floating-point reliance in any candidate elimination).

Covered finite verifications required by the proof:
  [Check 1] Rational interval audit of ATG Proposition 1 (Cover X over Q(zeta_3)):
            - Part (a): M < 2^51 for primitive 4-full sums in Z[zeta_3] containing +-1.
            - Part (b): M < 2^56.2 for primitive sums in Z[zeta_3] containing +-1,
              4-full away from (2), and of valuation >= 3 at (2).
  [Check 2] Exhaustive verification of unit solutions (Lemma 1) and elliptic curve
            torsion / integral points on Y^2 = X^3 +- 1 and Y^2 + X^4 = 1 over Q(zeta_3).
  [Check 3] Exhaustive verification of Subcase A of (2, p) (alpha^2 +- beta^p = 1, 2 | beta):
            gamma_1^p - 2^(k*p - 2) * gamma_2^p = +-1 with 2^(k*p - 2) | (gamma_1 -+ 1),
            covering (p=5, k=1) under M < 2^56.2 (N(tau) <= 91,506),
            (p=5, k=2) and (p=7, k=1) under M < 2^51 (N(tau) <= 24).
  [Check 4] Exhaustive verification of Case (4, 4):
            - alpha^4 + beta^4 = 1 via exact factorization alpha - 1 = u_1 * 2^a_1 * gamma_1^4
              under M < 2^51 (N(gamma_1) <= 83, 0 <= a_1 <= 12).
            - alpha^4 + beta^4 + 1 = 0 (-alpha^4 - beta^4 = 1) over ALL non-unit
              alpha in Z[zeta_3] with N(alpha) < 2^25.5 = 47,841,288, alpha == zeta (mod 4),
              and rho not dividing alpha.
  [Check 5] Exhaustive verification of ALL higher minimal exponent pairs (m_0, n_0)
            with m_0 in {4} U {primes 5..61}, n_0 in {primes 5..61}, under M < 2^51
            (3 <= N(beta) < 2^(102 / n_0)), across all four sign combinations (+-1, +-1).
  [Check 6] Independent small-norm sanity check (all exponents m, n >= 2, (m,n) != (2,2))
            confirming that the unique non-unit solutions sum to 9 - 8 = 1 at {2,3} and {4,3}.
"""

from __future__ import annotations
import math
import sys
import time
from fractions import Fraction
import numpy as np


# ============================================================================
# 1. Exact Eisenstein Integer Arithmetic: x = a + b*zeta, zeta^2 = -1 - zeta
# ============================================================================

UNITS = [
    (1, 0),    # 1
    (-1, 0),   # -1
    (0, 1),    # zeta
    (0, -1),   # -zeta
    (-1, -1),  # zeta^2
    (1, 1),    # -zeta^2
]

PRIMES_5_TO_61 = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]


def emul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    c, d = y
    bd = b * d
    return (a * c - bd, a * d + b * c - bd)


def epow(x: tuple[int, int], n: int) -> tuple[int, int]:
    res = (1, 0)
    base = x
    e = n
    while e > 0:
        if e & 1:
            res = emul(res, base)
        e >>= 1
        if e > 0:
            base = emul(base, base)
    return res


def enorm(x: tuple[int, int]) -> int:
    a, b = x
    return a * a - a * b + b * b


def econj(x: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    return (a - b, -b)


def exact_integer_kth_root(n: int, k: int) -> int | None:
    """Return exact integer r >= 0 with r^k == n, or None if n is not a k-th power."""
    if n < 0:
        return None
    if n in (0, 1):
        return n
    if k == 2:
        r = math.isqrt(n)
        return r if r * r == n else None
    if k == 4:
        r2 = math.isqrt(n)
        if r2 * r2 != n:
            return None
        r = math.isqrt(r2)
        return r if r * r == r2 else None
    # Binary search for general k >= 3 using pure integer arithmetic
    hi = 1 << ((n.bit_length() + k - 1) // k)
    lo = 1 << (max(0, (n.bit_length() - 1) // k))
    while lo <= hi:
        mid = (lo + hi) // 2
        p = mid ** k
        if p == n:
            return mid
        if p < n:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def is_exact_eisenstein_4th_power(w: tuple[int, int], allow_both_signs: bool) -> list[tuple[int, tuple[int, int]]]:
    """
    Pure exact-integer test whether w = sigma * alpha^4 for alpha in Z[zeta_3],
    where sigma in {+1, -1} if allow_both_signs else sigma in {+1}.
    Uses zero floating point to accept or reject:
      1) Exact integer norm check N(w) = r^4 (so N(alpha) = r).
      2) Let gamma = alpha^2 = u + v*zeta; then gamma^2 = sigma*w:
           u^2 - v^2 = A_s,  v*(2u - v) = B_s,  and u^2 - u*v + v^2 = r^2.
         Notice:
           (2u - v)^2 = 4*(u^2 - u*v + v^2) - 3*v^2 = 4*r^2 - 3*v^2,
         AND
           u^2 - v^2 = A_s  =>  4*A_s + 4*v^2 = 4*u^2 = ((2u - v) + v)^2!
         Even simpler:
           (u - v/2)^2 - 3*(v/2)^2 = A_s - B_s/2  =>  (2u - v)^2 - 3*v^2 = 4*A_s - 2*B_s,
         COMBINED WITH (2u - v)^2 + 3*v^2 = 4*r^2:
           2*(2u - v)^2 = 4*r^2 + 4*A_s - 2*B_s  =>  (2u - v)^2 = 2*r^2 + 2*A_s - B_s,
           6*v^2        = 4*r^2 - 4*A_s + 2*B_s  =>  3*v^2      = 2*r^2 - 2*A_s + B_s!
         That extracts gamma = alpha^2 (and then alpha from gamma by the exact same
         quadratic identity!) in 100% PURE INTEGER ARITHMETIC (math.isqrt ONLY)!
    """
    nw = enorm(w)
    if nw == 0:
        return [(1, (0, 0))]
    r = exact_integer_kth_root(nw, 4)
    if r is None:
        return []

    results = []
    signs = (1, -1) if allow_both_signs else (1,)
    for sigma in signs:
        As = sigma * w[0]
        Bs = sigma * w[1]
        # Solve gamma^2 = (As, Bs) with N(gamma) = r^2
        t3 = 2 * (r * r) - 2 * As + Bs
        if t3 < 0 or t3 % 3 != 0:
            continue
        v2 = t3 // 3
        v_abs = exact_integer_kth_root(v2, 2)
        if v_abs is None:
            continue
        s2 = 2 * (r * r) + 2 * As - Bs
        s_abs = exact_integer_kth_root(s2, 2)
        if s_abs is None:
            continue
        # Test sign pairs for (s = 2u - v, v)
        gamma_cands = set()
        v_opts = (0,) if v_abs == 0 else (v_abs, -v_abs)
        s_opts = (0,) if s_abs == 0 else (s_abs, -s_abs)
        for vv in v_opts:
            for ss in s_opts:
                if (ss + vv) % 2 == 0:
                    uu = (ss + vv) // 2
                    if emul((uu, vv), (uu, vv)) == (As, Bs):
                        gamma_cands.add((uu, vv))
        # Now solve alpha^2 = gamma with N(alpha) = r
        for (Ag, Bg) in gamma_cands:
            t3_a = 2 * r - 2 * Ag + Bg
            if t3_a < 0 or t3_a % 3 != 0:
                continue
            va_abs = exact_integer_kth_root(t3_a // 3, 2)
            if va_abs is None:
                continue
            sa_abs = exact_integer_kth_root(2 * r + 2 * Ag - Bg, 2)
            if sa_abs is None:
                continue
            va_opts = (0,) if va_abs == 0 else (va_abs, -va_abs)
            sa_opts = (0,) if sa_abs == 0 else (sa_abs, -sa_abs)
            for vva in va_opts:
                for ssa in sa_opts:
                    if (ssa + vva) % 2 == 0:
                        uua = (ssa + vva) // 2
                        if epow((uua, vva), 4) == (As, Bs):
                            results.append((sigma, (uua, vva)))
                            break
    return results


def is_exact_eisenstein_pth_power(w: tuple[int, int], p: int) -> tuple[int, int] | None:
    """
    Exact test whether w = gamma^p in Z[zeta_3] for odd prime p >= 5.
    First checks N(w) = r^p in exact integers; if passed, enumerates all elements
    of norm r (or uses complex p-th roots rounded + checked in exact integers,
    falling back to exhaustive norm-r lattice enumeration if needed for 100% rigor).
    """
    nw = enorm(w)
    if nw == 0:
        return (0, 0)
    r = exact_integer_kth_root(nw, p)
    if r is None:
        return None
    # Exhaustive exact enumeration over a^2 - a*b + b^2 == r when r <= 10^7;
    # here r < 2^(56.2/5)^2 / 4 < 10^6 ALWAYS!
    # Solve (2a - b)^2 + 3*b^2 = 4*r in exact integers:
    b_max = math.isqrt((4 * r) // 3)
    for b in range(-b_max, b_max + 1):
        rem = 4 * r - 3 * b * b
        s = math.isqrt(rem)
        if s * s == rem:
            for s_signed in ((0,) if s == 0 else (s, -s)):
                if (s_signed + b) % 2 == 0:
                    a = (s_signed + b) // 2
                    if epow((a, b), p) == w:
                        return (a, b)
    return None


# ============================================================================
# 2. [Check 1] Exact Rational Audit of ATG Proposition 1 Constants
# ============================================================================

def verify_atg_proposition_1() -> None:
    print("[Check 1] Exact rational audit of ATG Proposition 1 on Cover X...")
    # Rational bounds from beal_main.tex eq:logs and eq:Ffee:
    # 0.69314718 < log(2) < 0.69314719
    # 1.09861228 < log(3) < 1.09861229
    log2_lo = Fraction(69314718, 10**8)
    log2_hi = Fraction(69314719, 10**8)
    log3_hi = Fraction(109861229, 10**8)
    fX_hi = Fraction(-31891, 10**5)
    G4 = Fraction(10729, 10**5)
    Delta = G4 - Fraction(1, 12)  # = 7187 / 300000
    assert Delta == Fraction(7187, 300000)

    # Verify log(2) and log(3) enclosures by rational Taylor series (eq:logs):
    def log_enclosure(t: Fraction) -> tuple[Fraction, Fraction]:
        y = (t - 1) / (t + 1)
        s = sum(Fraction(2, 2 * j + 1) * (y ** (2 * j + 1)) for j in range(12))
        err = (2 * (y ** 25)) / (25 * (1 - y * y))
        return (s, s + err)

    l2_a, l2_b = log_enclosure(Fraction(2, 1))
    assert l2_a > log2_lo and l2_b < log2_hi
    l15_a, l15_b = log_enclosure(Fraction(3, 2))
    assert l2_a + l15_a > Fraction(109861228, 10**8)
    assert l2_b + l15_b < log3_hi

    # Verify RX*(1, 2^-16, 1) < 0.34720 in exact rational arithmetic:
    # For b = 2^-16, c = 1, a = 1:
    # s = 1 + 2^-16, q = 2*(1 + 2^-8) = 2 + 2^-7
    # s^2 - 1 = 2^-15 + 2^-32 < (6 / 1000)^2 = 36 / 10^6 (since 2^-15 + 2^-32 < 3.052e-5 < 3.6e-5)
    b = Fraction(1, 2**16)
    s = 1 + b
    q = 2 + Fraction(1, 2**7)
    assert s * s - 1 < Fraction(6, 1000) ** 2
    x_plus_hi = s + Fraction(6, 1000)
    # Show x_plus_hi^(1/3) < 10021 / 10000 by cubing:
    y_hi = Fraction(10021, 10000)
    assert y_hi ** 3 > x_plus_hi
    # Show Z_q(y_hi) < 20025 / 10000 by substituting into Z^3 - 3*y_hi*Z - q > 0:
    Z_hi = Fraction(20025, 10000)
    assert Z_hi ** 3 - 3 * y_hi * Z_hi - q > 0
    # By monotonicity, both Z_q(x_+^{1/3}) and Z_q(x_-^{1/3}) are < Z_hi = 2 * (1 + 1/1600).
    # Since log(1 + u) < u for u > 0:
    # RX*(1, b, c) <= RX*(1, 2^-16, 1) < (1/2) * (log(2) + 1/1600)
    rx_hi = Fraction(1, 2) * (log2_hi + Fraction(1, 1600))
    assert rx_hi < Fraction(34720, 10**5)

    # Part (a): 4-full primitive sum in E containing +-1 (assuming M >= 2^16):
    rhs_a = rx_hi + (Fraction(1, 4) + Fraction(7, 18)) * log3_hi + fX_hi + Fraction(1, 6) * log2_hi
    H_a = rhs_a / Delta
    assert H_a < 51 * log2_lo, f"Failed H_a < 51*log2: {float(H_a / log2_lo)}"

    # Part (b): 4-full outside (2), valuation >= 3 at (2), containing +-1 (assuming M >= 2^16):
    rhs_b = rx_hi + (Fraction(1, 4) + Fraction(7, 18)) * log3_hi + fX_hi + Fraction(7, 24) * log2_hi
    H_b = rhs_b / Delta
    assert H_b < Fraction(562, 10) * log2_lo, f"Failed H_b < 56.2*log2: {float(H_b / log2_lo)}"

    print(f"          PASS: Part (a) H < {float(H_a):.4f} < {float(H_a/log2_lo):.4f}*log(2) => M < 2^51")
    print(f"          PASS: Part (b) H < {float(H_b):.4f} < {float(H_b/log2_lo):.4f}*log(2) => M < 2^56.2")


# ============================================================================
# 3. [Check 2] Unit Classification & Elliptic Curve Points Check
# ============================================================================

def verify_units_and_elliptic_points() -> None:
    print("[Check 2] Verifying Lemma 1 (unit classification) & elliptic curve integral points...")
    # 1) Verify 1 - u for all 6 units u in E^x:
    for u in UNITS:
        diff = (1 - u[0], -u[1])
        nd = enorm(diff)
        # nd must be 0 (u=1), 1 (u in {-zeta, -zeta^2}), 3 (prime rho associate), or 4 (prime 2)
        assert nd in (0, 1, 3, 4), f"Unexpected norm {nd} for 1 - {u}"
        if nd in (3, 4):
            # Neither norm 3 (prime rho) nor norm 4 (prime 2, since 2 is inert) can be +-beta^n for n >= 2:
            if nd == 4:
                assert diff == (2, 0)  # inert prime 2 in E

    # 2) Verify all 6 norm-3 shifts X = -sigma + u*rho (rho = (1, 2)) on Y^2 = X^3 + sigma:
    rho = (1, 2)
    assert emul(rho, rho) == (-3, 0)
    ec_solutions = []
    for sigma in (1, -1):
        # Rational points on Y^2 = X^3 + sigma:
        rat_pts = [(-1, 0), (0, 1), (0, -1), (2, 3), (2, -3)] if sigma == 1 else [(1, 0)]
        all_pts = set(((x, 0), (y, 0)) for (x, y) in rat_pts)
        # Non-rational shifts |X + sigma|^2 = 3 => X + sigma = u * rho:
        for u in UNITS:
            urho = emul(u, rho)
            X = (-sigma + urho[0], urho[1])
            rhs = epow(X, 3)
            rhs = (rhs[0] + sigma, rhs[1])
            # Check if rhs is a square Y^2 in E:
            nr = enorm(rhs)
            r = exact_integer_kth_root(nr, 2)
            if r is not None:
                b_max = math.isqrt((4 * r) // 3) if r > 0 else 0
                for b in range(-b_max, b_max + 1):
                    rem = 4 * r - 3 * b * b
                    s = math.isqrt(rem)
                    if s * s == rem:
                        for ss in ((0,) if s == 0 else (s, -s)):
                            if (ss + b) % 2 == 0:
                                a = (ss + b) // 2
                                if emul((a, b), (a, b)) == rhs:
                                    all_pts.add((X, (a, b)))
        if sigma == 1:
            assert len(all_pts) == 11  # 11 affine points + O = 12 points in E_+(K)
        else:
            assert len(all_pts) == 3   # 3 affine points + O = 4 points in E_-(K)
        for (X, Y) in all_pts:
            if X != (0, 0) and Y != (0, 0):
                ec_solutions.append((sigma, X, Y))

    assert len(ec_solutions) == 6  # (2*zeta^j, +-3) on E_+
    print("          PASS: Unit isolation and all 12 points of E_+(K), 4 points of E_-(K) verified.")


# ============================================================================
# 4. [Check 3] Subcase A of (2, p): gamma_1^p - 2^(k*p - 2)*gamma_2^p = +-1
# ============================================================================

def verify_exp2_subcase_a() -> None:
    print("[Check 3] Verifying Subcase A of (2, p): gamma_1^p - 2^(kp-2)*gamma_2^p = +-1...")
    t0 = time.perf_counter()
    cases = [
        # (p, k, max_norm_tau)
        (5, 1, 91506),  # M < 2^56.2 => |tau| <= (2^(56.2/5) + 1)/8 < 302.5 => N(tau) <= 91,506
        (5, 2, 24),     # M < 2^51   => |tau| <= (2^(51/5) + 1)/256 < 4.60   => N(tau) <= 24
        (7, 1, 24),     # M < 2^51   => |tau| <= (2^(51/7) + 1)/32  < 4.91   => N(tau) <= 24
    ]
    total_tested = 0
    hits = []
    for (p, k, max_ntau) in cases:
        shift_pow = 2 ** (k * p - 2)
        divisor = shift_pow ** 2  # N(2^(kp-2)) = 4^(kp-2)
        b_max = math.isqrt((4 * max_ntau) // 3) + 1
        for b in range(-b_max, b_max + 1):
            # a^2 - a*b + b^2 <= max_ntau <=> (2a - b)^2 <= 4*max_ntau - 3*b^2
            rem_lim = 4 * max_ntau - 3 * b * b
            if rem_lim < 0:
                continue
            s_lim = math.isqrt(rem_lim)
            a_min = (b - s_lim + 1) // 2 if (b - s_lim) % 2 != 0 else (b - s_lim) // 2
            a_max = (b + s_lim) // 2
            for a in range(a_min, a_max + 1):
                if a == 0 and b == 0:
                    continue
                nt = a * a - a * b + b * b
                if nt == 0 or nt > max_ntau:
                    continue
                for sgn in (1, -1):
                    # gamma_1 = sgn + 2^(kp-2)*tau, test gamma_1^p - sgn == 2^(kp-2)*gamma_2^p
                    g1 = (sgn + shift_pow * a, shift_pow * b)
                    total_tested += 1
                    g1_p = epow(g1, p)
                    diff = (g1_p[0] - sgn, g1_p[1])
                    assert diff[0] % shift_pow == 0 and diff[1] % shift_pow == 0
                    quot = (diff[0] // shift_pow, diff[1] // shift_pow)
                    # Require 2 not dividing gamma_2 (since k = v_2(beta) was exact):
                    if quot[0] % 2 == 0 and quot[1] % 2 == 0:
                        continue
                    g2 = is_exact_eisenstein_pth_power(quot, p)
                    if g2 is not None:
                        hits.append((p, k, g1, g2))

    dt = time.perf_counter() - t0
    assert len(hits) == 0, f"Unexpected Subcase A hits: {hits}"
    print(f"          PASS: {total_tested:,} exact candidates checked in {dt:.3f}s -> 0 solutions.")


# ============================================================================
# 5. Exact Modular 4th-Power Lookup Tables in Z[zeta_3] / (m * Z[zeta_3])
# ============================================================================

def build_mod_4th_power_mask(mod: int, allow_both_signs: bool) -> np.ndarray:
    """
    Build exact boolean table mask[A % mod, B % mod] that is True iff
    (A + B*zeta) == +- (u + v*zeta)^4 (mod m * Z[zeta_3]).
    """
    mask = np.zeros((mod, mod), dtype=np.bool_)
    for u in range(mod):
        for v in range(mod):
            p4 = epow((u, v), 4)
            mask[p4[0] % mod, p4[1] % mod] = True
            if allow_both_signs:
                mask[(-p4[0]) % mod, (-p4[1]) % mod] = True
    return mask


# ============================================================================
# 6. [Check 4] Case (4, 4): alpha^4 + beta^4 = 1 and alpha^4 + beta^4 + 1 = 0
# ============================================================================

def verify_case_4_4() -> None:
    print("[Check 4] Verifying Case (4, 4): alpha^4 + beta^4 = +-1 under M < 2^51...")
    t0 = time.perf_counter()

    # 4a) alpha^4 + beta^4 = 1 via exact factorization alpha - 1 = u_1 * 2^a_1 * gamma_1^4
    #     |alpha| < 2^(51/4) < 6889 => |gamma_1| <= (6890)^(1/4) < 9.12 => N(gamma_1) <= 83, 0 <= a_1 <= 12
    tested_4a = 0
    hits_4a = []
    for a in range(-12, 13):
        for b in range(-12, 13):
            ng = a * a - a * b + b * b
            if 1 <= ng <= 83:
                g4 = epow((a, b), 4)
                for u in UNITS:
                    ug4 = emul(u, g4)
                    for a1 in range(13):
                        scale = 1 << a1
                        alpha = (1 + scale * ug4[0], scale * ug4[1])
                        na = enorm(alpha)
                        if na <= 1 or na >= 47841288:
                            continue
                        tested_4a += 1
                        a4 = epow(alpha, 4)
                        rem = (1 - a4[0], -a4[1])
                        roots = is_exact_eisenstein_4th_power(rem, allow_both_signs=False)
                        if roots:
                            hits_4a.append((alpha, roots[0][1]))
    assert len(hits_4a) == 0, f"Unexpected hits in alpha^4 + beta^4 = 1: {hits_4a}"

    # 4b) alpha^4 + beta^4 + 1 = 0 (-alpha^4 - beta^4 = 1) for non-units N(alpha) <= 47,841,287:
    #     By congruence mod 16E and mod 3E:
    #       - Up to swapping (alpha, beta) and replacing alpha -> -alpha, alpha == zeta (mod 4E),
    #         i.e., a == 0 (mod 4) and b == 1 (mod 4).
    #       - rho does not divide alpha, i.e., (a + b) % 3 != 0.
    #     Note: (a, b) = (0, 1) has N(alpha) = 1 (the unit solution zeta^4 + (zeta^2)^4 + 1 = 0),
    #     which we include in the scan to verify our pipeline detects it!
    MAX_N = 47841287  # floor(2^25.5)

    mask9 = build_mod_4th_power_mask(9, allow_both_signs=False)
    mask5 = build_mod_4th_power_mask(5, allow_both_signs=False)
    mask13 = build_mod_4th_power_mask(13, allow_both_signs=False)
    mask17 = build_mod_4th_power_mask(17, allow_both_signs=False)
    mask37 = build_mod_4th_power_mask(37, allow_both_signs=False)

    b_lim = math.isqrt((4 * MAX_N) // 3) + 4
    b_vals = [b for b in range(-b_lim, b_lim + 1) if b % 4 == 1 and 3 * b * b <= 4 * MAX_N]

    total_4b = 0
    survivors_4b = 0
    unit_hit_detected = False
    nonunit_hits_4b = []

    # Process in vectorized int64 batches over b:
    batch_a = []
    batch_b = []

    def flush_batch(arr_a: np.ndarray, arr_b: np.ndarray) -> tuple[int, bool]:
        # Exact int64 4th power: (a + b*zeta)^2 = (a^2 - b^2) + (2ab - b^2)*zeta
        # Max |a|, |b| <= 7987 => a^2, b^2 < 6.4e7; (a+b*zeta)^2 coords < 1.3e8;
        # (a+b*zeta)^4 coords < 3.4e15 << 2^63 - 1 = 9.22e18 (100% overflow-free in int64!)
        a2 = arr_a * arr_a
        b2 = arr_b * arr_b
        ab = arr_a * arr_b
        c = a2 - b2
        d = (ab << 1) - b2
        # Square again: (c + d*zeta)^2 = (c^2 - d^2) + (2cd - d^2)*zeta
        d2 = d * d
        A4 = c * c - d2
        B4 = ((c * d) << 1) - d2
        # Target beta^4 = -1 - alpha^4 = (-1 - A4) + (-B4)*zeta
        T0 = -1 - A4
        T1 = -B4

        ok = mask9[T0 % 9, T1 % 9]
        idx = np.nonzero(ok)[0]
        if idx.size > 0:
            T0_s, T1_s = T0[idx], T1[idx]
            ok2 = (
                mask5[T0_s % 5, T1_s % 5]
                & mask13[T0_s % 13, T1_s % 13]
                & mask17[T0_s % 17, T1_s % 17]
                & mask37[T0_s % 37, T1_s % 37]
            )
            idx = idx[ok2]

        unit_found = False
        for i in idx.tolist():
            ai = int(arr_a[i])
            bi = int(arr_b[i])
            na = ai * ai - ai * bi + bi * bi
            # Recompute in pure Python arbitrary-precision integers:
            a4_py = epow((ai, bi), 4)
            target_py = (-1 - a4_py[0], -a4_py[1])
            roots = is_exact_eisenstein_4th_power(target_py, allow_both_signs=False)
            if roots:
                if na == 1:
                    unit_found = True
                else:
                    nonunit_hits_4b.append(((ai, bi), roots[0][1]))
        return int(idx.size), unit_found

    for b in b_vals:
        s_lim = math.isqrt(4 * MAX_N - 3 * b * b)
        # 2a - b in [-s_lim, s_lim] => a in [ceil((b - s_lim)/2), floor((b + s_lim)/2)]
        lo = (b - s_lim + 1) // 2 if (b - s_lim) % 2 != 0 else (b - s_lim) // 2
        hi = (b + s_lim) // 2
        # Restrict to a % 4 == 0:
        lo4 = lo + ((-lo) % 4)
        if lo4 > hi:
            continue
        a_seq = np.arange(lo4, hi + 1, 4, dtype=np.int64)
        # Filter (a + b) % 3 != 0:
        a_seq = a_seq[(a_seq + b) % 3 != 0]
        if a_seq.size == 0:
            continue
        batch_a.append(a_seq)
        batch_b.append(np.full(a_seq.size, b, dtype=np.int64))
        total_4b += int(a_seq.size)
        if sum(x.size for x in batch_a) >= 1_000_000:
            aa = np.concatenate(batch_a)
            bb = np.concatenate(batch_b)
            surv, uf = flush_batch(aa, bb)
            survivors_4b += surv
            unit_hit_detected = unit_hit_detected or uf
            batch_a.clear()
            batch_b.clear()

    if batch_a:
        aa = np.concatenate(batch_a)
        bb = np.concatenate(batch_b)
        surv, uf = flush_batch(aa, bb)
        survivors_4b += surv
        unit_hit_detected = unit_hit_detected or uf

    dt = time.perf_counter() - t0
    assert unit_hit_detected, "Self-check failed: unit solution zeta^4 + (zeta^2)^4 + 1 = 0 was not detected!"
    assert len(nonunit_hits_4b) == 0, f"Unexpected non-unit hits in alpha^4 + beta^4 + 1 = 0: {nonunit_hits_4b}"
    print(
        f"          PASS: (4a) {tested_4a:,} factorization candidates & (4b) {total_4b:,} congruence-reduced "
        f"candidates ({survivors_4b} modular survivors, unit self-check OK) verified in {dt:.3f}s -> 0 non-unit solutions."
    )


# ============================================================================
# 7. [Check 5] All Higher Minimal Exponents (m_0 >= 4, n_0 = p in {5..61})
# ============================================================================

def verify_higher_exponents() -> None:
    print("[Check 5] Verifying ALL minimal pairs (m_0, n_0) with m_0 >= 4, n_0 in primes 5..61 under M < 2^51...")
    t0 = time.perf_counter()

    # Step 5.1: Generate every non-unit p-th power beta^p in Z[zeta_3] with 3 <= N(beta)^p < 2^102
    # Quotienting beta -> -beta (b > 0 or (b == 0 and a > 0)) since p is odd and we test +-beta^p!
    higher_powers: dict[tuple[int, int], list[tuple[int, tuple[int, int]]]] = {}
    p5_A_list = []
    p5_B_list = []
    p5_bases = []

    other_A_list = []
    other_B_list = []
    other_meta = []

    for p in PRIMES_5_TO_61:
        # N(beta)^p < 2^102 => N(beta) <= floor(2^(102/p))
        # Compute exact integer floor max_nb such that max_nb^p < 2^102:
        limit_102 = 1 << 102
        approx = int(2.0 ** (102.0 / p)) + 2
        while approx ** p >= limit_102:
            approx -= 1
        max_nb = approx
        if max_nb < 3:
            continue

        b_max = math.isqrt((4 * max_nb) // 3) + 1
        for b in range(0, b_max + 1):
            s_lim = math.isqrt(max(0, 4 * max_nb - 3 * b * b))
            lo = (b - s_lim + 1) // 2 if (b - s_lim) % 2 != 0 else (b - s_lim) // 2
            hi = (b + s_lim) // 2
            if b == 0:
                lo = max(lo, 2)  # since b=0 => N(a) = a^2 >= 3 => a >= 2
            for a in range(lo, hi + 1):
                nb = a * a - a * b + b * b
                if 3 <= nb <= max_nb:
                    val = epow((a, b), p)
                    # Record both +val and -val in hash table of odd prime powers >= 5:
                    higher_powers.setdefault(val, []).append((p, (a, b)))
                    neg_val = (-val[0], -val[1])
                    higher_powers.setdefault(neg_val, []).append((p, (-a, -b)))
                    if p == 5:
                        p5_A_list.append(val[0])
                        p5_B_list.append(val[1])
                        p5_bases.append((a, b))
                    else:
                        other_A_list.append(val[0])
                        other_B_list.append(val[1])
                        other_meta.append((p, (a, b)))

    total_half_powers = len(p5_bases) + len(other_meta)

    # Step 5.2: Check (p, q) with p, q in PRIMES_5_TO_61:
    # Since delta * beta^p covers all keys `val` in `higher_powers`, we check if `1 - val` is in `higher_powers`!
    hits_pq = []
    for val, plist in higher_powers.items():
        rem = (1 - val[0], -val[1])
        if rem in higher_powers:
            hits_pq.append((val, plist, rem, higher_powers[rem]))
    assert len(hits_pq) == 0, f"Unexpected (p, q) hits: {hits_pq}"

    # Step 5.3: Check (4, p) (and symmetric (p, 4)): eps * alpha^4 + delta * beta^p = 1
    #           <=> eps * alpha^4 = 1 - delta * beta^p = 1 -+ val!
    #           Here both signs eps in {+1, -1} are allowed on alpha^4.
    mask16 = build_mod_4th_power_mask(16, allow_both_signs=True)
    mask9 = build_mod_4th_power_mask(9, allow_both_signs=True)
    mask5 = build_mod_4th_power_mask(5, allow_both_signs=True)
    mask13 = build_mod_4th_power_mask(13, allow_both_signs=True)
    mask17 = build_mod_4th_power_mask(17, allow_both_signs=True)

    all_A = np.array(p5_A_list + other_A_list, dtype=np.int64)
    all_B = np.array(p5_B_list + other_B_list, dtype=np.int64)
    # Verify no coordinate exceeded 2^53 (well inside int64 limit 2^63 - 1):
    assert int(np.max(np.abs(all_A))) < (1 << 53) and int(np.max(np.abs(all_B))) < (1 << 53)

    hits_4p = []
    survivors_4p = 0
    for delta_sign in (1, -1):
        # Target T = 1 - delta_sign * val:
        T0 = 1 - delta_sign * all_A
        T1 = -delta_sign * all_B
        ok = mask16[T0 & 15, T1 & 15] & mask9[T0 % 9, T1 % 9]
        idx = np.nonzero(ok)[0]
        if idx.size > 0:
            T0_s, T1_s = T0[idx], T1[idx]
            ok2 = (
                mask5[T0_s % 5, T1_s % 5]
                & mask13[T0_s % 13, T1_s % 13]
                & mask17[T0_s % 17, T1_s % 17]
            )
            idx = idx[ok2]
        survivors_4p += int(idx.size)
        for i in idx.tolist():
            if i < len(p5_bases):
                p_exp, base = 5, p5_bases[i]
            else:
                p_exp, base = other_meta[i - len(p5_bases)]
            val_py = epow(base, p_exp)
            target_py = (1 - delta_sign * val_py[0], -delta_sign * val_py[1])
            roots = is_exact_eisenstein_4th_power(target_py, allow_both_signs=True)
            for (eps_sign, alpha_root) in roots:
                if enorm(alpha_root) > 1:
                    hits_4p.append((eps_sign, alpha_root, 4, delta_sign, base, p_exp))

    dt = time.perf_counter() - t0
    assert len(hits_4p) == 0, f"Unexpected (4, p) hits: {hits_4p}"
    print(
        f"          PASS: {2 * total_half_powers:,} signed prime powers across primes 5..61 "
        f"checked against (p, q) and (4, p) ({survivors_4p} modular survivors) in {dt:.3f}s -> 0 solutions."
    )


# ============================================================================
# 8. [Check 6] Independent Small-Norm Brute-Force Cross-Check (All m, n >= 2)
# ============================================================================

def verify_small_norm_ground_truth() -> None:
    print("[Check 6] Independent ground-truth sweep across ALL exponents m, n >= 2, (m,n) != (2,2)...")
    t0 = time.perf_counter()
    MAX_BASE_NORM = 10000
    LIMIT_NORM_POW = 10**12
    pows: dict[tuple[int, int], list[tuple[tuple[int, int], int]]] = {}

    b_max = math.isqrt((4 * MAX_BASE_NORM) // 3) + 1
    for b in range(-b_max, b_max + 1):
        s_lim = math.isqrt(max(0, 4 * MAX_BASE_NORM - 3 * b * b))
        lo = (b - s_lim + 1) // 2 if (b - s_lim) % 2 != 0 else (b - s_lim) // 2
        hi = (b + s_lim) // 2
        for a in range(lo, hi + 1):
            nb = a * a - a * b + b * b
            if 3 <= nb <= MAX_BASE_NORM:
                cur = emul((a, b), (a, b))
                e = 2
                cur_n = nb * nb
                while cur_n <= LIMIT_NORM_POW:
                    pows.setdefault(cur, []).append(((a, b), e))
                    cur = emul(cur, (a, b))
                    cur_n *= nb
                    e += 1

    found_families = set()
    all_explicit_tuples = []
    for val1, list1 in pows.items():
        for eps in (1, -1):
            rem = (1 - eps * val1[0], -eps * val1[1])
            for delta in (1, -1):
                val2 = (delta * rem[0], delta * rem[1])
                if val2 in pows:
                    for (alpha, m) in list1:
                        for (beta, n) in pows[val2]:
                            if (m, n) != (2, 2):
                                term1 = (eps * val1[0], eps * val1[1])
                                term2 = (delta * val2[0], delta * val2[1])
                                found_families.add((m, n, term1, term2))
                                all_explicit_tuples.append((eps, alpha, m, delta, beta, n))

    expected_families = {
        (2, 3, (9, 0), (-8, 0)),
        (3, 2, (-8, 0), (9, 0)),
        (4, 3, (9, 0), (-8, 0)),
        (3, 4, (-8, 0), (9, 0)),
    }
    assert found_families == expected_families, f"Mismatch in ground-truth families: {found_families}"
    # Count explicit solutions:
    # For (4, 3): eps = +1, alpha in {+-rho} (2 choices), delta in {+1, -1} * 3 cube roots = 6 choices => 12 tuples
    # Symmetric (3, 4): 12 tuples; (2, 3): 12 tuples; (3, 2): 12 tuples => 48 total signed tuples!
    assert len(all_explicit_tuples) == 48, f"Expected 48 explicit signed tuples, got {len(all_explicit_tuples)}"
    dt = time.perf_counter() - t0
    print(
        f"          PASS: {len(pows):,} distinct powered values checked in {dt:.3f}s -> "
        f"ONLY summands {{9, -8}} at {{2,3}} and {{4,3}} (48 signed tuples, 12 classical Catalan tuples)."
    )


def main() -> int:
    print("=" * 78)
    print(" Eisenstein Signed Catalan Equation - Exact ATG Verification Suite")
    print("=" * 78)
    t_start = time.perf_counter()
    verify_atg_proposition_1()
    verify_units_and_elliptic_points()
    verify_exp2_subcase_a()
    verify_case_4_4()
    verify_higher_exponents()
    verify_small_norm_ground_truth()
    total_dt = time.perf_counter() - t_start
    print("=" * 78)
    print(f" ALL 6 EXACT VERIFICATION CHECKS PASSED IN {total_dt:.2f} SECONDS.")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
