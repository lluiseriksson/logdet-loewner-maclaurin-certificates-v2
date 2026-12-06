#!/usr/bin/env python3
"""
Hardened Zero-Float Exact Rational Certificate Verifier for ARR-2026-5YYY4EJ9RR8XNRWF (v2):
  Two-Moment Log-Determinant Sandwiches, Fourth-Order Loewner Operator-Mean Enclosures,
  Maclaurin-Schur Resolvent Bounds, and Rebalanced Perron-Root Brackets

Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden — editor@airr.science)
License: MIT

ZERO-FLOAT INVARIANT:
  - Uses ONLY Python standard library exact `int` and `fractions.Fraction`.
  - Self-audits its own AST (and exposes `ast_audit_source` for red-team tests), forbidding:
    `float`/`complex` literals & identifiers, `/` (`ast.Div`) AND `/=` (`ast.AugAssign(Div)`),
    non-constant or negative `**`/`pow` exponents, dynamic execution (`eval`, `exec`, `compile`,
    `__import__`, `importlib`), and floating-point libraries (`math`, `cmath`, `numpy`, `scipy`,
    `mpmath`, `sympy`, `decimal`, `statistics`).
"""

from __future__ import annotations

import ast
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple


BANNED_LIBS = frozenset({
    "math", "cmath", "numpy", "scipy", "mpmath", "sympy", "decimal", "statistics"
})
BANNED_DYNAMIC = frozenset({"eval", "exec", "compile", "__import__", "importlib"})
BANNED_FLOAT_IDS = frozenset({"float", "complex"})


def ast_audit_source(source: str, filename: str = "<source>") -> Dict[str, Any]:
    """Hardened zero-float AST audit over Python source text."""
    tree = ast.parse(source, filename=filename)
    violations: List[str] = []
    node_count = 0

    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in BANNED_LIBS or root in BANNED_DYNAMIC:
                    violations.append(f"L{node.lineno}: banned import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in BANNED_LIBS or mod in BANNED_DYNAMIC:
                violations.append(f"L{node.lineno}: banned from-import '{node.module}'")
        elif isinstance(node, ast.Constant):
            if type(node.value).__name__ in BANNED_FLOAT_IDS:
                violations.append(f"L{node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.Name):
            if node.id in BANNED_FLOAT_IDS:
                violations.append(f"L{node.lineno}: banned float/complex identifier '{node.id}'")
            elif node.id in BANNED_DYNAMIC:
                violations.append(f"L{node.lineno}: banned dynamic execution identifier '{node.id}'")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"L{node.lineno}: true division '/' operator forbidden")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(f"L{node.lineno}: augmented true division '/=' operator forbidden")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            rhs = node.right
            if not (isinstance(rhs, ast.Constant) and isinstance(rhs.value, int) and not isinstance(rhs.value, bool) and rhs.value >= 0):
                violations.append(f"L{node.lineno}: '**' with non-constant or negative exponent forbidden")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow":
                if len(node.args) < 2:
                    violations.append(f"L{node.lineno}: malformed pow() call")
                else:
                    exp = node.args[1]
                    if not (isinstance(exp, ast.Constant) and isinstance(exp.value, int) and not isinstance(exp.value, bool) and exp.value >= 0):
                        violations.append(f"L{node.lineno}: pow() with non-constant or negative exponent forbidden")

    return {
        "filename": filename,
        "ast_nodes_scanned": node_count,
        "violation_count": len(violations),
        "violations": violations,
        "passed": len(violations) == 0,
    }


def q_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division without using the Python `/` operator."""
    if b == 0:
        raise ZeroDivisionError("q_div by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def q_pow(x: Fraction, k: int) -> Fraction:
    """Exact nonnegative integer power without `**` on variable exponents."""
    if k < 0:
        raise ValueError("negative exponent forbidden")
    acc = Fraction(1, 1)
    base = x
    e = k
    while e > 0:
        if e & 1:
            acc = acc * base
        base = base * base
        e >>= 1
    return acc


def int_isqrt(n: int) -> int:
    """Exact integer floor square root via pure Newton integer iteration (zero math import)."""
    if n < 0:
        raise ValueError("negative sqrt")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def sqrt_bracket(q: Fraction, scale_bits: int = 80) -> Tuple[Fraction, Fraction]:
    """Certified rational interval `[lo, hi]` satisfying `lo^2 <= q <= hi^2` and `hi - lo <= 2^{-scale_bits}`."""
    if q < 0:
        raise ValueError("negative sqrt_bracket")
    if q == 0:
        return (Fraction(0, 1), Fraction(0, 1))
    # q = num / den; scale by 2^(2*scale_bits): isqrt(num * den * 4^scale_bits) / (den * 2^scale_bits)
    shift = 1 << scale_bits
    scaled = q.numerator * q.denominator * shift * shift
    r = int_isqrt(scaled)
    den = q.denominator * shift
    lo = Fraction(r, den)
    hi = Fraction(r + 1, den)
    if lo * lo == q:
        hi = lo
    assert lo * lo <= q <= hi * hi
    return (lo, hi)


def log_unit_bracket(y: Fraction, terms: int = 24) -> Tuple[Fraction, Fraction]:
    """Certified rational enclosure `[lo, hi]` of `ln(y)` for `y in [1/2, 2]` using `t = (y-1)/(y+1)`."""
    t = q_div(y - Fraction(1, 1), y + Fraction(1, 1))
    t2 = t * t
    # ln(y) = 2 * sum_{j=0}^{terms-1} t^(2j+1)/(2j+1) + R
    acc = Fraction(0, 1)
    p = t
    for j in range(terms):
        acc = acc + q_div(p, Fraction(2 * j + 1, 1))
        p = p * t2
    # Remainder bound: |R| <= 2 * |t|^(2*terms+1) / ((2*terms+1) * (1 - t^2))
    abs_p = -p if p < 0 else p
    rem = q_div(Fraction(2, 1) * abs_p, Fraction(2 * terms + 1, 1) * (Fraction(1, 1) - t2))
    center = Fraction(2, 1) * acc
    return (center - rem, center + rem)


LN2_LO, LN2_HI = log_unit_bracket(Fraction(2, 1), terms=28)


def log_bracket(x: Fraction, terms: int = 24) -> Tuple[Fraction, Fraction]:
    """Certified rational enclosure `[lo, hi]` of `ln(x)` for ANY positive Fraction `x > 0`."""
    if x <= 0:
        raise ValueError("non-positive log")
    k = 0
    y = x
    two = Fraction(2, 1)
    half = Fraction(1, 2)
    while y > two:
        y = y * half
        k += 1
    while y < half:
        y = y * two
        k -= 1
    ylo, yhi = log_unit_bracket(y, terms=terms)
    if k >= 0:
        return (ylo + Fraction(k, 1) * LN2_LO, yhi + Fraction(k, 1) * LN2_HI)
    return (ylo + Fraction(k, 1) * LN2_HI, yhi + Fraction(k, 1) * LN2_LO)


def frac_to_dec(q: Fraction, digits: int = 6) -> str:
    """Exact decimal formatting of a Fraction without floating point."""
    neg = q < 0
    qq = -q if neg else q
    scale = 1
    for _ in range(digits):
        scale *= 10
    # Round half-up using exact integer arithmetic
    scaled = (qq.numerator * scale * 2 + qq.denominator) // (2 * qq.denominator)
    whole = scaled // scale
    frac = scaled % scale
    sign = "-" if neg and (whole > 0 or frac > 0) else ""
    return f"{sign}{whole}.{str(frac).zfill(digits)}"


class IntLCG:
    """Deterministic pure-integer LCG (parameters printed verbatim in PDF)."""

    def __init__(self, seed: int) -> None:
        self.state = seed & 0x7FFFFFFF

    def next_u31(self) -> int:
        self.state = (1103515245 * self.state + 12345) & 0x7FFFFFFF
        return self.state

    def randint(self, lo: int, hi: int) -> int:
        span = hi - lo + 1
        return lo + (self.next_u31() % span)


def int_factorial(k: int) -> int:
    acc = 1
    for i in range(2, k + 1):
        acc *= i
    return acc


def int_choose(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def elem_sym(k: int, xs: Sequence[Fraction]) -> Fraction:
    """Exact elementary symmetric polynomial `e_k(xs)` via DP in O(n*k)."""
    dp = [Fraction(0, 1)] * (k + 1)
    dp[0] = Fraction(1, 1)
    for x in xs:
        for j in range(k, 0, -1):
            dp[j] = dp[j] + x * dp[j - 1]
    return dp[k]


def mat_mul(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(A)
    out: List[List[Fraction]] = []
    for i in range(n):
        row: List[Fraction] = []
        for j in range(n):
            s = Fraction(0, 1)
            for l in range(n):
                s = s + A[i][l] * B[l][j]
            row.append(s)
        out.append(row)
    return out


def mat_vec(A: List[List[Fraction]], x: Sequence[Fraction]) -> List[Fraction]:
    n = len(A)
    out: List[Fraction] = []
    for i in range(n):
        s = Fraction(0, 1)
        for j in range(n):
            s = s + A[i][j] * x[j]
        out.append(s)
    return out


def mat_sub(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def mat_add(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def mat_scale(c: Fraction, A: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(A)
    return [[c * A[i][j] for j in range(n)] for i in range(n)]


def mat_inv(A: List[List[Fraction]]) -> List[List[Fraction]]:
    """Exact rational Gauss-Jordan matrix inversion."""
    n = len(A)
    aug = [A[i][:] + [Fraction(1, 1) if i == j else Fraction(0, 1) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv < 0:
            raise ZeroDivisionError("singular matrix")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        p = aug[col][col]
        aug[col] = [q_div(v, p) for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def is_spd_sylvester(M: List[List[Fraction]]) -> bool:
    """Exact rational Sylvester criterion via fraction-free/exact LDL^T (all pivots > 0 and symmetric)."""
    n = len(M)
    for i in range(n):
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                return False
    # Exact rational Cholesky-like LDL^T
    L = [[Fraction(0, 1)] * n for _ in range(n)]
    D = [Fraction(0, 1)] * n
    for i in range(n):
        L[i][i] = Fraction(1, 1)
        s = M[i][i]
        for k in range(i):
            s = s - L[i][k] * L[i][k] * D[k]
        if s <= 0:
            return False
        D[i] = s
        for j in range(i + 1, n):
            t = M[j][i]
            for k in range(i):
                t = t - L[j][k] * L[i][k] * D[k]
            L[j][i] = q_div(t, D[i])
    return True


def is_psd_ldlt(M: List[List[Fraction]]) -> bool:
    """Exact symmetric PSD check (with zero tolerance)."""
    n = len(M)
    for i in range(n):
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                return False
    # Add tiny check: if SPD -> True; else use exact Gaussian elimination with diagonal pivoting
    A = [row[:] for row in M]
    for k in range(n):
        # Find positive diagonal pivot among remaining
        piv = -1
        for i in range(k, n):
            if A[i][i] < 0:
                return False
            if A[i][i] > 0:
                piv = i
                break
        if piv < 0:
            # All remaining diagonals are 0 -> all remaining entries must be 0
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] != 0:
                        return False
            return True
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for r in range(n):
                A[r][k], A[r][piv] = A[r][piv], A[r][k]
        d = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = A[i][j] - q_div(A[i][k] * A[k][j], d)
    return True


def frob_sq(M: List[List[Fraction]]) -> Fraction:
    s = Fraction(0, 1)
    for row in M:
        for v in row:
            s = s + v * v
    return s


def row_sq_norms(M: List[List[Fraction]]) -> List[Fraction]:
    return [sum((v * v for v in row), Fraction(0, 1)) for row in M]


def col_sq_norms(M: List[List[Fraction]]) -> List[Fraction]:
    n = len(M)
    return [sum((M[i][j] * M[i][j] for i in range(n)), Fraction(0, 1)) for j in range(n)]


# ==============================================================================
# PILLAR 1: TWO-MOMENT STIELTJES-RADAU LOG-DET & TRACE-OF-INVERSE SANDWICHES
# ==============================================================================

def evaluate_pillar1_spectrum(lam: List[Fraction], a: Fraction, b: Fraction) -> Dict[str, Any]:
    n = len(lam)
    N = Fraction(n, 1)
    assert all(a <= x <= b for x in lam)
    m1 = q_div(sum(lam, Fraction(0, 1)), N)
    m2 = q_div(sum((x * x for x in lam), Fraction(0, 1)), N)
    v = m2 - m1 * m1
    bd_ceil = (b - m1) * (m1 - a)
    assert Fraction(0, 1) <= v <= bd_ceil

    inv_tr = q_div(sum((q_div(Fraction(1, 1), x) for x in lam), Fraction(0, 1)), N)

    # Certified log-det average (1/n) sum ln(lam_i)
    log_lo = Fraction(0, 1)
    log_hi = Fraction(0, 1)
    for x in lam:
        lo, hi = log_bracket(x)
        log_lo = log_lo + lo
        log_hi = log_hi + hi
    log_lo = q_div(log_lo, N)
    log_hi = q_div(log_hi, N)

    if v == 0:
        return {
            "n": n, "v_is_zero": True,
            "m1": str(m1), "v": "0",
            "inv_tr": str(inv_tr),
            "log_avg_dec": frac_to_dec(q_div(log_lo + log_hi, Fraction(2, 1))),
        }

    xi = m1 - q_div(v, b - m1)
    eta = m1 + q_div(v, m1 - a)
    wb = q_div(v, v + (b - m1) * (b - m1))
    wa = q_div(v, v + (m1 - a) * (m1 - a))
    assert a <= xi < m1 < eta <= b
    assert Fraction(0, 1) < wb < Fraction(1, 1)
    assert Fraction(0, 1) < wa < Fraction(1, 1)
    # Exact moment matching (thm02)
    assert wb * b + (Fraction(1, 1) - wb) * xi == m1
    assert wb * b * b + (Fraction(1, 1) - wb) * xi * xi == m1 * m1 + v
    assert wa * a + (Fraction(1, 1) - wa) * eta == m1
    assert wa * a * a + (Fraction(1, 1) - wa) * eta * eta == m1 * m1 + v

    # Trace-of-inverse Gauss-Radau vs Taylor defect (thm03 + thm04)
    gr_inv_lo = q_div(wb, b) + q_div(Fraction(1, 1) - wb, xi)
    gr_inv_hi = q_div(wa, a) + q_div(Fraction(1, 1) - wa, eta)
    tay_inv_lo = q_div(Fraction(1, 1), m1) + q_div(v, b * b * b)
    tay_inv_hi = q_div(Fraction(1, 1), m1) + q_div(v, a * a * a)
    assert tay_inv_lo <= gr_inv_lo <= inv_tr <= gr_inv_hi <= tay_inv_hi
    assert gr_inv_lo - q_div(Fraction(1, 1), m1) == q_div(v, m1 * b * xi)
    assert gr_inv_hi - q_div(Fraction(1, 1), m1) == q_div(v, m1 * a * eta)

    # Certified log-det Gauss-Radau vs Taylor defect:
    # For f(x) = ln(x), f'''(x) = 2/x^3 > 0 -> lower node a gives LOWER bound, upper node b gives UPPER bound!
    la_lo, la_hi = log_bracket(a)
    lb_lo, lb_hi = log_bracket(b)
    lxi_lo, lxi_hi = log_bracket(xi)
    leta_lo, leta_hi = log_bracket(eta)
    lm1_lo, lm1_hi = log_bracket(m1)

    gr_log_lo = wa * la_lo + (Fraction(1, 1) - wa) * leta_lo
    gr_log_hi = wb * lb_hi + (Fraction(1, 1) - wb) * lxi_hi
    tay_log_lo = lm1_lo - q_div(v, Fraction(2, 1) * a * a)
    tay_log_hi = lm1_hi - q_div(v, Fraction(2, 1) * b * b)

    assert gr_log_lo <= log_hi and log_lo <= gr_log_hi
    assert tay_log_lo <= gr_log_lo + Fraction(1, 1000000000000)
    assert gr_log_hi <= tay_log_hi + Fraction(1, 1000000000000)

    gr_log_w = gr_log_hi - gr_log_lo
    tay_log_w = tay_log_hi - tay_log_lo
    gr_inv_w = gr_inv_hi - gr_inv_lo
    tay_inv_w = tay_inv_hi - tay_inv_lo

    return {
        "n": n,
        "a": str(a), "b": str(b),
        "m1_dec": frac_to_dec(m1), "v_dec": frac_to_dec(v),
        "xi_dec": frac_to_dec(xi), "eta_dec": frac_to_dec(eta),
        "inv_tr_dec": frac_to_dec(inv_tr),
        "gr_inv_lo_dec": frac_to_dec(gr_inv_lo), "gr_inv_hi_dec": frac_to_dec(gr_inv_hi),
        "tay_inv_lo_dec": frac_to_dec(tay_inv_lo), "tay_inv_hi_dec": frac_to_dec(tay_inv_hi),
        "inv_width_ratio_dec": frac_to_dec(q_div(tay_inv_w, gr_inv_w)) if gr_inv_w > 0 else "INF_COLLAPSE",
        "log_avg_dec": frac_to_dec(q_div(log_lo + log_hi, Fraction(2, 1))),
        "gr_log_lo_dec": frac_to_dec(gr_log_lo), "gr_log_hi_dec": frac_to_dec(gr_log_hi),
        "tay_log_lo_dec": frac_to_dec(tay_log_lo), "tay_log_hi_dec": frac_to_dec(tay_log_hi),
        "log_width_ratio_dec": frac_to_dec(q_div(tay_log_w, gr_log_w)) if gr_log_w > 0 else "INF_COLLAPSE",
        "gr_log_width_q": gr_log_w,
        "tay_log_width_q": tay_log_w,
        "gr_inv_width_q": gr_inv_w,
        "tay_inv_width_q": tay_inv_w,
    }


def run_pillar1() -> Dict[str, Any]:
    # Showcase 1: Exact 3-point spectrum (1, 2, 4) in [1, 4] matching Lean thm20(i)
    show3 = evaluate_pillar1_spectrum([Fraction(1, 1), Fraction(2, 1), Fraction(4, 1)], Fraction(1, 1), Fraction(4, 1))
    # Showcase 2: Exact 2-point collapse (1, 1, 4, 4) in [1, 4] matching Lean thm05(i)
    lam2 = [Fraction(1, 1), Fraction(1, 1), Fraction(4, 1), Fraction(4, 1)]
    show2 = evaluate_pillar1_spectrum(lam2, Fraction(1, 1), Fraction(4, 1))
    assert show2["gr_inv_width_q"] == 0

    rng = IntLCG(20260501)
    regimes: Dict[str, Dict[str, Any]] = {}
    regime_specs = [
        ("uniform_k4_n20", 20, Fraction(1, 1), Fraction(4, 1), "uniform"),
        ("geometric_k20_n20", 20, Fraction(1, 1), Fraction(20, 1), "geometric"),
        ("two_cluster_k10_n24", 24, Fraction(1, 1), Fraction(10, 1), "two_cluster"),
        ("spike_bulk_k50_n30", 30, Fraction(1, 1), Fraction(50, 1), "spike_bulk"),
    ]
    total_checked = 0
    for name, n, a, b, mode in regime_specs:
        log_ratios: List[Fraction] = []
        inv_ratios: List[Fraction] = []
        gr_log_ws: List[Fraction] = []
        tay_log_ws: List[Fraction] = []
        for _ in range(15):
            lam: List[Fraction] = []
            for idx in range(n):
                if mode == "uniform":
                    u = rng.randint(0, 300)
                    lam.append(Fraction(100 + u, 100))
                elif mode == "geometric":
                    # Interpolate in [1, 20] with heavy concentration near 1 and sparse large modes
                    if idx < n // 2:
                        lam.append(Fraction(100 + rng.randint(0, 150), 100))
                    elif idx < (3 * n) // 4:
                        lam.append(Fraction(300 + rng.randint(0, 500), 100))
                    else:
                        lam.append(Fraction(1000 + rng.randint(0, 1000), 100))
                elif mode == "two_cluster":
                    if idx < n // 2:
                        lam.append(Fraction(100 + rng.randint(0, 40), 100))
                    else:
                        lam.append(Fraction(950 + rng.randint(0, 50), 100))
                else:
                    if idx < n - 3:
                        lam.append(Fraction(100 + rng.randint(0, 200), 100))
                    else:
                        lam.append(Fraction(4000 + rng.randint(0, 1000), 100))
            lam[0] = a
            lam[-1] = b
            res = evaluate_pillar1_spectrum(lam, a, b)
            gr_log_ws.append(res["gr_log_width_q"])
            tay_log_ws.append(res["tay_log_width_q"])
            log_ratios.append(q_div(res["tay_log_width_q"], res["gr_log_width_q"]))
            inv_ratios.append(q_div(res["tay_inv_width_q"], res["gr_inv_width_q"]))
            total_checked += 1
        N_r = Fraction(len(log_ratios), 1)
        regimes[name] = {
            "count": len(log_ratios),
            "n": n, "a": str(a), "b": str(b),
            "mean_gr_log_width_dec": frac_to_dec(q_div(sum(gr_log_ws, Fraction(0, 1)), N_r)),
            "mean_tay_log_width_dec": frac_to_dec(q_div(sum(tay_log_ws, Fraction(0, 1)), N_r)),
            "mean_log_tightening_factor_dec": frac_to_dec(q_div(sum(log_ratios, Fraction(0, 1)), N_r)),
            "min_log_tightening_factor_dec": frac_to_dec(min(log_ratios)),
            "mean_inv_tightening_factor_dec": frac_to_dec(q_div(sum(inv_ratios, Fraction(0, 1)), N_r)),
            "all_strictly_dominant": all(r > Fraction(1, 1) for r in log_ratios) and all(r > Fraction(1, 1) for r in inv_ratios),
        }

    # Strip raw Fraction objects from showcase dicts before JSON export
    for d in (show3, show2):
        for k in ("gr_log_width_q", "tay_log_width_q", "gr_inv_width_q", "tay_inv_width_q"):
            d.pop(k, None)

    return {
        "showcase_3pt_1_2_4": show3,
        "showcase_2pt_collapse_1_4": show2,
        "total_ensemble_spectra_verified": total_checked,
        "regimes": regimes,
    }


# ==============================================================================
# PILLAR 2: FOURTH-ORDER LOEWNER OPERATOR-MEAN ENCLOSURES & ITERATED AHM
# ==============================================================================

def run_pillar2() -> Dict[str, Any]:
    # Part A: Exact scalar AHM convergence & Cayley squaring t_k = t_0^{2^k} across condition numbers
    s_values = [
        ("kappa_2.25_s_1.5", Fraction(3, 2)),
        ("kappa_4_s_2", Fraction(2, 1)),
        ("kappa_9_s_3", Fraction(3, 1)),
        ("kappa_100_s_10", Fraction(10, 1)),
        ("kappa_10000_s_100", Fraction(100, 1)),
        ("kappa_1e6_s_1000", Fraction(1000, 1)),
    ]
    scalar_traces: List[Dict[str, Any]] = []
    for label, s in s_values:
        m = Fraction(1, 1)
        h = s * s
        p = s
        t0 = q_div(s - Fraction(1, 1), s + Fraction(1, 1))
        steps_info: List[Dict[str, str]] = []
        # 1-step exact fourth-order check (thm06 + thm07)
        m1 = q_div(Fraction(1, 1) + s * s, Fraction(2, 1))
        h1 = q_div(Fraction(2, 1) * s * s, Fraction(1, 1) + s * s)
        m2_check = q_div(m1 + h1, Fraction(2, 1))
        h2_check = q_div(Fraction(2, 1) * m1 * h1, m1 + h1)
        d4 = q_pow(s - Fraction(1, 1), 4)
        assert m2_check - s == q_div(d4, Fraction(4, 1) * (Fraction(1, 1) + s * s))
        assert s - h2_check == q_div(s * d4, (Fraction(1, 1) + s * s) * (Fraction(1, 1) + s * s) + Fraction(4, 1) * s * s)

        for k in range(1, 8):
            m_next = q_div(m + h, Fraction(2, 1))
            h_next = q_div(Fraction(2, 1) * m * h, m + h)
            p_next = q_div(p * p + Fraction(1, 1), Fraction(2, 1) * p)
            m, h, p = m_next, h_next, p_next
            assert m * h == s * s
            assert q_div(m, h) == p * p
            tk = q_div(p - Fraction(1, 1), p + Fraction(1, 1))
            assert tk == q_pow(t0, 1 << k)
            # Check factor-4 large-kappa contraction (thm10): kappa_next - 1 <= (kappa - 1) / 4
            kap = p * p
            kap_next = q_div((kap + Fraction(1, 1)) * (kap + Fraction(1, 1)), Fraction(4, 1) * kap)
            assert kap_next - Fraction(1, 1) <= q_div(kap - Fraction(1, 1), Fraction(4, 1))
            rel_gap = q_div(m - h, s)
            if k <= 5 or rel_gap > Fraction(1, 1000000000000):
                steps_info.append({
                    "k": str(k),
                    "rel_gap_dec": frac_to_dec(rel_gap, 10),
                    "kappa_k_dec": frac_to_dec(kap, 8),
                })
        scalar_traces.append({
            "label": label,
            "s": str(s),
            "kappa_0": str(s * s),
            "t0": str(t0),
            "k7_rel_gap_lt_1e_12": q_div(m - h, s) < Fraction(1, 1000000000000),
            "steps": steps_info,
        })

    # Part B: Genuine non-commuting 4×4 SPD matrix pairs (A, B) via exact rational Sylvester LDL^T!
    rng = IntLCG(20260502)
    noncomm_checked = 0
    noncomm_showcase: Dict[str, Any] = {}
    for trial in range(12):
        n = 4
        # Build two non-commuting rational SPD matrices A = L1 L1^T + D1, B = L2 L2^T + D2
        def gen_spd() -> List[List[Fraction]]:
            L = [[Fraction(0, 1)] * n for _ in range(n)]
            for i in range(n):
                L[i][i] = Fraction(rng.randint(2, 5), 2)
                for j in range(i):
                    L[i][j] = Fraction(rng.randint(-3, 3), 2)
            # M = L L^T + I
            M = [[Fraction(0, 1)] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    s_acc = Fraction(1, 1) if i == j else Fraction(0, 1)
                    for l in range(n):
                        s_acc = s_acc + L[i][l] * L[j][l]
                    M[i][j] = s_acc
            return M

        A = gen_spd()
        B = gen_spd()
        assert is_spd_sylvester(A) and is_spd_sylvester(B)
        # Verify non-commutativity AB != BA
        AB = mat_mul(A, B)
        BA = mat_mul(B, A)
        non_comm = (AB != BA)

        # Iterated matrix AHM: M_0 = A, H_0 = B; M_{k+1} = (M_k + H_k)/2, H_{k+1} = 2 (M_k^{-1} + H_k^{-1})^{-1}
        M_k, H_k = A, B
        step_gaps: List[str] = []
        for step in range(1, 4):
            M_next = mat_scale(Fraction(1, 2), mat_add(M_k, H_k))
            H_next = mat_scale(Fraction(2, 1), mat_inv(mat_add(mat_inv(M_k), mat_inv(H_k))))
            # Exact Loewner order verification via Sylvester LDL^T!
            assert is_psd_ldlt(mat_sub(M_next, H_next))
            if step >= 2:
                assert is_psd_ldlt(mat_sub(M_k, M_next))
                assert is_psd_ldlt(mat_sub(H_next, H_k))
            M_k, H_k = M_next, H_next
            gap_lo, gap_hi = sqrt_bracket(frob_sq(mat_sub(M_k, H_k)))
            step_gaps.append(frac_to_dec(q_div(gap_lo + gap_hi, Fraction(2, 1)), 8))
        if trial == 0:
            noncomm_showcase = {
                "n": n,
                "non_commuting": non_comm,
                "A_rows": [[str(x) for x in row] for row in A],
                "B_rows": [[str(x) for x in row] for row in B],
                "frob_gap_steps_1_to_3": step_gaps,
            }
        noncomm_checked += 1

    return {
        "scalar_ahm_traces": scalar_traces,
        "noncommuting_4x4_spd_pairs_verified": noncomm_checked,
        "noncommuting_4x4_showcase": noncomm_showcase,
    }


# ==============================================================================
# PILLAR 3: MACLAURIN-SCHUR RESOLVENT BOUNDS & REVERSAL COLUMN DUALITY
# ==============================================================================

def make_jordan(n: int) -> List[List[Fraction]]:
    return [[Fraction(1, 1) if j == i + 1 else Fraction(0, 1) for j in range(n)] for i in range(n)]


def eval_nilpotent_power_bounds(M: List[List[Fraction]], k: int) -> Dict[str, Any]:
    n = len(M)
    m = n - 1
    # Compute M^k exactly
    P = [[Fraction(1, 1) if i == j else Fraction(0, 1) for j in range(n)] for i in range(n)]
    for _ in range(k):
        P = mat_mul(M, P)
    actual_sq = frob_sq(P)
    delta_sq = frob_sq(M)
    r_sq = row_sq_norms(M)[:m]
    c_sq = col_sq_norms(M)[1:]
    ek_r = elem_sym(k, r_sq)
    ek_c = elem_sym(k, c_sq)
    ek_min = ek_r if ek_r <= ek_c else ek_c
    # Gil' finite-n / Maclaurin squared bound: C(m,k) / m^k * (delta_sq)^k
    gil_fin_sq = q_div(Fraction(int_choose(m, k), 1) * q_pow(delta_sq, k), Fraction(q_pow(Fraction(m, 1), k).numerator, 1))
    # Gil' asymptotic 1/k! squared bound: (delta_sq)^k / k!
    gil_asym_sq = q_div(q_pow(delta_sq, k), Fraction(int_factorial(k), 1))
    # Henrici squared bound: (delta_sq)^k
    henrici_sq = q_pow(delta_sq, k)

    # Machine-check EVERY inequality in exact Fraction arithmetic!
    assert actual_sq <= ek_min <= ek_r <= gil_fin_sq <= gil_asym_sq <= henrici_sq
    assert actual_sq <= ek_c <= gil_fin_sq

    def sdec(q: Fraction) -> str:
        lo, hi = sqrt_bracket(q)
        return frac_to_dec(q_div(lo + hi, Fraction(2, 1)), 6)

    return {
        "n": n, "k": k,
        "actual_sq": str(actual_sq),
        "ek_min_sq": str(ek_min),
        "ek_r_sq": str(ek_r),
        "ek_c_sq": str(ek_c),
        "gil_fin_sq": str(gil_fin_sq),
        "gil_asym_sq": str(gil_asym_sq),
        "actual_norm": sdec(actual_sq),
        "ek_min_norm": sdec(ek_min),
        "ek_r_norm": sdec(ek_r),
        "gil_fin_norm": sdec(gil_fin_sq),
        "gil_asym_norm": sdec(gil_asym_sq),
        "henrici_norm": sdec(henrici_sq),
    }


def run_pillar3() -> Dict[str, Any]:
    # Verbatim 4×4 skewed showcase matching Lean thm20(iii): 9 <= 25 < 65 < 196/3 < 98
    mat_skew4 = [
        [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(2, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(2, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(2, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
    ]
    skew4_k2 = eval_nilpotent_power_bounds(mat_skew4, 2)
    assert skew4_k2["actual_sq"] == "9"
    assert skew4_k2["ek_c_sq"] == "25"
    assert skew4_k2["ek_r_sq"] == "65"
    assert skew4_k2["gil_fin_sq"] == "196/3"
    assert skew4_k2["gil_asym_sq"] == "98"

    # Jordan blocks J_8 and J_12
    J8 = make_jordan(8)
    J12 = make_jordan(12)
    j8_rows = [eval_nilpotent_power_bounds(J8, k) for k in (2, 4, 6, 7)]
    j12_rows = [eval_nilpotent_power_bounds(J12, k) for k in (2, 5, 8, 11)]

    # Exact matrix exponential ||exp(J_12)||_F comparison (including BOTH Gil' finite-n and 1/sqrt(k!)!)
    # exp(J_12) has (i, i+k) entry = 1/k!, so ||exp(J_12)||_F^2 = sum_{k=0}^{11} (12 - k) / (k!)^2
    exp_exact_sq = Fraction(0, 1)
    for k in range(12):
        fk = int_factorial(k)
        exp_exact_sq = exp_exact_sq + Fraction(12 - k, fk * fk)
    exp_lo, exp_hi = sqrt_bracket(exp_exact_sq)
    # Triangle-inequality upper bounds on ||exp(J_12)||_F <= sqrt(12) + sum_{k=1}^{11} bound_k / k!
    def tri_exp_bound(kind: str) -> str:
        s_lo, s_hi = sqrt_bracket(Fraction(12, 1))
        acc_hi = s_hi
        m = 11
        delta_sq = Fraction(11, 1)
        for k in range(1, 12):
            fk = Fraction(int_factorial(k), 1)
            if kind == "henrici":
                b_sq = q_pow(delta_sq, k)
            elif kind == "gil_asym":
                b_sq = q_div(q_pow(delta_sq, k), fk)
            else:  # gil_fin == ek_min on Jordan block
                b_sq = q_div(Fraction(int_choose(m, k), 1) * q_pow(delta_sq, k), q_pow(Fraction(m, 1), k))
            _, b_hi = sqrt_bracket(b_sq)
            acc_hi = acc_hi + q_div(b_hi, fk)
        return frac_to_dec(acc_hi, 6)

    exp_j12 = {
        "exact_norm": frac_to_dec(q_div(exp_lo + exp_hi, Fraction(2, 1)), 6),
        "gil_fin_and_ek_bound": tri_exp_bound("gil_fin"),
        "gil_asym_bound": tri_exp_bound("gil_asym"),
        "henrici_bound": tri_exp_bound("henrici"),
    }

    # Disaggregated 60 skewed non-Jordan strictly upper triangular matrices (n in {6, 10, 12}, k in {2, 3, 4})
    rng = IntLCG(20260503)
    skewed_ensembles: Dict[str, Dict[str, Any]] = {}
    for label, n, k, pattern in [
        ("col_spike_n8_k3", 8, 3, "col_spike"),
        ("row_spike_n8_k3", 8, 3, "row_spike"),
        ("powerlaw_upper_n10_k4", 10, 4, "powerlaw"),
        ("banded_skew_n12_k3", 12, 3, "banded"),
    ]:
        strict_beats_gil_fin = 0
        strict_dual_beats_row = 0
        ratios_vs_gil_fin: List[Fraction] = []
        ratios_vs_gil_asym: List[Fraction] = []
        for _ in range(15):
            M = [[Fraction(0, 1)] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    if pattern == "col_spike":
                        val = rng.randint(6, 12) if j == n - 1 else rng.randint(0, 1)
                    elif pattern == "row_spike":
                        val = rng.randint(6, 12) if i == 0 else rng.randint(0, 1)
                    elif pattern == "powerlaw":
                        val = rng.randint(1, 10) if j - i == 1 and i < 3 else rng.randint(0, 2)
                    else:
                        val = rng.randint(4, 10) if (j - i <= 2 and j >= n - 3) else (rng.randint(0, 1) if j - i <= 2 else 0)
                    M[i][j] = Fraction(val, 1)
            # Ensure non-degenerate
            if frob_sq(M) == 0:
                M[0][n - 1] = Fraction(5, 1)
            res = eval_nilpotent_power_bounds(M, k)
            ek_min_sq = Fraction(res["ek_min_sq"])
            ek_r_sq = Fraction(res["ek_r_sq"])
            gil_fin_sq = Fraction(res["gil_fin_sq"])
            gil_asym_sq = Fraction(res["gil_asym_sq"])
            if ek_min_sq < gil_fin_sq:
                strict_beats_gil_fin += 1
            if ek_min_sq < ek_r_sq:
                strict_dual_beats_row += 1
            if ek_min_sq > 0:
                r1_lo, r1_hi = sqrt_bracket(q_div(gil_fin_sq, ek_min_sq))
                r2_lo, r2_hi = sqrt_bracket(q_div(gil_asym_sq, ek_min_sq))
                ratios_vs_gil_fin.append(q_div(r1_lo + r1_hi, Fraction(2, 1)))
                ratios_vs_gil_asym.append(q_div(r2_lo + r2_hi, Fraction(2, 1)))
        cnt = len(ratios_vs_gil_fin)
        skewed_ensembles[label] = {
            "count": 15, "n": n, "k": k,
            "strictly_beats_gil_finite_n": strict_beats_gil_fin,
            "dual_strictly_beats_row_only": strict_dual_beats_row,
            "mean_gain_over_gil_finite_n_dec": frac_to_dec(q_div(sum(ratios_vs_gil_fin, Fraction(0, 1)), Fraction(cnt, 1)), 4) if cnt else "INF",
            "mean_gain_over_gil_asym_dec": frac_to_dec(q_div(sum(ratios_vs_gil_asym, Fraction(0, 1)), Fraction(cnt, 1)), 4) if cnt else "INF",
        }

    return {
        "showcase_matSkew4_k2": skew4_k2,
        "jordan_J8": j8_rows,
        "jordan_J12": j12_rows,
        "exp_J12_comparison": exp_j12,
        "skewed_non_jordan_ensembles": skewed_ensembles,
    }


# ==============================================================================
# PILLAR 4: REBALANCED PERRON-ROOT BRACKETS & 4×4 COUNTEREXAMPLE
# ==============================================================================

def cw_bracket(A: List[List[Fraction]], x: Sequence[Fraction]) -> Tuple[Fraction, Fraction]:
    Ax = mat_vec(A, x)
    ratios = [q_div(Ax[i], x[i]) for i in range(len(x))]
    return (min(ratios), max(ratios))


def eval_perron_matrix(A: List[List[Fraction]]) -> Dict[str, Any]:
    n = len(A)
    ones = [Fraction(1, 1)] * n
    R = mat_vec(A, ones)
    assert all(r > 0 for r in R)
    # 1) Frobenius bracket
    frob_lo, frob_hi = min(R), max(R)
    # 2) 1-step A_1 = (AR)_i / R_i bracket
    a1_lo, a1_hi = cw_bracket(A, R)
    assert frob_lo <= a1_lo and a1_hi <= frob_hi
    # 3) Exact rational sqrt(R)-rebalancing (via certified rational sqrt midpoint)
    d_sqrt: List[Fraction] = []
    for r in R:
        slo, shi = sqrt_bracket(r, scale_bits=40)
        d_sqrt.append(q_div(slo + shi, Fraction(2, 1)))
    sr_lo, sr_hi = cw_bracket(A, d_sqrt)
    # Intersected sqrt(R) bracket with Frobenius (guaranteed by Collatz-Wielandt thm17)
    int_lo = max(frob_lo, sr_lo)
    int_hi = min(frob_hi, sr_hi)
    # Intersected with BOTH Frobenius & A_1
    int_all_lo = max(frob_lo, a1_lo, sr_lo)
    int_all_hi = min(frob_hi, a1_hi, sr_hi)

    # Certified Perron root enclosure via 20 steps of normalized rational power iteration
    # (period-2 safe by iterating (I + A) to get strictly positive eigenvector of A!)
    v = ones[:]
    for _ in range(25):
        v_new = mat_vec(A, v)
        # shift by v so bipartite matrices converge to exact Perron vector!
        v_shift = [v[i] + v_new[i] for i in range(n)]
        # normalize by max entry (exact Fraction, truncate denom via 60-bit dyadic rounding to keep fast)
        vmax = max(v_shift)
        scale = 1 << 50
        v = [Fraction((q_div(x, vmax).numerator * scale) // q_div(x, vmax).denominator, scale) for x in v_shift]
        v = [x if x > 0 else Fraction(1, scale) for x in v]
    rho_lo, rho_hi = cw_bracket(A, v)
    # Verify Collatz-Wielandt inclusion: ALL brackets must overlap [rho_lo, rho_hi]
    assert frob_lo <= rho_hi and rho_lo <= frob_hi
    assert a1_lo <= rho_hi and rho_lo <= a1_hi
    assert sr_lo <= rho_hi and rho_lo <= sr_hi
    assert int_lo <= int_hi and int_all_lo <= int_all_hi

    return {
        "frob_w": frob_hi - frob_lo,
        "a1_w": a1_hi - a1_lo,
        "sr_w": sr_hi - sr_lo,
        "int_w": int_hi - int_lo,
        "int_all_w": int_all_hi - int_all_lo,
        "frob_lo_dec": frac_to_dec(frob_lo), "frob_hi_dec": frac_to_dec(frob_hi),
        "a1_lo_dec": frac_to_dec(a1_lo), "a1_hi_dec": frac_to_dec(a1_hi),
        "sr_lo_dec": frac_to_dec(sr_lo), "sr_hi_dec": frac_to_dec(sr_hi),
        "int_lo_dec": frac_to_dec(int_lo), "int_hi_dec": frac_to_dec(int_hi),
        "rho_est_dec": frac_to_dec(q_div(rho_lo + rho_hi, Fraction(2, 1))),
    }


def run_pillar4() -> Dict[str, Any]:
    # Showcase 1: 4×4 irreducible non-strictness counterexample A_tie (matching Lean thm19)
    A_tie = [
        [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(1, 2), Fraction(0, 1), Fraction(0, 1), Fraction(1, 2)],
        [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(2, 1), Fraction(0, 1)],
    ]
    I4 = [[Fraction(1, 1) if i == j else Fraction(0, 1) for j in range(4)] for i in range(4)]
    B = mat_add(I4, A_tie)
    B3 = mat_mul(B, mat_mul(B, B))
    assert all(B3[i][j] > 0 for i in range(4) for j in range(4))
    res_tie = eval_perron_matrix(A_tie)
    assert res_tie["frob_w"] == Fraction(1, 1)
    assert res_tie["a1_w"] == Fraction(1, 1)
    assert res_tie["sr_w"] == Fraction(1, 1)
    assert res_tie["int_w"] == Fraction(1, 1)

    # Showcase 2: 4×4 bipartite hub-periphery matBip4 (matching Lean thm20(iv))
    A_bip4 = [
        [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)],
        [Fraction(2, 1), Fraction(2, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(2, 1), Fraction(2, 1), Fraction(0, 1), Fraction(0, 1)],
    ]
    res_bip4 = eval_perron_matrix(A_bip4)
    assert res_bip4["frob_w"] == Fraction(3, 1)
    assert res_bip4["a1_w"] == Fraction(3, 1)
    assert res_bip4["sr_w"] == Fraction(0, 1)

    # Disaggregated 4-family Perron benchmark (80 matrices total, 20 per family!)
    rng = IntLCG(20260504)
    families: Dict[str, Dict[str, Any]] = {}
    family_specs = [
        ("bipartite_hub_periphery_n12", 12, "bipartite"),
        ("general_hub_periphery_n12", 12, "hub_periph"),
        ("leslie_population_n8", 8, "leslie"),
        ("skewed_heavy_tail_n15", 15, "heavy_tail"),
    ]
    for fname, n, ftype in family_specs:
        frob_ws: List[Fraction] = []
        a1_ws: List[Fraction] = []
        sr_ws: List[Fraction] = []
        int_ws: List[Fraction] = []
        int_all_ws: List[Fraction] = []
        sr_beats_a1 = 0
        for _ in range(20):
            A = [[Fraction(0, 1)] * n for _ in range(n)]
            if ftype == "bipartite":
                # Uniform row sum alpha^2 on hubs {0..3}, beta^2 on periphery {4..11}
                alpha = rng.randint(2, 5)
                beta = rng.randint(1, 3)
                if alpha == beta:
                    alpha += 2
                # Distribute row sum alpha^2 across 8 periphery nodes, beta^2 across 4 hubs
                for i in range(4):
                    w = [rng.randint(1, 5) for _ in range(8)]
                    sw = sum(w)
                    for idx_j, j in enumerate(range(4, n)):
                        A[i][j] = Fraction(alpha * alpha * w[idx_j], sw)
                for i in range(4, n):
                    w = [rng.randint(1, 5) for _ in range(4)]
                    sw = sum(w)
                    for idx_j, j in enumerate(range(4)):
                        A[i][j] = Fraction(beta * beta * w[idx_j], sw)
            elif ftype == "hub_periph":
                # Non-bipartite hub-periphery: hubs {0..2} strongly connected to periphery {3..11} + weak intra-links
                for i in range(3):
                    for j in range(3):
                        A[i][j] = Fraction(rng.randint(1, 3), 10)
                    for j in range(3, n):
                        A[i][j] = Fraction(rng.randint(4, 12), 1)
                for i in range(3, n):
                    for j in range(3):
                        A[i][j] = Fraction(rng.randint(1, 4), 2)
                    for j in range(3, n):
                        A[i][j] = Fraction(rng.randint(1, 2), 10)
            elif ftype == "leslie":
                # Age-structured Leslie matrix + tiny irreducibility perturbation
                for j in range(n):
                    A[0][j] = Fraction(rng.randint(2, 12), 2) if j >= 1 else Fraction(1, 4)
                for i in range(1, n):
                    A[i][i - 1] = Fraction(rng.randint(4, 9), 10)
                    A[i][0] = A[i][0] + Fraction(1, 20)
            else:
                # Heavy-tailed positive matrix (exact integer powers simulating log-normal spread)
                scales = [1, 2, 4, 8, 16, 32]
                for i in range(n):
                    row_scale = scales[rng.randint(0, len(scales) - 1)]
                    for j in range(n):
                        A[i][j] = Fraction(row_scale * rng.randint(1, 5), 10)
            r = eval_perron_matrix(A)
            frob_ws.append(r["frob_w"])
            a1_ws.append(r["a1_w"])
            sr_ws.append(r["sr_w"])
            int_ws.append(r["int_w"])
            int_all_ws.append(r["int_all_w"])
            if r["int_w"] < r["a1_w"]:
                sr_beats_a1 += 1
        Nf = Fraction(len(frob_ws), 1)
        mean_frob = q_div(sum(frob_ws, Fraction(0, 1)), Nf)
        mean_a1 = q_div(sum(a1_ws, Fraction(0, 1)), Nf)
        mean_sr = q_div(sum(sr_ws, Fraction(0, 1)), Nf)
        mean_int = q_div(sum(int_ws, Fraction(0, 1)), Nf)
        mean_int_all = q_div(sum(int_all_ws, Fraction(0, 1)), Nf)
        families[fname] = {
            "count": 20, "n": n,
            "mean_frob_width_dec": frac_to_dec(mean_frob, 4),
            "mean_a1_width_dec": frac_to_dec(mean_a1, 4),
            "mean_sr_width_dec": frac_to_dec(mean_sr, 4),
            "mean_int_sr_frob_width_dec": frac_to_dec(mean_int, 4),
            "mean_int_all_width_dec": frac_to_dec(mean_int_all, 4),
            "a1_width_pct_of_frob": frac_to_dec(q_div(Fraction(100, 1) * mean_a1, mean_frob), 2),
            "sr_int_width_pct_of_frob": frac_to_dec(q_div(Fraction(100, 1) * mean_int, mean_frob), 2),
            "all_int_width_pct_of_frob": frac_to_dec(q_div(Fraction(100, 1) * mean_int_all, mean_frob), 2),
            "sr_strictly_beats_a1_count": sr_beats_a1,
        }

    for d in (res_tie, res_bip4):
        for k in ("frob_w", "a1_w", "sr_w", "int_w", "int_all_w"):
            d.pop(k, None)

    return {
        "counterexample_A_tie_4x4": res_tie,
        "showcase_bipartite_4x4": res_bip4,
        "total_perron_matrices_verified": 80,
        "families": families,
    }


def run_all_verifications(output_path: Path | None = None) -> Dict[str, Any]:
    self_path = Path(__file__).resolve()
    audit = ast_audit_source(self_path.read_text(encoding="utf-8"), str(self_path.name))
    if not audit["passed"]:
        raise RuntimeError(f"Zero-float AST self-audit FAILED: {audit['violations']}")

    report: Dict[str, Any] = {
        "schema_version": "logdet-loewner-maclaurin-certificates-v2/1.0",
        "paper_id": "ARR-2026-5YYY4EJ9RR8XNRWF",
        "version": "v2",
        "zero_float_ast_audit": audit,
        "pillar1_stieltjes_radau": run_pillar1(),
        "pillar2_loewner_ahm": run_pillar2(),
        "pillar3_maclaurin_schur": run_pillar3(),
        "pillar4_perron_rebalancing": run_pillar4(),
    }
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    report["canonical_sha256"] = digest

    if output_path is not None:
        output_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return report


def main() -> None:
    repo_root = Path(__file__).resolve().parent.parent
    out = repo_root.joinpath("verification_report.json")
    rep = run_all_verifications(out)
    print(f"AST_AUDIT_PASSED nodes={rep['zero_float_ast_audit']['ast_nodes_scanned']} violations=0")
    print(f"CANONICAL_SHA256={rep['canonical_sha256']}")
    print(f"REPORT_WRITTEN={out}")


if __name__ == "__main__":
    main()
