#!/usr/bin/env python3
"""
6-Suite Adversarial Red-Team & Audit Test Suite for ARR-2026-5YYY4EJ9RR8XNRWF (v2):
  1. Live Lean 4.36.0 `-DwarningAsError=true` build + exact 20-theorem axiom-set audit.
  2. Hardened zero-float AST audit on verifier + 10 synthetic AST forgeries (incl. `/=`).
  3. Bit-for-bit SHA-256 determinism of `run_all_verifications()`.
  4. Pillar 1 & Pillar 2 adversarial forgeries (Bhatia-Davis, Gauss-Radau, AHM, Sylvester SPD).
  5. Pillar 3 adversarial forgeries (Maclaurin, reversal duality on matSkew4, Jordan sharpness).
  6. Pillar 4 adversarial forgeries (A_tie 4x4 counterexample & bipartite collapse).
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import verify_logdet_loewner_v2 as v2  # noqa: E402


EXPECTED_20_THEOREMS = [
    "LogDetLoewnerV2.thm01_bhatia_davis_variance_ceiling_and_node_containment",
    "LogDetLoewnerV2.thm02_two_point_gauss_radau_exact_moment_matching",
    "LogDetLoewnerV2.thm03_hermite_cubic_positivity_and_rational_inv_trace_sandwich",
    "LogDetLoewnerV2.thm04_gauss_radau_strictly_dominates_taylor_defect",
    "LogDetLoewnerV2.thm05_exact_rational_log_bounds_and_two_point_collapse",
    "LogDetLoewnerV2.thm06_fourth_order_am_hm_midpoint_identity",
    "LogDetLoewnerV2.thm07_fourth_order_one_step_ahm_harmonic_identity",
    "LogDetLoewnerV2.thm08_quadratic_defect_loewner_sandwich",
    "LogDetLoewnerV2.thm09_iterated_ahm_exact_invariance_and_ratio_squaring",
    "LogDetLoewnerV2.thm10_ahm_factor_four_large_kappa_contraction",
    "LogDetLoewnerV2.thm11_cauchy_schwarz_and_strict_upper_tri_row_induction",
    "LogDetLoewnerV2.thm12_strict_upper_tri_product_frobenius_le_elemSym",
    "LogDetLoewnerV2.thm13_reversal_transpose_column_norm_duality",
    "LogDetLoewnerV2.thm14_universal_chebyshev_maclaurin_inequality",
    "LogDetLoewnerV2.thm15_finite_n_maclaurin_strictly_beats_gil_factorial_and_jordan_sharpness",
    "LogDetLoewnerV2.thm16_collatz_wielandt_universal_power_and_eigenvalue_bracket",
    "LogDetLoewnerV2.thm17_two_step_row_sum_monotonicity_and_intersection_bracket",
    "LogDetLoewnerV2.thm18_bipartite_hub_periphery_exact_collapse_theorem",
    "LogDetLoewnerV2.thm19_irreducible_nonstrict_narrowing_counterexample_4x4",
    "LogDetLoewnerV2.thm20_concrete_nonvacuity_witness_atlas",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def test_suite1_live_lean_build_and_exact_20_theorem_axiom_audit() -> None:
    lean_dir = REPO_ROOT / "lean"
    env = os.environ.copy()
    env["LEAN_PATH"] = "."

    # Ensure olean exists (or rebuild cleanly under -DwarningAsError=true)
    olean = lean_dir / "LogDetLoewnerV2.olean"
    if not olean.exists():
        b = subprocess.run(
            ["lean", "-DwarningAsError=true", "-o", "LogDetLoewnerV2.olean", "LogDetLoewnerV2.lean"],
            cwd=lean_dir, env=env, capture_output=True, text=True, check=False,
        )
        assert b.returncode == 0, f"Lean build failed:\n{b.stdout}\n{b.stderr}"

    r = subprocess.run(
        ["lean", "-DwarningAsError=true", "AuditAxioms.lean"],
        cwd=lean_dir, env=env, capture_output=True, text=True, check=False,
    )
    assert r.returncode == 0, f"AuditAxioms failed:\n{r.stdout}\n{r.stderr}"
    out = r.stdout + "\n" + r.stderr
    assert "sorryAx" not in out
    assert "Lean.ofReduceBool" not in out
    assert "Lean.trustCompiler" not in out

    # Parse exact axiom list for every one of the 20 theorems
    blocks = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out, flags=re.S)
    found = {name: {tok.strip() for tok in ax.split(",") if tok.strip()} for name, ax in blocks}
    assert set(found.keys()) == set(EXPECTED_20_THEOREMS), (
        f"Missing/extra theorems: missing={set(EXPECTED_20_THEOREMS) - set(found.keys())}"
    )
    for thm in EXPECTED_20_THEOREMS:
        assert found[thm] == ALLOWED_AXIOMS, f"{thm} has unexpected axioms: {found[thm]}"


def test_suite2_hardened_zero_float_ast_audit_and_10_forgeries() -> None:
    src = (REPO_ROOT / "scripts" / "verify_logdet_loewner_v2.py").read_text(encoding="utf-8")
    res = v2.ast_audit_source(src, "verify_logdet_loewner_v2.py")
    assert res["passed"] is True
    assert res["violation_count"] == 0
    assert res["ast_nodes_scanned"] > 5000

    # 10 synthetic AST forgeries that MUST ALL be rejected!
    forgeries = [
        ("float_literal", "x = 1.5\n"),
        ("complex_literal", "x = 1j\n"),
        ("float_call", "x = float(3)\n"),
        ("true_div_binop", "x = 3 / 2\n"),
        ("true_div_augassign", "x = 4\nx /= 2\n"),
        ("nonconst_pow_op", "k = 3\nx = 2 ** k\n"),
        ("negative_pow_op", "x = 2 ** -1\n"),
        ("negative_pow_call", "x = pow(2, -1)\n"),
        ("dynamic_eval", "x = eval('1 + 1')\n"),
        ("banned_numpy_import", "import numpy as np\n"),
    ]
    for label, code in forgeries:
        audit = v2.ast_audit_source(code, f"<forgery:{label}>")
        assert audit["passed"] is False, f"Forgery '{label}' escaped AST auditor!"
        assert audit["violation_count"] >= 1


def test_suite3_bit_for_bit_sha256_determinism() -> None:
    r1 = v2.run_all_verifications(output_path=None)
    r2 = v2.run_all_verifications(output_path=None)
    assert r1["canonical_sha256"] == r2["canonical_sha256"]
    assert len(r1["canonical_sha256"]) == 64

    disk_report = REPO_ROOT / "verification_report.json"
    if disk_report.exists():
        import json
        saved = json.loads(disk_report.read_text(encoding="utf-8"))
        assert saved["canonical_sha256"] == r1["canonical_sha256"]


def test_suite4_pillar1_and_pillar2_adversarial_forgeries() -> None:
    # Pillar 1 forgery: spectrum outside [a, b] MUST fail assertion
    with pytest.raises(AssertionError):
        v2.evaluate_pillar1_spectrum([Fraction(1, 2), Fraction(2, 1), Fraction(4, 1)], Fraction(1, 1), Fraction(4, 1))

    # Pillar 1 exact 2-point collapse must have zero inv-trace width
    res2 = v2.evaluate_pillar1_spectrum([Fraction(1, 1), Fraction(1, 1), Fraction(4, 1), Fraction(4, 1)], Fraction(1, 1), Fraction(4, 1))
    assert res2["gr_inv_width_q"] == 0

    # Pillar 2 forgery: non-SPD matrix MUST be rejected by Sylvester LDL^T
    non_spd = [
        [Fraction(1, 1), Fraction(2, 1)],
        [Fraction(2, 1), Fraction(1, 1)],
    ]
    assert v2.is_spd_sylvester(non_spd) is False
    assert v2.is_psd_ldlt(non_spd) is False

    # Pillar 2 forgery: asymmetric matrix MUST be rejected
    asym = [
        [Fraction(2, 1), Fraction(1, 1)],
        [Fraction(0, 1), Fraction(2, 1)],
    ]
    assert v2.is_spd_sylvester(asym) is False


def test_suite5_pillar3_maclaurin_reversal_and_jordan_forgeries() -> None:
    mat_skew4 = [
        [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(2, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(2, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(2, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
    ]
    r = v2.eval_nilpotent_power_bounds(mat_skew4, 2)
    # Exact strict four-way hierarchy 9 <= 25 < 65 < 196/3 < 98
    assert Fraction(r["actual_sq"]) == 9
    assert Fraction(r["ek_c_sq"]) == 25
    assert Fraction(r["ek_r_sq"]) == 65
    assert Fraction(r["gil_fin_sq"]) == Fraction(196, 3)
    assert Fraction(r["gil_asym_sq"]) == 98
    assert 9 <= 25 < 65 < Fraction(196, 3) < 98

    # Jordan J_8 exact attainment at k=7
    J8 = v2.make_jordan(8)
    rj = v2.eval_nilpotent_power_bounds(J8, 7)
    assert Fraction(rj["actual_sq"]) == 1
    assert Fraction(rj["ek_min_sq"]) == 1
    assert Fraction(rj["gil_fin_sq"]) == 1
    assert Fraction(rj["gil_asym_sq"]) > 1


def test_suite6_pillar4_counterexample_and_bipartite_forgeries() -> None:
    # A_tie 4x4 MUST keep width = 1 across Frobenius, 1-step A_1, AND sqrt(R)
    A_tie = [
        [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(1, 2), Fraction(0, 1), Fraction(0, 1), Fraction(1, 2)],
        [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(2, 1), Fraction(0, 1)],
    ]
    rt = v2.eval_perron_matrix(A_tie)
    assert rt["frob_w"] == 1
    assert rt["a1_w"] == 1
    assert rt["sr_w"] == 1
    assert rt["int_w"] == 1

    # Bipartite matBip4 MUST stall on A_1 (width 3) and collapse on sqrt(R) (width 0)
    A_bip4 = [
        [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)],
        [Fraction(2, 1), Fraction(2, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(2, 1), Fraction(2, 1), Fraction(0, 1), Fraction(0, 1)],
    ]
    rb = v2.eval_perron_matrix(A_bip4)
    assert rb["frob_w"] == 3
    assert rb["a1_w"] == 3
    assert rb["sr_w"] == 0


if __name__ == "__main__":
    raise SystemExit(pytest.main(["-v", __file__]))
