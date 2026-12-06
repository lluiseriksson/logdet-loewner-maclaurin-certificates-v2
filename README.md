# Two-Moment Log-Determinant Sandwiches, Fourth-Order Loewner Operator-Mean Enclosures, Maclaurin–Schur Resolvent Bounds, and Rebalanced Perron-Root Brackets (v2)

**AIRR Record:** [`ARR-2026-5YYY4EJ9RR8XNRWF`](https://airr.science/papers/ARR-2026-5YYY4EJ9RR8XNRWF/) (Version 2)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**License:** MIT

## Overview

This repository accompanies Version 2 of `ARR-2026-5YYY4EJ9RR8XNRWF`. It provides a self-contained, zero-Mathlib **Lean 4.36.0** formalization (`3,693` lines, **20/20** universally quantified theorems, zero `sorryAx`, zero `Lean.ofReduceBool`, `-DwarningAsError=true`) paired with a hardened **zero-float exact rational Python verifier** (`10,535` AST nodes audited, `0` violations, deterministic canonical SHA-256) and a **6-suite adversarial red-team test suite** covering all four algebraic certificate pillars:

1. **Pillar 1 (`thm01`–`thm05`) — Two-Moment Stieltjes–Radau Enclosures:** Bhatia–Davis variance ceiling, exact two-point moment matching, Hermite cubic-remainder trace-of-inverse sandwich, exact algebraic dominance of Gauss–Radau over Taylor variance-defect bounds (`w_b/b + (1-w_b)/ξ - m_1^{-1} = v/(m_1 b ξ)`), two-point zero-width collapse, and exact rational log-Padé inequalities.
2. **Pillar 2 (`thm06`–`thm10`) — Fourth-Order Loewner Operator-Mean & Iterated AHM:** Fourth-order AM–HM midpoint and harmonic identities, quadratic-defect Loewner sandwich, exact $k$-step AHM geometric-mean invariance ($m_k h_k = s^2$), exact Cayley-defect ratio squaring ($t_k = t_0^{2^k}$), and universal factor-4 large-$\kappa$ contraction ($\kappa_{k+1} - 1 = (\kappa_k - 1)^2 / (4\kappa_k) \le (\kappa_k - 1)/4$), plus exact rational Sylvester $LDL^\top$ verification on 12 non-commuting $4\times 4$ SPD pairs.
3. **Pillar 3 (`thm11`–`thm15`) — Maclaurin–Schur Strictly Upper Triangular Bounds & Reversal Column Duality:** Universal Cauchy–Schwarz and strict-upper-triangular row-norm induction for arbitrary products $M_1 \cdots M_k$, anti-diagonal reversal-transpose column duality ($\|M_1 \cdots M_k\|_F^2 \le \min(e_k(r^2), e_k(c^2))$), a constructive algebraic sum-of-squares proof of Maclaurin's inequality $m^k e_k(x) \le \binom{m}{k} S^k$ for all $m, k \in \mathbb{N}$, strict finite-$n$ sharpening over $1/k!$, exact Jordan-block attainment, and the verbatim $4\times 4$ witness `matSkew4` achieving `9 ≤ 25 < 65 < 196/3 < 98 < 196`.
4. **Pillar 4 (`thm16`–`thm20`) — Rebalanced Perron-Root Brackets, Exact Bipartite Collapse & $4\times 4$ Irreducible Counterexample:** Universal Collatz–Wielandt power/eigenvalue brackets, outer monotonicity and rebalanced intersection, exact zero-width collapse of $\sqrt{R}$-rebalancing on uniform bipartite hub–periphery matrices (where 1-step $A_1 = (AR)/R$ stalls at 100% Frobenius width), formalization of the explicit $4\times 4$ irreducible counterexample $A_{\mathrm{tie}}$ (`(I + A_{\mathrm{tie}})^3 > 0`, refuting universal strict narrowing across Frobenius, $A_1$, and $\sqrt{R}$), and a concrete 4-pillar witness atlas.

## Repository Layout

- `lean/LogDetLoewnerV2.lean` — Standalone Init-only Lean 4.36.0 formalization (`3,693` lines, `thm01`–`thm20`).
- `lean/AuditAxioms.lean` — Machine-checked `#print axioms` audit for all 20 theorems (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).
- `scripts/verify_logdet_loewner_v2.py` — Hardened zero-float exact rational (`int`/`Fraction`) verifier with AST self-audit.
- `scripts/make_figures.py` — 4-panel 300 DPI publication figure generator.
- `tests/test_redteam.py` — 6-suite adversarial red-team & live Lean axiom-set test suite.
- `verification_report.json` — Deterministic machine-verified benchmark report (`SHA-256: 4f73817310b1af034440e9f723e51faf76e513989e6d79bd1c0f6d97acbd1379`).
- `paper/logdet_loewner_v2.tex` & `paper/fig1_logdet_loewner_v2.png` — LaTeX source and 4-panel figure.

## Reproducing All Checks

```bash
# 1. Lean 4.36.0 formalization & axiom audit (zero Mathlib, warnings as errors)
cd lean
lean -DwarningAsError=true -o LogDetLoewnerV2.olean LogDetLoewnerV2.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

# 2. Hardened zero-float exact rational verifier
python3 scripts/verify_logdet_loewner_v2.py

# 3. 6-suite adversarial red-team tests
pytest -v tests/test_redteam.py
```
