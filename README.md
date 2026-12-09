# The Maintenance Constraint: Exact Resource-Feasibility Boundaries, Multi-Feature Collapse Thresholds, and Encoding-Map Trade-Offs for Finite-Budget Cognitive Availability

**AIRR.SCIENCE Record:** [`ARR-2025-4MV7NKFB2G9KXV82`](https://airr.science/papers/ARR-2025-4MV7NKFB2G9KXV82/) (`v2`, December 9, 2026; `v1`: December 24, 2025)  
**Author:** Lluis Eriksson — Independent Researcher, Östersund, Sweden (`editor@airr.science`)  
**Licenses:** Manuscript `CC-BY-4.0` · Metadata `CC0-1.0` · Code & Data `MIT`

## Overview

This repository accompanies the self-contained, formally verified `v2` revision of `ARR-2025-4MV7NKFB2G9KXV82`. It develops a classical, substrate-general mathematical theory of finite-resource maintenance-constrained dynamical and information-processing systems, resolving every structural defect identified in the archived `v1` assessments:

1. **Classical Coarse-Grained Maintenance Power Floors (`lean/OrderedFieldCore.lean`, `lean/MarkovMaintenanceBounds.lean`):** Proves universal thermodynamic lower bounds $\Pthermo(\mu) \ge \kBT\sigma(\mu) \ge 4\kBT\gammagap(\sqrt{p(1-\pi_B)}-\sqrt{(1-p)\pi_B})^2 \ge 4\kBT\gammagap(p-\pi_B)^2 > 0$ on coarse-grained functional manifolds of arbitrary finite-state reversible Markov substrates, plus exact $4$-strong-convexity binary-KL dissipation floors and explicit Tier~I ($\kBT$) vs. Tier~II ($E_{\mathrm{op}}$) scale separation.
2. **Multi-Feature Operational Cut & Capacity Collapse (`lean/MultiFeatureCapacity.lean`):** Proves superadditivity of coupled holding power, refutes naive additive cuts via a two-feature witness ($2+2=4 < 6 < 10$), proves the symmetric quadratic capacity ceiling $m_{\max}\le\sqrt{\Bnet/(c\kappa)}$ and uniform overload collapse, establishes the exact loading-vs.-holding crossover $T^\star=(W_B-W_A)/(P_A-P_B)$, and proves a Bernoulli rational exit-time certificate.
3. **Exact KKT Water-Filling Pareto Frontier (`lean/MultiFeatureCapacity.lean`):** Proves global optimality purely algebraically via AM--GM Lagrangian certification, deriving exact closed-form phase transitions, the piecewise-rational concave Pareto frontier $V^\star(\Bnet)$, high-weight fragile feature extinction ($w_2=9>w_1=4$ yet $a_2^\star=0$), and the Active-Saturation vs. Passive-SNR competitor-drop discriminator.
4. **Encoding-Map Active Inference & Discrete Duality Gaps (`lean/EncodingActiveInference.lean`):** Introduces an explicit belief-to-substrate encoding map $\Phi$, proves encoding non-invariance and dimensional scale invariance, revealed-preference monotonicity, exact policy-switch threshold $\lambda_{\mathrm{sw}}$, and a discrete three-encoding duality-gap witness ($\Delta=3/2$).
5. **Four-Regime Separation Theorem (`lean/MarkovMaintenanceBounds.lean`):** Explicitly retracts `v1` Section~4.5's false identification of free-baseline and passive-stability regimes, proving logical independence across all four truth-table cells with exact four-state classical and qubit pure-dephasing witnesses.

## Exact Verification & Reproducibility

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 build & axiom audit (57 audited declarations)
lake build
lake env lean -DwarningAsError=true lean/AuditAxioms.lean

# 2. AST zero-float audit + 7 exact rational/symbolic Python/SymPy suites + pytest
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```
