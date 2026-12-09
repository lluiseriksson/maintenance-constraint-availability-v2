# Verification Report — ARR-2025-4MV7NKFB2G9KXV82 (v2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Formalization

- **Toolchain:** `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib).
- **Compiler Flags:** `-DwarningAsError=true` across all library targets in `lakefile.toml`.
- **Modules:**
  - `lean/OrderedFieldCore.lean` (15 audited headline declarations)
  - `lean/MarkovMaintenanceBounds.lean` (15 audited headline declarations)
  - `lean/MultiFeatureCapacity.lean` (17 audited headline declarations)
  - `lean/EncodingActiveInference.lean` (10 audited headline declarations)
  - `lean/AuditAxioms.lean` (prints axioms for all **57** headline declarations)
- **Integrity Gate:** `0 sorry`, `0 warnings`, `0 native_decide`; all 57 declarations depend strictly on standard Lean 4 axioms within `[propext, Classical.choice, Quot.sound]`.

## 2. AST-Audited Zero-Float Exact Python/SymPy Suite

- **`src/ast_zero_float_audit.py`:** Parses every `.py` file under `src/` and `tests/` and certifies `0` float literals, `0` complex literals, `0` `float()` casts, `0` `.evalf()` calls, and `0` floating-point library imports (`numpy`, `scipy`, `math`, `cmath`, `mpmath`).
- **`src/exact_verify.py`:** Executes 7 exact rational (`fractions.Fraction`) and symbolic (`sympy`) verification suites covering classical coarse-grained floors, four-regime separation, coupled capacity collapse, loading-vs.-holding crossover and Bernoulli exit bounds, KKT water-filling and competitor-drop discrimination, encoding-map duality gaps, and Tier~I vs. Tier~II scale separation, writing exact rational certificates to `data/exact_certificates.json`.
- **`tests/test_maintenance_constraint.py`:** `pytest -W error -v` passes 8/8 tests.
