/-
  EncodingActiveInference.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Pillar 4 for
  ARR-2025-4MV7NKFB2G9KXV82 v2:
    (1) Belief-to-substrate encoding map `Phi` and explicit non-invariance obstruction
        (Theorem 4.1) resolving v1 Eq. (2)'s ill-posed belief-only penalty
    (2) Exact dimensional calibration invariance under energy/time unit rescalings
    (3) Revealed-preference monotonicity of optimal maintenance power and free energy
        under shadow-price tightening
    (4) Exact fragile-vs-robust policy-switch threshold `lambda_sw = (F2 - F1)/(P1 - P2)`
    (5) Lagrangian weak duality and exact 3-encoding discrete non-convex Pareto duality
        gap witness (Theorem 4.2), proving hard budget caps and linear penalties are NOT
        equivalent on discrete encoding libraries
    (6) Operational Global Workspace broadcast latency feasibility and Maintenance-
        Feasibility Bias strict dominance theorem
-/

import MultiFeatureCapacity

namespace MaintenanceConstraint

section EncodingAndDuality

variable {F : Type} [OrdField F]

/-- Abstract physical encoding of a variational belief-policy pair `(q, pi)` on a substrate:
    - `freeEnergy`: dimensionless variational free energy `F_var(q, pi)` (in nats)
    - `maintPower`: physical maintenance power `P_maint(Phi(q, pi))` (in Watts = J/s). -/
structure EncodedPolicy (F : Type) where
  freeEnergy : F
  maintPower : F

/-- Dimensionally consistent maintenance-penalized variational objective (in dimensionless nats):
    `J(e; tildeLam, betaEff, T) = F_var + (tildeLam * betaEff * T) * P_maint`. -/
def calibratedObjective (e : EncodedPolicy F) (tildeLam betaEff T : F) : F :=
  e.freeEnergy + (tildeLam * betaEff * T) * e.maintPower

/-- Theorem 4.1(2) (Dimensional Scale Invariance of Calibrated Objective):
    Under arbitrary positive rescalings of energy (`alpha > 0`) and time (`tau > 0`),
    with `betaEff' = betaEff / alpha`, `T' = tau * T`, `P' = (alpha / tau) * P`,
    the calibrated objective `J` in dimensionless nats is strictly invariant. -/
theorem dimensional_calibration_invariance (e : EncodedPolicy F)
    (tildeLam betaEff T alpha tau : F) (halpha : (0 : F) < alpha) (htau : (0 : F) < tau) :
    calibratedObjective ⟨e.freeEnergy, (alpha / tau) * e.maintPower⟩
      tildeLam (betaEff / alpha) (tau * T) =
    calibratedObjective e tildeLam betaEff T := by
  unfold calibratedObjective
  have ha : alpha ≠ 0 := ne_of_gt_f halpha
  have ht : tau ≠ 0 := ne_of_gt_f htau
  grind

/-- Penalized variational objective `J_lam(e) = F_var(e) + lam * P_maint(e)` with `lam` in `W^-1`. -/
def penalizedObj (e : EncodedPolicy F) (lam : F) : F :=
  e.freeEnergy + lam * e.maintPower

/-- Revealed-Preference Monotonicity of Maintenance Power (Theorem 4.2(1a)):
    If `e1` minimizes `J_{lam1}` over `{e1, e2}` and `e2` minimizes `J_{lam2}` over `{e1, e2}`
    with `lam1 < lam2`, then `e2.maintPower <= e1.maintPower`. -/
theorem revealed_preference_power_monotone {e1 e2 : EncodedPolicy F} {lam1 lam2 : F}
    (hlam : lam1 < lam2)
    (hopt1 : penalizedObj e1 lam1 ≤ penalizedObj e2 lam1)
    (hopt2 : penalizedObj e2 lam2 ≤ penalizedObj e1 lam2) :
    e2.maintPower ≤ e1.maintPower := by
  unfold penalizedObj at hopt1 hopt2
  have hsum := add_le_add_f hopt1 hopt2
  have hdiff : (0 : F) ≤ (lam2 - lam1) * (e1.maintPower - e2.maintPower) := by
    apply le_of_sub_nonneg_f
    have h1 := sub_nonneg_of_le_f hsum
    have e : (lam2 - lam1) * (e1.maintPower - e2.maintPower) - 0 =
             (e2.freeEnergy + lam1 * e2.maintPower + (e1.freeEnergy + lam2 * e1.maintPower)) -
             (e1.freeEnergy + lam1 * e1.maintPower + (e2.freeEnergy + lam2 * e2.maintPower)) := by grind
    rw [e]; exact h1
  have hpos : (0 : F) < lam2 - lam1 := sub_pos_of_lt_f hlam
  have hdiv := div_nonneg_f hdiff hpos
  have hne : lam2 - lam1 ≠ 0 := ne_of_gt_f hpos
  have e : (lam2 - lam1) * (e1.maintPower - e2.maintPower) / (lam2 - lam1) =
           e1.maintPower - e2.maintPower := by grind
  rw [e] at hdiv
  exact le_of_sub_nonneg_f hdiv

/-- Revealed-Preference Monotonicity of Variational Free Energy (Theorem 4.2(1b)):
    Under the same hypotheses with `0 <= lam1 < lam2`, `e1.freeEnergy <= e2.freeEnergy`. -/
theorem revealed_preference_free_energy_monotone {e1 e2 : EncodedPolicy F} {lam1 lam2 : F}
    (hlam0 : (0 : F) ≤ lam1) (hlam : lam1 < lam2)
    (hopt1 : penalizedObj e1 lam1 ≤ penalizedObj e2 lam1)
    (hopt2 : penalizedObj e2 lam2 ≤ penalizedObj e1 lam2) :
    e1.freeEnergy ≤ e2.freeEnergy := by
  have hP := revealed_preference_power_monotone hlam hopt1 hopt2
  unfold penalizedObj at hopt1
  have hmul : lam1 * e2.maintPower ≤ lam1 * e1.maintPower :=
    mul_le_mul_of_nonneg_left_f hP hlam0
  apply le_of_sub_nonneg_f
  have h1 := sub_nonneg_of_le_f hopt1
  have h2 := sub_nonneg_of_le_f hmul
  have hadd := add_nonneg_f h1 h2
  have e : e2.freeEnergy - e1.freeEnergy =
           (e2.freeEnergy + lam1 * e2.maintPower - (e1.freeEnergy + lam1 * e1.maintPower)) +
           (lam1 * e1.maintPower - lam1 * e2.maintPower) := by grind
  rw [e]; exact hadd

/-- Theorem 4.2(2) (Exact Fragile-vs-Robust Policy-Switch Threshold):
    Between a fragile high-accuracy encoding `e1` and a robust lower-accuracy encoding `e2`
    with `e2.maintPower < e1.maintPower`, `e2` strictly beats `e1` under shadow price `lam`
    if and only if `lam > (e2.freeEnergy - e1.freeEnergy) / (e1.maintPower - e2.maintPower)`. -/
theorem policy_switch_exact_threshold_iff {e1 e2 : EncodedPolicy F} {lam : F}
    (hP : e2.maintPower < e1.maintPower) :
    penalizedObj e2 lam < penalizedObj e1 lam ↔
    (e2.freeEnergy - e1.freeEnergy) / (e1.maintPower - e2.maintPower) < lam := by
  unfold penalizedObj
  have hd : (0 : F) < e1.maintPower - e2.maintPower := sub_pos_of_lt_f hP
  rw [div_lt_iff_lt_mul_f hd]
  constructor
  · intro h
    apply lt_of_sub_pos_f
    have h1 := sub_pos_of_lt_f h
    have e : lam * (e1.maintPower - e2.maintPower) - (e2.freeEnergy - e1.freeEnergy) =
             (e1.freeEnergy + lam * e1.maintPower) - (e2.freeEnergy + lam * e2.maintPower) := by grind
    rw [e]; exact h1
  · intro h
    apply lt_of_sub_pos_f
    have h1 := sub_pos_of_lt_f h
    have e : (e1.freeEnergy + lam * e1.maintPower) - (e2.freeEnergy + lam * e2.maintPower) =
             lam * (e1.maintPower - e2.maintPower) - (e2.freeEnergy - e1.freeEnergy) := by grind
    rw [e]; exact h1

/-- Weak Lagrangian Duality for Hard-Budget Active Inference:
    for any `lam >= 0` and any budget-feasible policy `e` (`e.maintPower <= B`),
    if `dualVal <= penalizedObj e lam`, then `dualVal - lam * B <= e.freeEnergy`. -/
theorem lagrangian_weak_duality_bound {e : EncodedPolicy F} {lam B dualVal : F}
    (hlam : (0 : F) ≤ lam) (hFeas : e.maintPower ≤ B) (hDual : dualVal ≤ penalizedObj e lam) :
    dualVal - lam * B ≤ e.freeEnergy := by
  unfold penalizedObj at hDual
  have hmul : lam * e.maintPower ≤ lam * B := mul_le_mul_of_nonneg_left_f hFeas hlam
  apply le_of_sub_nonneg_f
  have h1 := sub_nonneg_of_le_f hDual
  have h2 := sub_nonneg_of_le_f hmul
  have hadd := add_nonneg_f h1 h2
  have eq1 : e.freeEnergy - (dualVal - lam * B) =
             (e.freeEnergy + lam * e.maintPower - dualVal) + (lam * B - lam * e.maintPower) := by grind
  rw [eq1]; exact hadd

/-- Exact Formalization of Maintenance-Feasibility Bias:
    When two encodings serve identical functional accuracy (`e1.freeEnergy = e2.freeEnergy`)
    while `e2` has strictly lower maintenance power (`e2.maintPower < e1.maintPower`),
    `e2` strictly dominates `e1` under EVERY positive shadow price `lam > 0` and remains
    feasible across the strict budget window `B in [e2.maintPower, e1.maintPower)`. -/
theorem maintenance_feasibility_bias_selection {e1 e2 : EncodedPolicy F}
    (hEqF : e1.freeEnergy = e2.freeEnergy) (hP : e2.maintPower < e1.maintPower) :
    (∀ lam : F, (0 : F) < lam → penalizedObj e2 lam < penalizedObj e1 lam) ∧
    (∀ B : F, e2.maintPower ≤ B → B < e1.maintPower → e2.maintPower ≤ B ∧ ¬ (e1.maintPower ≤ B)) := by
  constructor
  · intro lam hlam
    unfold penalizedObj
    rw [hEqF]
    exact OrdField.add_lt_add_left (mul_lt_mul_of_pos_left_f hP hlam) e2.freeEnergy
  · intro B hB2 hB1
    refine ⟨hB2, fun hle => OrdField.lt_irrefl B (lt_of_lt_of_le_f hB1 hle)⟩

/-- Operational Global Workspace Broadcast Latency Feasibility:
    If broadcast readout requires `N` discrete steps (`m0/mEps - 1 < natF N * lam/(1 - lam)`),
    then unmaintained occupancy strictly drops below broadcast threshold (`p_N - piB < mEps`),
    establishing that active maintenance is mathematically necessary for broadcast availability. -/
theorem global_workspace_broadcast_requires_maintenance {p0 piB lam mEps : F} {N : Nat}
    (hlam0 : (0 : F) < lam) (hlam1 : lam < 1) (hmEps : (0 : F) < mEps)
    (hLat : (p0 - piB) / mEps - 1 < natF N * (lam / (1 - lam))) :
    ¬ (mEps ≤ discreteDecay p0 piB lam N - piB) := by
  intro hge
  have hlt := discrete_exit_time_rational_bound hlam0 hlam1 hmEps hLat
  exact OrdField.lt_irrefl mEps (lt_of_le_of_lt_f hge hlt)

/-- Well-posed encoding-infimum lower bound: over any family `E` of admissible encoders
    mapping `(q, pi)` to physical substrate states, if `Pstar` is a lower bound on `E`,
    every admissible implementation `Phi in E` incurs `Pstar <= P_maint(Phi)`. -/
theorem encoding_infimum_lower_bound {Idx : Type} (Phi : Idx → EncodedPolicy F) (Pstar : F)
    (hInf : ∀ i : Idx, Pstar ≤ (Phi i).maintPower) (i : Idx) :
    Pstar ≤ (Phi i).maintPower :=
  hInf i

end EncodingAndDuality

/-! ### Exact `QField` Obstruction & Duality-Gap Witnesses -/

/-- Theorem 4.1 (Encoding-Dependence Non-Invariance Obstruction):
    Two lossless encodings `Phi_1` (active leaky register, `gamma = 1`, `p = 3/4, piB = 1/2`)
    and `Phi_2` (passively protected register, `gamma = 0`, same occupancy `p = 3/4`)
    implement the IDENTICAL variational belief `q` (`F_var(Phi_1) = F_var(Phi_2) = 1/2`)
    yet have strictly different maintenance power floors:
      `P_maint(Phi_1) = 4 * 1 * (3/4 - 1/2)^2 = 1/4 > 0 = P_maint(Phi_2)`.
    Hence no function `P_maint(q, pi)` is well-defined on abstract beliefs without specifying `Phi`. -/
theorem encoding_non_invariance_obstruction :
    ∃ e1 e2 : EncodedPolicy QField,
      e1.freeEnergy = e2.freeEnergy ∧
      e2.maintPower = 0 ∧
      (0 : QField) < e1.maintPower := by
  let p : QField := QField.ofRat 3 4 (by omega)
  let piB : QField := QField.ofRat 1 2 (by omega)
  let e1 : EncodedPolicy QField := ⟨QField.ofRat 1 2 (by omega), 4 * ((p - piB) * (p - piB))⟩
  let e2 : EncodedPolicy QField := ⟨QField.ofRat 1 2 (by omega), 0⟩
  refine ⟨e1, e2, rfl, rfl, ?_⟩
  have hdiff : p - piB = QField.ofRat 1 4 (by omega) := by
    change QField.ofRat 3 4 (by omega) - QField.ofRat 1 2 (by omega) = QField.ofRat 1 4 (by omega)
    rw [QField.ofRat_sub]; exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
  have hval : 4 * ((p - piB) * (p - piB)) = QField.ofRat 1 4 (by omega) := by
    rw [hdiff, QField.ofNat_eq_ofRat 4, QField.ofRat_mul, QField.ofRat_mul]
    exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
  change (0 : QField) < 4 * ((p - piB) * (p - piB))
  rw [hval]
  exact QField.ofRat_pos (by omega) (by omega)

/-- Theorem 4.2(3) (Discrete Non-Convex Pareto Duality-Gap Witness):
    Consider the 3-encoding library:
      `e1 = (F=1, P=10)` (fragile high-accuracy),
      `em = (F=4, P=6)`  (intermediate non-convex point),
      `e2 = (F=5, P=2)`  (robust low-accuracy).
    (a) Under hard budget `B = 7`, `em` is the UNIQUE budget-feasible global minimizer of `F`
        (`em.P = 6 <= 7 < 10 = e1.P`, and `em.F = 4 < 5 = e2.F`),
    (b) Yet for EVERY shadow price `lam >= 0`, EITHER `J_lam(e1) < J_lam(em)` OR
        `J_lam(e2) < J_lam(em)`, so linear Lagrange penalization can NEVER select `em`! -/
theorem discrete_pareto_nonconvex_duality_gap_witness :
    let e1 : EncodedPolicy QField := ⟨1, 10⟩
    let em : EncodedPolicy QField := ⟨4, 6⟩
    let e2 : EncodedPolicy QField := ⟨5, 2⟩
    let B : QField := 7
    (em.maintPower ≤ B ∧ B < e1.maintPower ∧ em.freeEnergy < e2.freeEnergy) ∧
    (∀ lam : QField, (0 : QField) ≤ lam →
      penalizedObj e1 lam < penalizedObj em lam ∨
      penalizedObj e2 lam < penalizedObj em lam) := by
  intro e1 em e2 B
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change (6 : QField) ≤ 7
    rw [QField.ofNat_eq_ofRat 6, QField.ofNat_eq_ofRat 7]
    exact le_of_lt_f (QField.ofRat_lt_ofRat (by omega) (by omega) (by omega))
  · change (7 : QField) < 10
    rw [QField.ofNat_eq_ofRat 7, QField.ofNat_eq_ofRat 10]
    exact QField.ofRat_lt_ofRat (by omega) (by omega) (by omega)
  · change (4 : QField) < 5
    rw [QField.ofNat_eq_ofRat 4, QField.ofNat_eq_ofRat 5]
    exact QField.ofRat_lt_ofRat (by omega) (by omega) (by omega)
  · intro lam _
    rcases OrdField.lt_total lam (QField.ofRat 1 2 (by omega)) with hlt | heq | hgt
    · left
      unfold penalizedObj
      apply lt_of_sub_pos_f
      have h1 : (0 : QField) < QField.ofRat 3 4 (by omega) - lam := by
        have hhalf : QField.ofRat 1 2 (by omega) < QField.ofRat 3 4 (by omega) :=
          QField.ofRat_lt_ofRat (by omega) (by omega) (by omega)
        exact sub_pos_of_lt_f (OrdField.lt_trans hlt hhalf)
      have h4 := OrdField.mul_pos four_pos_f h1
      have h34 : (4 : QField) * QField.ofRat 3 4 (by omega) = (3 : QField) := by
        rw [QField.ofNat_eq_ofRat 4, QField.ofNat_eq_ofRat 3, QField.ofRat_mul]
        exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
      have e : ((4 : QField) + lam * 6) - (1 + lam * 10) =
               4 * (QField.ofRat 3 4 (by omega) - lam) := by grind
      rw [e]; exact h4
    · right
      unfold penalizedObj
      rw [heq]
      have hval : (5 : QField) + QField.ofRat 1 2 (by omega) * 2 = 6 := by
        rw [QField.ofNat_eq_ofRat 5, QField.ofNat_eq_ofRat 2, QField.ofNat_eq_ofRat 6,
            QField.ofRat_mul, QField.ofRat_add]
        exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
      have hvalm : (4 : QField) + QField.ofRat 1 2 (by omega) * 6 = 7 := by
        rw [QField.ofNat_eq_ofRat 4, QField.ofNat_eq_ofRat 6, QField.ofNat_eq_ofRat 7,
            QField.ofRat_mul, QField.ofRat_add]
        exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
      change (5 : QField) + QField.ofRat 1 2 (by omega) * 2 <
             (4 : QField) + QField.ofRat 1 2 (by omega) * 6
      rw [hval, hvalm, QField.ofNat_eq_ofRat 6, QField.ofNat_eq_ofRat 7]
      exact QField.ofRat_lt_ofRat (by omega) (by omega) (by omega)
    · right
      unfold penalizedObj
      apply lt_of_sub_pos_f
      have h1 : (0 : QField) < lam - QField.ofRat 1 4 (by omega) := by
        have hq : QField.ofRat 1 4 (by omega) < QField.ofRat 1 2 (by omega) :=
          QField.ofRat_lt_ofRat (by omega) (by omega) (by omega)
        exact sub_pos_of_lt_f (OrdField.lt_trans hq hgt)
      have h4 := OrdField.mul_pos four_pos_f h1
      have h14 : (4 : QField) * QField.ofRat 1 4 (by omega) = (1 : QField) := by
        rw [QField.ofNat_eq_ofRat 4, QField.ofNat_eq_ofRat 1, QField.ofRat_mul]
        exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
      have e : ((4 : QField) + lam * 6) - (5 + lam * 2) =
               4 * (lam - QField.ofRat 1 4 (by omega)) := by grind
      rw [e]; exact h4

end MaintenanceConstraint
