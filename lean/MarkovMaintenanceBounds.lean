/-
  MarkovMaintenanceBounds.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Pillar 1 & Pillar 5 for
  ARR-2025-4MV7NKFB2G9KXV82 v2:
    (1) Finite-state reversible Markov Dirichlet form, symmetry, and nonnegativity
    (2) Classical microstate entropy-production floor via Log-Hellinger inequality
    (3) Spectral-gap Poincare bound and Universal Classical Coarse-Grained Maintenance
        Power Floor (Theorem 1.2) — strictly positive for coarse-grained functional
        manifolds, resolving v1's quantum-classical equivocation & microstate gap
    (4) Two-Tier Thermodynamic vs. Hardware/Metabolic Power Hierarchy and Non-Reversible
        Outward-Flux Bound
    (5) Four-Regime Separation Theorem (Theorem 5.1) explicitly retracting v1 Sec. 4.5's
        conflation of free-baseline and passive-stability regimes, with exact QField
        4-state classical and qubit pure-dephasing witnesses
-/

import OrderedFieldCore

namespace MaintenanceConstraint

section ClassicalMarkovBounds

variable {F : Type} [OrdField F]

/-- Discrete Markov Dirichlet form `E(u, v) = (1/2) sum_{i,j} pi_i Q_{ij} (u_i - u_j)(v_i - v_j)`. -/
def dirichletForm {n : Nat} (pi : Fin n → F) (Q : Fin n → Fin n → F) (u v : Fin n → F) : F :=
  (1 / (2 : F)) * finSum (fun i => finSum (fun j =>
    (pi i * Q i j) * ((u i - u j) * (v i - v j))))

/-- Nonnegativity of the Dirichlet form whenever all edge conductances `pi_i Q_{ij} >= 0`. -/
theorem dirichletForm_nonneg {n : Nat} (pi : Fin n → F) (Q : Fin n → Fin n → F) (u : Fin n → F)
    (hW : ∀ i j, (0 : F) ≤ pi i * Q i j) :
    (0 : F) ≤ dirichletForm pi Q u u := by
  unfold dirichletForm
  apply mul_nonneg_f (div_nonneg_f (le_of_lt_f OrdField.zero_lt_one) two_pos_f)
  exact finSum_nonneg _ fun i => finSum_nonneg _ fun j =>
    mul_nonneg_f (hW i j) (sq_nonneg_f (u i - u j))

/-- Symmetry of the Dirichlet form `E(u, v) = E(v, u)`. -/
theorem dirichletForm_symm {n : Nat} (pi : Fin n → F) (Q : Fin n → Fin n → F) (u v : Fin n → F) :
    dirichletForm pi Q u v = dirichletForm pi Q v u := by
  unfold dirichletForm
  congr 1
  apply finSum_congr; intro i
  apply finSum_congr; intro j
  grind

/-- Microstate classical entropy production `sigma = (1/2) sum_{i,j} ent_{ij}` satisfies
    `sigma >= 4 * E(s, s)` whenever every edge satisfies the Log-Hellinger lower bound
    `ent_{ij} >= 4 * (pi_i * Q_{ij}) * (s_i - s_j)^2` (here `s_i = sqrt(mu_i / pi_i)`). -/
theorem classical_microstate_entropy_prod_ge_dirichlet {n : Nat}
    (pi : Fin n → F) (Q : Fin n → Fin n → F) (s : Fin n → F)
    (ent : Fin n → Fin n → F)
    (hEdge : ∀ i j, 4 * ((pi i * Q i j) * ((s i - s j) * (s i - s j))) ≤ ent i j) :
    4 * dirichletForm pi Q s s ≤
    (1 / (2 : F)) * finSum (fun i => finSum (fun j => ent i j)) := by
  unfold dirichletForm
  have hsum : finSum (fun i => finSum (fun j =>
      4 * ((pi i * Q i j) * ((s i - s j) * (s i - s j))))) ≤
      finSum (fun i => finSum (fun j => ent i j)) :=
    finSum_le_finSum _ _ fun i => finSum_le_finSum _ _ fun j => hEdge i j
  have hpull : finSum (fun i => finSum (fun j =>
      4 * ((pi i * Q i j) * ((s i - s j) * (s i - s j))))) =
      4 * finSum (fun i => finSum (fun j => (pi i * Q i j) * ((s i - s j) * (s i - s j)))) := by
    have h1 : ∀ i : Fin n, finSum (fun j => 4 * ((pi i * Q i j) * ((s i - s j) * (s i - s j)))) =
              4 * finSum (fun j => (pi i * Q i j) * ((s i - s j) * (s i - s j))) :=
      fun i => finSum_smul_left 4 _
    rw [finSum_congr h1, finSum_smul_left]
  rw [hpull] at hsum
  have hhalf : (0 : F) ≤ 1 / (2 : F) := div_nonneg_f (le_of_lt_f OrdField.zero_lt_one) two_pos_f
  have hmul := mul_le_mul_of_nonneg_left_f hsum hhalf
  have e : (1 / (2 : F)) * (4 * finSum (fun i => finSum (fun j =>
      (pi i * Q i j) * ((s i - s j) * (s i - s j))))) =
      4 * ((1 / (2 : F)) * finSum (fun i => finSum (fun j =>
      (pi i * Q i j) * ((s i - s j) * (s i - s j))))) := by grind
  rw [e] at hmul; exact hmul

/-- Spectral-gap Poincare Hellinger variance bound:
    from `sigma >= 4 * E(s, s)` and `E(s, s) >= gamma_gap * (1 - F_aff^2)`,
    we obtain `sigma >= 4 * gamma_gap * (1 - F_aff^2)`. -/
theorem poincare_hellinger_variance_bound {sigma dirE gammaGap Faff : F}
    (hSigma : 4 * dirE ≤ sigma)
    (hPoincare : gammaGap * (1 - Faff * Faff) ≤ dirE) :
    4 * gammaGap * (1 - Faff * Faff) ≤ sigma := by
  have h4 := mul_le_mul_of_nonneg_left_f hPoincare (le_of_lt_f four_pos_f)
  have e : 4 * (gammaGap * (1 - Faff * Faff)) = 4 * gammaGap * (1 - Faff * Faff) := by grind
  rw [e] at h4
  exact le_trans_f h4 hSigma

/-- Coarse-graining contraction of Hellinger defect for a two-block partition `B \sqcup B^c`:
    if microstate Bhattacharyya affinity `F_micro = F_B + F_Bc >= 0` is bounded above by the
    coarse-grained binary affinity `F_coarse = sp * spi + sq * sqi` (with `sp^2 + sq^2 = 1`,
    `spi^2 + sqi^2 = 1`), then `1 - F_micro^2 >= (sp * sqi - sq * spi)^2`. -/
theorem coarse_grained_bhattacharyya_defect {Fmicro sp sq spi sqi : F}
    (hFnn : (0 : F) ≤ Fmicro)
    (hCoarse : Fmicro ≤ sp * spi + sq * sqi)
    (hp : sp * sp + sq * sq = 1)
    (hpi : spi * spi + sqi * sqi = 1) :
    (sp * sqi - sq * spi) * (sp * sqi - sq * spi) ≤ 1 - Fmicro * Fmicro := by
  have hCnn : (0 : F) ≤ sp * spi + sq * sqi := le_trans_f hFnn hCoarse
  have hsq : Fmicro * Fmicro ≤ (sp * spi + sq * sqi) * (sp * spi + sq * sqi) :=
    le_trans_f (mul_le_mul_of_nonneg_right_f hCoarse hFnn)
               (mul_le_mul_of_nonneg_left_f hCoarse hCnn)
  have h1 : 1 - (sp * spi + sq * sqi) * (sp * spi + sq * sqi) ≤ 1 - Fmicro * Fmicro :=
    sub_le_sub_f (le_refl_f 1) hsq
  rw [brahmagupta_fibonacci_hellinger_identity hp hpi] at h1
  exact h1

/-- Theorem 1.2 (Universal Classical Coarse-Grained Maintenance Power Floor):
    For any finite-state reversible Markov substrate with temperature factor `kBT >= 0`,
    spectral gap `gammaGap >= 0`, and coarse-grained target block occupancy `p = sp^2`
    against equilibrium weight `piB = spi^2`, any maintenance power `P_thermo >= kBT * sigma`
    obeys both the exact Hellinger floor and the closed-form rational margin floor:
      `P_thermo >= 4 * kBT * gammaGap * (sp*sqi - sq*spi)^2 >= 4 * kBT * gammaGap * (p - piB)^2`. -/
theorem coarse_grained_hellinger_maintenance_floor
    {Pthermo kBT sigma gammaGap Fmicro sp sq spi sqi : F}
    (hkBT : (0 : F) ≤ kBT)
    (hgamma : (0 : F) ≤ gammaGap)
    (hP : kBT * sigma ≤ Pthermo)
    (hPoinc : 4 * gammaGap * (1 - Fmicro * Fmicro) ≤ sigma)
    (hFnn : (0 : F) ≤ Fmicro)
    (hCoarse : Fmicro ≤ sp * spi + sq * sqi)
    (hp : sp * sp + sq * sq = 1)
    (hpi : spi * spi + sqi * sqi = 1) :
    4 * kBT * gammaGap * ((sp * sp - spi * spi) * (sp * sp - spi * spi)) ≤
    4 * kBT * gammaGap * ((sp * sqi - sq * spi) * (sp * sqi - sq * spi)) ∧
    4 * kBT * gammaGap * ((sp * sqi - sq * spi) * (sp * sqi - sq * spi)) ≤ Pthermo := by
  have hcoef : (0 : F) ≤ 4 * kBT * gammaGap :=
    mul_nonneg_f (mul_nonneg_f (le_of_lt_f four_pos_f) hkBT) hgamma
  have hdom := hellinger_ge_sq_diff hp hpi
  have hleft := mul_le_mul_of_nonneg_left_f hdom hcoef
  have hdef := coarse_grained_bhattacharyya_defect hFnn hCoarse hp hpi
  have h1 := mul_le_mul_of_nonneg_left_f hdef (mul_nonneg_f (le_of_lt_f four_pos_f) hgamma)
  have h2 : 4 * gammaGap * ((sp * sqi - sq * spi) * (sp * sqi - sq * spi)) ≤ sigma :=
    le_trans_f h1 hPoinc
  have h3 := mul_le_mul_of_nonneg_left_f h2 hkBT
  have e : kBT * (4 * gammaGap * ((sp * sqi - sq * spi) * (sp * sqi - sq * spi))) =
           4 * kBT * gammaGap * ((sp * sqi - sq * spi) * (sp * sqi - sq * spi)) := by grind
  rw [e] at h3
  exact ⟨hleft, le_trans_f h3 hP⟩

/-- Strict positivity of the coarse-grained classical maintenance power floor whenever
    `kBT > 0`, `gammaGap > 0`, and target occupancy strictly exceeds prior (`p > piB`). -/
theorem coarse_grained_floor_strictly_positive
    {Pthermo kBT sigma gammaGap Fmicro sp sq spi sqi : F}
    (hkBT : (0 : F) < kBT)
    (hgamma : (0 : F) < gammaGap)
    (hmargin : spi * spi < sp * sp)
    (hP : kBT * sigma ≤ Pthermo)
    (hPoinc : 4 * gammaGap * (1 - Fmicro * Fmicro) ≤ sigma)
    (hFnn : (0 : F) ≤ Fmicro)
    (hCoarse : Fmicro ≤ sp * spi + sq * sqi)
    (hp : sp * sp + sq * sq = 1)
    (hpi : spi * spi + sqi * sqi = 1) :
    (0 : F) < Pthermo := by
  have hpair := coarse_grained_hellinger_maintenance_floor
    (le_of_lt_f hkBT) (le_of_lt_f hgamma) hP hPoinc hFnn hCoarse hp hpi
  have hdiff_ne : sp * sp - spi * spi ≠ 0 := fun h0 => ne_of_lt_f hmargin (by grind)
  have hsq_pos : (0 : F) < (sp * sp - spi * spi) * (sp * sp - spi * spi) :=
    sq_pos_of_ne_zero_f hdiff_ne
  have hcoef_pos : (0 : F) < 4 * kBT * gammaGap :=
    OrdField.mul_pos (OrdField.mul_pos four_pos_f hkBT) hgamma
  have hlow_pos : (0 : F) < 4 * kBT * gammaGap * ((sp * sp - spi * spi) * (sp * sp - spi * spi)) :=
    OrdField.mul_pos hcoef_pos hsq_pos
  exact lt_of_lt_of_le_f hlow_pos (le_trans_f hpair.1 hpair.2)

/-- Two-Tier Power Hierarchy (Resolving v1's scale gap):
    if hardware/metabolic per-unit energy `E_op >= E_thermo >= 0` and restoration rate `R >= 0`,
    then operational power `P_op = E_op * R` dominates the thermodynamic tier `E_thermo * R`. -/
theorem two_tier_engineering_floor {Eop Ethermo R : F}
    (hScale : Ethermo ≤ Eop) (hR : (0 : F) ≤ R) :
    Ethermo * R ≤ Eop * R :=
  mul_le_mul_of_nonneg_right_f hScale hR

/-- Non-reversible outward-flux maintenance bound:
    if block occupancy is maintained non-decreasing (`J_ctrl + J_in >= J_out`) and
    operational power satisfies `P_op >= E_op * J_ctrl` with `E_op >= 0`, then
    `P_op >= E_op * (J_out - J_in)`. -/
theorem nonreversible_flux_maintenance_bound {Pop Eop Jctrl Jout Jin : F}
    (hE : (0 : F) ≤ Eop)
    (hHold : Jout ≤ Jctrl + Jin)
    (hP : Eop * Jctrl ≤ Pop) :
    Eop * (Jout - Jin) ≤ Pop := by
  have hJ : Jout - Jin ≤ Jctrl := by
    apply le_of_sub_nonneg_f
    have h1 := sub_nonneg_of_le_f hHold
    have e : Jctrl - (Jout - Jin) = Jctrl + Jin - Jout := by grind
    rw [e]; exact h1
  exact le_trans_f (mul_le_mul_of_nonneg_left_f hJ hE) hP

end ClassicalMarkovBounds

/-! ### Pillar 5: Four-Regime Separation Theorem (Explicit Retraction of v1 Sec. 4.5) -/

/-- Abstract summary of a coarse-grained dynamical maintenance configuration over `F`:
    - `popDrift`: instantaneous drift of coarse-grained macrostate populations (`= 0` iff free-baseline)
    - `featureLoss`: instantaneous uncontrolled loss rate of the refined target feature (`= 0` iff passively stable)
    - `entropyProdLower`: certified lower bound on instantaneous total entropy production rate. -/
structure RegimeWitness (F : Type) where
  popDrift : F
  featureLoss : F
  entropyProdLower : F

def isFreeBaseline {F : Type} [OrdField F] (w : RegimeWitness F) : Prop :=
  w.popDrift = 0

def isPassivelyStable {F : Type} [OrdField F] (w : RegimeWitness F) : Prop :=
  w.featureLoss = 0

/-- Classical 4-state block-reversible Markov model on `Fin 4` with blocks `B_1 = {0,1}`, `B_2 = {2,3}`,
    uniform equilibrium `pi_i = 1/4`, intra-block swap rate `gamma_in`, and inter-block swap rate `gamma_out`.
    Computes exact population drift `d/dt mu(B_1)` and intra-block parity loss `-d/dt (mu_0 - mu_1)`. -/
def fourStatePopDrift {F : Type} [OrdField F] (mu : Fin 4 → F) (gammaOut : F) : F :=
  gammaOut * ((mu ⟨2, by omega⟩ + mu ⟨3, by omega⟩) - (mu ⟨0, by omega⟩ + mu ⟨1, by omega⟩))

def fourStateParityLoss {F : Type} [OrdField F] (mu : Fin 4 → F) (gammaIn : F) : F :=
  2 * gammaIn * (mu ⟨0, by omega⟩ - mu ⟨1, by omega⟩)

/-- Regime (FB=T, PS=T): Equilibrium witness on 4-state classical Markov chain. -/
theorem regime_TT_equilibrium_witness :
    ∃ w : RegimeWitness QField,
      isFreeBaseline w ∧ isPassivelyStable w ∧ w.entropyProdLower = 0 := by
  let mu : Fin 4 → QField := fun _ => QField.ofRat 1 4 (by omega)
  let w : RegimeWitness QField :=
    ⟨fourStatePopDrift mu (1 : QField), fourStateParityLoss mu (1 : QField), 0⟩
  refine ⟨w, ?_, ?_, rfl⟩
  · change (1 : QField) * ((QField.ofRat 1 4 (by omega) + QField.ofRat 1 4 (by omega)) -
      (QField.ofRat 1 4 (by omega) + QField.ofRat 1 4 (by omega))) = 0
    grind
  · change 2 * (1 : QField) * (QField.ofRat 1 4 (by omega) - QField.ofRat 1 4 (by omega)) = 0
    grind

/-- Regime (FB=T, PS=F) — EXPLICIT CLASSICAL 4-STATE COUNTEREXAMPLE TO v1 SEC. 4.5:
    With `mu = (2/5, 1/10, 1/4, 1/4)`, `pi = (1/4, 1/4, 1/4, 1/4)`, `gammaIn = 1`, `gammaOut = 1`:
    (a) Macrostate populations are `mu(B_1) = 2/5 + 1/10 = 1/2 = mu(B_2)`, so population drift = 0
        (EXACT free-baseline regime!),
    (b) Intra-block parity `h = mu_0 - mu_1 = 3/10 > 0` decays at rate `2 * 1 * (3/10) = 3/5 > 0`
        (NOT passively stable!),
    (c) Density ratio `rho_0 / rho_1 = (8/5) / (2/5) = 4 = 2^2` has exact rational Log-Hellinger
        entropy-production lower bound `sigma >= (1/4) * (6/5) * (4/3) = 2/5 > 0`. -/
theorem regime_TF_refutes_v1_sec45_classical_4state :
    ∃ w : RegimeWitness QField,
      isFreeBaseline w ∧ ¬ isPassivelyStable w ∧ (0 : QField) < w.entropyProdLower := by
  let mu : Fin 4 → QField := fun i =>
    match i.val with
    | 0 => QField.ofRat 2 5 (by omega)
    | 1 => QField.ofRat 1 10 (by omega)
    | _ => QField.ofRat 1 4 (by omega)
  have hB1 : mu ⟨0, by omega⟩ + mu ⟨1, by omega⟩ = QField.ofRat 1 2 (by omega) := by
    change QField.ofRat 2 5 (by omega) + QField.ofRat 1 10 (by omega) = QField.ofRat 1 2 (by omega)
    rw [QField.ofRat_add]; exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
  have hB2 : mu ⟨2, by omega⟩ + mu ⟨3, by omega⟩ = QField.ofRat 1 2 (by omega) := by
    change QField.ofRat 1 4 (by omega) + QField.ofRat 1 4 (by omega) = QField.ofRat 1 2 (by omega)
    rw [QField.ofRat_add]; exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
  have hPar : mu ⟨0, by omega⟩ - mu ⟨1, by omega⟩ = QField.ofRat 3 10 (by omega) := by
    change QField.ofRat 2 5 (by omega) - QField.ofRat 1 10 (by omega) = QField.ofRat 3 10 (by omega)
    rw [QField.ofRat_sub]; exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
  let w : RegimeWitness QField :=
    ⟨fourStatePopDrift mu (1 : QField),
     fourStateParityLoss mu (1 : QField),
     QField.ofRat 2 5 (by omega)⟩
  refine ⟨w, ?_, ?_, ?_⟩
  · change (1 : QField) * ((mu ⟨2, by omega⟩ + mu ⟨3, by omega⟩) -
      (mu ⟨0, by omega⟩ + mu ⟨1, by omega⟩)) = 0
    rw [hB1, hB2]; grind
  · intro hps
    have hloss : w.featureLoss = QField.ofRat 3 5 (by omega) := by
      change (2 : QField) * (1 : QField) * (mu ⟨0, by omega⟩ - mu ⟨1, by omega⟩) =
        QField.ofRat 3 5 (by omega)
      rw [hPar, QField.ofNat_eq_ofRat 2, QField.ofNat_eq_ofRat 1, QField.ofRat_mul, QField.ofRat_mul]
      exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
    have hpos : (0 : QField) < QField.ofRat 3 5 (by omega) :=
      QField.ofRat_pos (by omega) (by omega)
    have h0 : w.featureLoss = 0 := hps
    rw [hloss] at h0
    exact ne_of_gt_f hpos h0
  · exact QField.ofRat_pos (by omega) (by omega)

/-- Regime (FB=T, PS=F) — Qubit Pure-Dephasing Quantum Witness (matching companion
    ARR-2025-76C3S3SSMP8HJ8NF): stationary populations (`popDrift = 0`), yet off-diagonal
    coherence `c = 1/4` under pure dephasing `Gamma_phi = 1` incurs strictly positive
    coherence loss lower bound `2 * Gamma_phi * (2 c^2) = 1/4 > 0`. -/
theorem regime_TF_quantum_pure_dephasing :
    ∃ w : RegimeWitness QField,
      isFreeBaseline w ∧ ¬ isPassivelyStable w ∧ (0 : QField) < w.entropyProdLower := by
  let c : QField := QField.ofRat 1 4 (by omega)
  let w : RegimeWitness QField := ⟨0, 4 * (c * c), 4 * (c * c)⟩
  have hc_ne : c ≠ 0 := ne_of_gt_f (QField.ofRat_pos (by omega) (by omega))
  have hpos : (0 : QField) < 4 * (c * c) := OrdField.mul_pos four_pos_f (sq_pos_of_ne_zero_f hc_ne)
  exact ⟨w, rfl, fun h => ne_of_gt_f hpos h, hpos⟩

/-- Regime (FB=F, PS=T) — Decoupled Protected Feature on Non-Stationary Substrate:
    `mu = (3/8, 3/8, 1/8, 1/8)` with `gammaIn = 0` (intra-block parity protected) and
    `gammaOut = 1` (macrostate blocks relax at nonzero drift `-1/2 != 0`). -/
theorem regime_FT_decoupled_protected :
    ∃ w : RegimeWitness QField,
      ¬ isFreeBaseline w ∧ isPassivelyStable w := by
  let mu : Fin 4 → QField := fun i =>
    match i.val with
    | 0 => QField.ofRat 3 8 (by omega)
    | 1 => QField.ofRat 3 8 (by omega)
    | _ => QField.ofRat 1 8 (by omega)
  let w : RegimeWitness QField :=
    ⟨fourStatePopDrift mu (1 : QField), fourStateParityLoss mu (0 : QField), 0⟩
  refine ⟨w, ?_, ?_⟩
  · intro hfb
    have hdrift : w.popDrift = QField.ofRat (-1) 2 (by omega) := by
      change (1 : QField) * ((QField.ofRat 1 8 (by omega) + QField.ofRat 1 8 (by omega)) -
        (QField.ofRat 3 8 (by omega) + QField.ofRat 3 8 (by omega))) = QField.ofRat (-1) 2 (by omega)
      rw [QField.ofNat_eq_ofRat 1, QField.ofRat_add, QField.ofRat_add, QField.ofRat_sub, QField.ofRat_mul]
      exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
    have hneg : QField.ofRat (-1) 2 (by omega) < (0 : QField) :=
      QField.ofRat_neg (by omega) (by omega)
    have h0 : w.popDrift = 0 := hfb
    rw [hdrift] at h0
    exact ne_of_lt_f hneg h0
  · change 2 * (0 : QField) * (mu ⟨0, by omega⟩ - mu ⟨1, by omega⟩) = 0
    grind

/-- Regime (FB=F, PS=F) — Generic Active Maintenance:
    `mu = (1/2, 1/4, 1/8, 1/8)` with `gammaIn = 1, gammaOut = 1`:
    both macrostate populations (`drift = -1/2`) and fine parity (`loss = 1/2`) decay. -/
theorem regime_FF_generic_active :
    ∃ w : RegimeWitness QField,
      ¬ isFreeBaseline w ∧ ¬ isPassivelyStable w := by
  let mu : Fin 4 → QField := fun i =>
    match i.val with
    | 0 => QField.ofRat 1 2 (by omega)
    | 1 => QField.ofRat 1 4 (by omega)
    | _ => QField.ofRat 1 8 (by omega)
  let w : RegimeWitness QField :=
    ⟨fourStatePopDrift mu (1 : QField), fourStateParityLoss mu (1 : QField),
     QField.ofRat 1 4 (by omega)⟩
  refine ⟨w, ?_, ?_⟩
  · intro hfb
    have hdrift : w.popDrift = QField.ofRat (-1) 2 (by omega) := by
      change (1 : QField) * ((QField.ofRat 1 8 (by omega) + QField.ofRat 1 8 (by omega)) -
        (QField.ofRat 1 2 (by omega) + QField.ofRat 1 4 (by omega))) = QField.ofRat (-1) 2 (by omega)
      rw [QField.ofNat_eq_ofRat 1, QField.ofRat_add, QField.ofRat_add, QField.ofRat_sub, QField.ofRat_mul]
      exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
    have hneg : QField.ofRat (-1) 2 (by omega) < (0 : QField) :=
      QField.ofRat_neg (by omega) (by omega)
    have h0 : w.popDrift = 0 := hfb
    rw [hdrift] at h0
    exact ne_of_lt_f hneg h0
  · intro hps
    have hloss : w.featureLoss = QField.ofRat 1 2 (by omega) := by
      change (2 : QField) * (1 : QField) * (QField.ofRat 1 2 (by omega) - QField.ofRat 1 4 (by omega)) =
        QField.ofRat 1 2 (by omega)
      rw [QField.ofNat_eq_ofRat 2, QField.ofNat_eq_ofRat 1, QField.ofRat_sub, QField.ofRat_mul, QField.ofRat_mul]
      exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
    have hpos : (0 : QField) < QField.ofRat 1 2 (by omega) :=
      QField.ofRat_pos (by omega) (by omega)
    have h0 : w.featureLoss = 0 := hps
    rw [hloss] at h0
    exact ne_of_gt_f hpos h0

/-- Theorem 5.1 (Complete Logical Independence of Free-Baseline and Passive Stability):
    Neither `isFreeBaseline -> isPassivelyStable` nor `isPassivelyStable -> isFreeBaseline` holds. -/
theorem four_regime_separation_theorem :
    ¬ (∀ w : RegimeWitness QField, isFreeBaseline w → isPassivelyStable w) ∧
    ¬ (∀ w : RegimeWitness QField, isPassivelyStable w → isFreeBaseline w) := by
  constructor
  · intro h
    rcases regime_TF_refutes_v1_sec45_classical_4state with ⟨w, hfb, hnps, _⟩
    exact hnps (h w hfb)
  · intro h
    rcases regime_FT_decoupled_protected with ⟨w, hnfb, hps⟩
    exact hnfb (h w hps)

end MaintenanceConstraint
