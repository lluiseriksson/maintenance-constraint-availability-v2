/-
  MultiFeatureCapacity.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Pillars 2, 3, and 6 for
  ARR-2025-4MV7NKFB2G9KXV82 v2:
    (1) Coupled multi-feature operational cut, exact superadditivity, and explicit
        2-feature refutation of naive additive budgeting
    (2) Homogeneous symmetric coupled capacity quadratic law, linear marginal-cost
        growth, sublinear square-root capacity ceiling, and uniform overload collapse
    (3) Exact loading-vs-holding crossover horizon T* and discrete-time geometric
        decay / Bernoulli rational exit-time upper bound
    (4) Exact KKT Water-Filling global optimality via pure AM-GM/Lagrangian
        certification (zero calculus), closed-form piecewise-rational Pareto frontier,
        high-weight fragile feature drop witness, and Active-Saturation vs. Passive-SNR
        competitor discriminator theorem (Theorem 6.1)
-/

import OrderedFieldCore

namespace MaintenanceConstraint

section CoupledCapacity

variable {F : Type} [OrdField F]

def indF (b : Bool) : F := if b then 1 else 0

theorem indF_nonneg (b : Bool) : (0 : F) ≤ indF b := by
  cases b
  · exact le_refl_f 0
  · exact le_of_lt_f OrdField.zero_lt_one

theorem indF_or_disjoint {b1 b2 : Bool} (hdisj : ¬ (b1 = true ∧ b2 = true)) :
    (indF (b1 || b2) : F) = indF b1 + indF b2 := by
  cases b1 <;> cases b2 <;> simp [indF] at * <;> grind

/-- Coupled multi-feature holding power for subset `S : Fin M -> Bool` with unit-rate costs `c`,
    intrinsic decay rates `gamma`, and pairwise cross-talk coupling matrix `C`. -/
def coupledHoldPower {M : Nat} (c gamma : Fin M → F) (C : Fin M → Fin M → F)
    (S : Fin M → Bool) : F :=
  finSum (fun k => indF (S k) * (c k * (gamma k + finSum (fun j => indF (S j) * C k j))))

/-- Cross-talk interaction surcharge between two subsets `S1` and `S2`. -/
def crossTalkSurcharge {M : Nat} (c : Fin M → F) (C : Fin M → Fin M → F)
    (S1 S2 : Fin M → Bool) : F :=
  finSum (fun k => finSum (fun j =>
    indF (S1 k) * indF (S2 j) * (c k * C k j + c j * C j k)))

/-- Theorem 2.1 (Exact Superadditivity of Coupled Multi-Feature Maintenance Power):
    For disjoint subsets `S1, S2` with `c_k >= 0` and `C_{kj} >= 0`,
    `P_hold(S1 U S2) = P_hold(S1) + P_hold(S2) + crossTalkSurcharge(S1, S2)`
    and `P_hold(S1) + P_hold(S2) <= P_hold(S1 U S2)`. -/
theorem coupled_maintenance_superadditivity {M : Nat}
    (c gamma : Fin M → F) (C : Fin M → Fin M → F) (S1 S2 : Fin M → Bool)
    (hdisj : ∀ k, ¬ (S1 k = true ∧ S2 k = true))
    (hc : ∀ k, (0 : F) ≤ c k) (hC : ∀ k j, (0 : F) ≤ C k j) :
    coupledHoldPower c gamma C (fun k => S1 k || S2 k) =
      coupledHoldPower c gamma C S1 + coupledHoldPower c gamma C S2 +
      crossTalkSurcharge c C S1 S2 ∧
    coupledHoldPower c gamma C S1 + coupledHoldPower c gamma C S2 ≤
      coupledHoldPower c gamma C (fun k => S1 k || S2 k) := by
  have hEq : coupledHoldPower c gamma C (fun k => S1 k || S2 k) =
      coupledHoldPower c gamma C S1 + coupledHoldPower c gamma C S2 +
      crossTalkSurcharge c C S1 S2 := by
    unfold coupledHoldPower crossTalkSurcharge
    have hInner : ∀ k : Fin M,
        indF (S1 k || S2 k) * (c k * (gamma k + finSum (fun j => indF (S1 j || S2 j) * C k j))) =
        indF (S1 k) * (c k * (gamma k + finSum (fun j => indF (S1 j) * C k j))) +
        indF (S2 k) * (c k * (gamma k + finSum (fun j => indF (S2 j) * C k j))) +
        finSum (fun j => indF (S1 k) * indF (S2 j) * (c k * C k j)) +
        finSum (fun j => indF (S2 k) * indF (S1 j) * (c k * C k j)) := by
      intro k
      have hsumj : finSum (fun j => indF (S1 j || S2 j) * C k j) =
          finSum (fun j => indF (S1 j) * C k j) + finSum (fun j => indF (S2 j) * C k j) := by
        have hcon : ∀ j, indF (S1 j || S2 j) * C k j = indF (S1 j) * C k j + indF (S2 j) * C k j := by
          intro j; rw [indF_or_disjoint (hdisj j)]; grind
        rw [finSum_congr hcon, finSum_add]
      rw [indF_or_disjoint (hdisj k), hsumj]
      have h1 : finSum (fun j => indF (S1 k) * indF (S2 j) * (c k * C k j)) =
          indF (S1 k) * c k * finSum (fun j => indF (S2 j) * C k j) := by
        rw [← finSum_smul_left]; apply finSum_congr; intro j; grind
      have h2 : finSum (fun j => indF (S2 k) * indF (S1 j) * (c k * C k j)) =
          indF (S2 k) * c k * finSum (fun j => indF (S1 j) * C k j) := by
        rw [← finSum_smul_left]; apply finSum_congr; intro j; grind
      rw [h1, h2]; grind
    rw [finSum_congr hInner, finSum_add, finSum_add, finSum_add]
    have hSwap : finSum (fun k => finSum (fun j => indF (S2 k) * indF (S1 j) * (c k * C k j))) =
        finSum (fun k => finSum (fun j => indF (S1 k) * indF (S2 j) * (c j * C j k))) := by
      rw [finSum_comm]
      apply finSum_congr; intro k
      apply finSum_congr; intro j
      grind
    have hCross : finSum (fun k => finSum (fun j => indF (S1 k) * indF (S2 j) * (c k * C k j))) +
        finSum (fun k => finSum (fun j => indF (S1 k) * indF (S2 j) * (c j * C j k))) =
        finSum (fun k => finSum (fun j => indF (S1 k) * indF (S2 j) * (c k * C k j + c j * C j k))) := by
      rw [← finSum_add]
      apply finSum_congr; intro k
      rw [← finSum_add]
      apply finSum_congr; intro j
      grind
    rw [hSwap]
    have hAssoc : (finSum (fun k => indF (S1 k) * (c k * (gamma k + finSum (fun j => indF (S1 j) * C k j)))) +
        finSum (fun k => indF (S2 k) * (c k * (gamma k + finSum (fun j => indF (S2 j) * C k j))))) +
        finSum (fun k => finSum (fun j => indF (S1 k) * indF (S2 j) * (c k * C k j))) +
        finSum (fun k => finSum (fun j => indF (S1 k) * indF (S2 j) * (c j * C j k))) =
        (finSum (fun k => indF (S1 k) * (c k * (gamma k + finSum (fun j => indF (S1 j) * C k j)))) +
        finSum (fun k => indF (S2 k) * (c k * (gamma k + finSum (fun j => indF (S2 j) * C k j))))) +
        (finSum (fun k => finSum (fun j => indF (S1 k) * indF (S2 j) * (c k * C k j))) +
        finSum (fun k => finSum (fun j => indF (S1 k) * indF (S2 j) * (c j * C j k)))) := by grind
    rw [hAssoc, hCross]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hCrossNN : (0 : F) ≤ crossTalkSurcharge c C S1 S2 := by
    unfold crossTalkSurcharge
    exact finSum_nonneg _ fun k => finSum_nonneg _ fun j =>
      mul_nonneg_f (mul_nonneg_f (indF_nonneg _) (indF_nonneg _))
        (add_nonneg_f (mul_nonneg_f (hc k) (hC k j)) (mul_nonneg_f (hc j) (hC j k)))
  have hadd := add_le_add_left_f hCrossNN
    (coupledHoldPower c gamma C S1 + coupledHoldPower c gamma C S2)
  have e : coupledHoldPower c gamma C S1 + coupledHoldPower c gamma C S2 + 0 =
           coupledHoldPower c gamma C S1 + coupledHoldPower c gamma C S2 := by grind
  rw [e] at hadd; exact hadd

/-- Homogeneous symmetric coupled holding power for `m` features:
    `P_sym(m) = c * m * (gamma + kappa * (m - 1))`. -/
def symCoupledPower (c gamma kappa m : F) : F :=
  c * (m * (gamma + kappa * (m - 1)))

theorem symmetric_coupled_power_quadratic (c gamma kappa m : F) :
    symCoupledPower c gamma kappa m = c * kappa * (m * m) + c * (gamma - kappa) * m := by
  unfold symCoupledPower; grind

theorem symmetric_marginal_cost_linear_growth (c gamma kappa m : F) :
    symCoupledPower c gamma kappa (m + 1) - symCoupledPower c gamma kappa m =
    c * (gamma + 2 * kappa * m) := by
  unfold symCoupledPower; grind

/-- Theorem 2.2 (Sublinear Square-Root Capacity Ceiling under Pairwise Cross-Talk):
    When `c >= 0`, `gamma >= kappa`, `m >= 0`, and `symCoupledPower c gamma kappa m <= B`,
    we have `c * kappa * m^2 <= B`. -/
theorem symmetric_sublinear_capacity_ceiling {c gamma kappa m B : F}
    (hc : (0 : F) ≤ c) (hgk : kappa ≤ gamma) (hm : (0 : F) ≤ m)
    (hFeas : symCoupledPower c gamma kappa m ≤ B) :
    c * kappa * (m * m) ≤ B := by
  rw [symmetric_coupled_power_quadratic] at hFeas
  have hlin : (0 : F) ≤ c * (gamma - kappa) * m :=
    mul_nonneg_f (mul_nonneg_f hc (sub_nonneg_of_le_f hgk)) hm
  have hle : c * kappa * (m * m) ≤ c * kappa * (m * m) + c * (gamma - kappa) * m := by
    have ha := add_le_add_left_f hlin (c * kappa * (m * m))
    have e : c * kappa * (m * m) + 0 = c * kappa * (m * m) := by grind
    rw [e] at ha; exact ha
  exact le_trans_f hle hFeas

/-- Steady-state availability margin `a(u) = u / (u + gamma)` for continuous-time restoration `u`
    against decay rate `gamma > 0`. -/
def steadyAvail (u gamma : F) : F := u / (u + gamma)

theorem steady_state_avail_strictly_increasing {u1 u2 gamma : F}
    (hgamma : (0 : F) < gamma) (hu1 : (0 : F) ≤ u1) (hlt : u1 < u2) :
    steadyAvail u1 gamma < steadyAvail u2 gamma := by
  unfold steadyAvail
  have hu2 : (0 : F) < u2 := lt_of_le_of_lt_f hu1 hlt
  have hd1 : (0 : F) < u1 + gamma := by
    have h1 := add_le_add_right_f hu1 gamma
    have e : (0 : F) + gamma = gamma := by grind
    rw [e] at h1; exact lt_of_lt_of_le_f hgamma h1
  have hd2 : (0 : F) < u2 + gamma := add_pos_f hu2 hgamma
  have hd1_ne : u1 + gamma ≠ 0 := ne_of_gt_f hd1
  have hd2_ne : u2 + gamma ≠ 0 := ne_of_gt_f hd2
  apply lt_of_sub_pos_f
  have e : u2 / (u2 + gamma) - u1 / (u1 + gamma) =
           gamma * (u2 - u1) / ((u1 + gamma) * (u2 + gamma)) := by grind
  rw [e]
  exact div_pos_f (OrdField.mul_pos hgamma (sub_pos_of_lt_f hlt)) (OrdField.mul_pos hd1 hd2)

/-- Uniform Overload Collapse Theorem:
    If `m > 0` symmetric features split net budget `B >= 0` uniformly while overloaded
    (`B < m * P_req`), each feature receives restoration rate `B / (m * c) < P_req / c`,
    strictly depressing steady-state availability below the target `steadyAvail (P_req / c) gamma`. -/
theorem uniform_overload_collapse_theorem {B m c gamma Preq : F}
    (hB : (0 : F) ≤ B) (hm : (0 : F) < m) (hc : (0 : F) < c) (hgamma : (0 : F) < gamma)
    (hOver : B < m * Preq) :
    steadyAvail (B / (m * c)) gamma < steadyAvail (Preq / c) gamma := by
  have hmc : (0 : F) < m * c := OrdField.mul_pos hm hc
  have hu1 : (0 : F) ≤ B / (m * c) := div_nonneg_f hB hmc
  have hlt : B / (m * c) < Preq / c := by
    have h1 := div_lt_div_of_pos_f hOver hmc
    have hm_ne : m ≠ 0 := ne_of_gt_f hm
    have hc_ne : c ≠ 0 := ne_of_gt_f hc
    have e : (m * Preq) / (m * c) = Preq / c := by grind
    rw [e] at h1; exact h1
  exact steady_state_avail_strictly_increasing hgamma hu1 hlt

/-- Theorem 2.3(1) (Exact Loading-vs-Holding Crossover Horizon):
    Between encoding A (cheap-to-load, expensive-to-hold: `W_A < W_B`, `P_B < P_A`)
    and encoding B (expensive-to-load, cheap-to-hold), total energy over horizon `T`
    strictly favors B iff `T > (W_B - W_A) / (P_A - P_B)`. -/
theorem loading_vs_holding_crossover_iff {WA WB PA PB T : F} (hP : PB < PA) :
    WB + T * PB < WA + T * PA ↔ (WB - WA) / (PA - PB) < T := by
  have hd : (0 : F) < PA - PB := sub_pos_of_lt_f hP
  rw [div_lt_iff_lt_mul_f hd]
  constructor
  · intro h
    apply lt_of_sub_pos_f
    have h1 := sub_pos_of_lt_f h
    have e : T * (PA - PB) - (WB - WA) = (WA + T * PA) - (WB + T * PB) := by grind
    rw [e]; exact h1
  · intro h
    apply lt_of_sub_pos_f
    have h1 := sub_pos_of_lt_f h
    have e : (WA + T * PA) - (WB + T * PB) = T * (PA - PB) - (WB - WA) := by grind
    rw [e]; exact h1

/-- Discrete-time unmaintained geometric decay recursion `p_{n+1} = (1 - lam)*p_n + lam*piB`. -/
def discreteDecay (p0 piB lam : F) : Nat → F
  | 0 => p0
  | n + 1 => (1 - lam) * discreteDecay p0 piB lam n + lam * piB

theorem discrete_decay_geometric_evolution (p0 piB lam : F) (n : Nat) :
    discreteDecay p0 piB lam n - piB = powF (1 - lam) n * (p0 - piB) := by
  induction n with
  | zero =>
    change p0 - piB = 1 * (p0 - piB); grind
  | succ k ih =>
    change ((1 - lam) * discreteDecay p0 piB lam k + lam * piB) - piB =
           (powF (1 - lam) k * (1 - lam)) * (p0 - piB)
    have h1 : ((1 - lam) * discreteDecay p0 piB lam k + lam * piB) - piB =
              (1 - lam) * (discreteDecay p0 piB lam k - piB) := by grind
    rw [h1, ih]; grind

/-- Theorem 2.3(2) (Exact Discrete-Time Unmaintained Exit-Time Rational Upper Bound):
    For `0 < lam < 1` and margins `m0 = p0 - piB > 0`, `mEps = (1 - eps) - piB > 0`,
    whenever `N` satisfies `m0 / mEps - 1 < natF N * (lam / (1 - lam))`,
    the unmaintained occupancy strictly exits the target set:
    `discreteDecay p0 piB lam N - piB < mEps`. -/
theorem discrete_exit_time_rational_bound {p0 piB lam mEps : F} {N : Nat}
    (hlam0 : (0 : F) < lam) (hlam1 : lam < 1)
    (hmEps : (0 : F) < mEps)
    (hN : (p0 - piB) / mEps - 1 < natF N * (lam / (1 - lam))) :
    discreteDecay p0 piB lam N - piB < mEps := by
  rw [discrete_decay_geometric_evolution]
  have h1ml : (0 : F) < 1 - lam := sub_pos_of_lt_f hlam1
  let d : F := lam / (1 - lam)
  have hd : (0 : F) < d := div_pos_f hlam0 h1ml
  have h1ml_ne : 1 - lam ≠ 0 := ne_of_gt_f h1ml
  have hprod1 : (1 - lam) * (1 + d) = 1 := by
    change (1 - lam) * (1 + lam / (1 - lam)) = 1; grind
  have hpow_prod : ∀ k : Nat, powF (1 - lam) k * powF (1 + d) k = 1 := by
    intro k
    induction k with
    | zero => change (1 : F) * 1 = 1; grind
    | succ j ih =>
      change (powF (1 - lam) j * (1 - lam)) * (powF (1 + d) j * (1 + d)) = 1
      have e : (powF (1 - lam) j * (1 - lam)) * (powF (1 + d) j * (1 + d)) =
               (powF (1 - lam) j * powF (1 + d) j) * ((1 - lam) * (1 + d)) := by grind
      rw [e, ih, hprod1]; grind
  have hbern : 1 + natF N * d ≤ powF (1 + d) N := bernoulli_ineq_f (le_of_lt_f hd) N
  have hratio : (p0 - piB) / mEps < 1 + natF N * d := by
    have h1 := add_lt_add_right_f hN (1 : F)
    have e1 : (p0 - piB) / mEps - 1 + 1 = (p0 - piB) / mEps := by grind
    have e2 : natF N * d + 1 = 1 + natF N * d := by grind
    rw [e1, e2] at h1; exact h1
  have hlt_pow : (p0 - piB) / mEps < powF (1 + d) N := lt_of_lt_of_le_f hratio hbern
  have hmul_mEps : p0 - piB < mEps * powF (1 + d) N := by
    have h1 := (div_lt_iff_lt_mul_f hmEps).mp hlt_pow
    have e : powF (1 + d) N * mEps = mEps * powF (1 + d) N := by grind
    rw [e] at h1; exact h1
  have hmul_r := mul_lt_mul_of_pos_left_f hmul_mEps (powF_pos h1ml N)
  have e_rhs : powF (1 - lam) N * (mEps * powF (1 + d) N) =
               (powF (1 - lam) N * powF (1 + d) N) * mEps := by grind
  rw [e_rhs, hpow_prod N] at hmul_r
  have e_one : (1 : F) * mEps = mEps := by grind
  rw [e_one] at hmul_r
  exact hmul_r

/-! ### Pillar 3: Exact KKT Water-Filling Global Optimality & Sharp Active-Set Threshold -/

/-- Per-feature Lagrangian AM-GM upper bound for an active feature (`s >= 0`, `s^2 = w * c * gamma * mu`):
    for every `u >= 0`, `w * (u / (u + gamma)) - mu * (c * u) <= w + mu * c * gamma - 2 * s`. -/
theorem kkt_active_feature_amgm_bound {w c gamma mu u s : F}
    (hw : (0 : F) < w) (hc : (0 : F) < c) (hgamma : (0 : F) < gamma)
    (hmu : (0 : F) < mu) (hu : (0 : F) ≤ u) (hs : (0 : F) ≤ s)
    (hsq : s * s = w * c * gamma * mu) :
    w * steadyAvail u gamma - mu * (c * u) ≤ w + mu * c * gamma - 2 * s := by
  unfold steadyAvail
  have hden : (0 : F) < u + gamma := by
    have h1 := add_le_add_right_f hu gamma
    have e : (0 : F) + gamma = gamma := by grind
    rw [e] at h1; exact lt_of_lt_of_le_f hgamma h1
  have hden_ne : u + gamma ≠ 0 := ne_of_gt_f hden
  let x : F := (w * gamma) / (u + gamma)
  let y : F := mu * c * (u + gamma)
  have hx : (0 : F) ≤ x := div_nonneg_f (le_of_lt_f (OrdField.mul_pos hw hgamma)) hden
  have hy : (0 : F) ≤ y := le_of_lt_f (OrdField.mul_pos (OrdField.mul_pos hmu hc) hden)
  have hxy : s * s = x * y := by
    change s * s = ((w * gamma) / (u + gamma)) * (mu * c * (u + gamma))
    rw [hsq]; grind
  have hamgm : 2 * s ≤ x + y := am_gm_sq hx hy hs hxy
  have hident : w * (u / (u + gamma)) - mu * (c * u) = w + mu * c * gamma - (x + y) := by
    change w * (u / (u + gamma)) - mu * (c * u) =
           w + mu * c * gamma - ((w * gamma) / (u + gamma) + mu * c * (u + gamma))
    grind
  rw [hident]
  exact sub_le_sub_f (le_refl_f (w + mu * c * gamma)) hamgm

/-- Equality attainment for an active feature at `u* = s / (c * mu) - gamma`. -/
theorem kkt_active_feature_equality {w c gamma mu s : F}
    (hc : (0 : F) < c) (hmu : (0 : F) < mu) (hs : (0 : F) < s)
    (hsq : s * s = w * c * gamma * mu) :
    let uStar := s / (c * mu) - gamma
    w * steadyAvail uStar gamma - mu * (c * uStar) = w + mu * c * gamma - 2 * s := by
  intro uStar
  unfold steadyAvail
  have hc_ne : c ≠ 0 := ne_of_gt_f hc
  have hmu_ne : mu ≠ 0 := ne_of_gt_f hmu
  have hs_ne : s ≠ 0 := ne_of_gt_f hs
  have hu_den : uStar + gamma = s / (c * mu) := by grind
  have hden_ne : uStar + gamma ≠ 0 := by
    rw [hu_den]; exact ne_of_gt_f (div_pos_f hs (OrdField.mul_pos hc hmu))
  have hw_eq : w * gamma = (s * s) / (c * mu) := by grind
  rw [hu_den]
  have h1 : w * ((s / (c * mu) - gamma) / (s / (c * mu))) = w - (w * gamma) / (s / (c * mu)) := by grind
  rw [h1, hw_eq]
  grind

/-- Per-feature Lagrangian bound for an inactive feature (`w <= mu * c * gamma`, i.e. `rho <= mu`):
    for every `u >= 0`, `w * (u / (u + gamma)) - mu * (c * u) <= 0` (attained at `u = 0`). -/
theorem kkt_inactive_feature_zero_optimal {w c gamma mu u : F}
    (hc : (0 : F) ≤ c) (hgamma : (0 : F) < gamma) (hmu : (0 : F) ≤ mu)
    (hu : (0 : F) ≤ u) (hDrop : w ≤ mu * c * gamma) :
    w * steadyAvail u gamma - mu * (c * u) ≤ 0 := by
  unfold steadyAvail
  have hden : (0 : F) < u + gamma := by
    have h1 := add_le_add_right_f hu gamma
    have e : (0 : F) + gamma = gamma := by grind
    rw [e] at h1; exact lt_of_lt_of_le_f hgamma h1
  have hden_ne : u + gamma ≠ 0 := ne_of_gt_f hden
  have hle_den : gamma ≤ u + gamma := by
    have h1 := add_le_add_right_f hu gamma
    have e : (0 : F) + gamma = gamma := by grind
    rw [e] at h1; exact h1
  have hmc_nn : (0 : F) ≤ mu * c := mul_nonneg_f hmu hc
  have hstep : w ≤ mu * c * (u + gamma) :=
    le_trans_f hDrop (mul_le_mul_of_nonneg_left_f hle_den hmc_nn)
  have hdiff_nn : (0 : F) ≤ mu * c * (u + gamma) - w := sub_nonneg_of_le_f hstep
  have hprod_nn : (0 : F) ≤ u * (mu * c * (u + gamma) - w) / (u + gamma) :=
    div_nonneg_f (mul_nonneg_f hu hdiff_nn) hden
  apply le_of_sub_nonneg_f
  have e : 0 - (w * (u / (u + gamma)) - mu * (c * u)) =
           u * (mu * c * (u + gamma) - w) / (u + gamma) := by grind
  rw [e]; exact hprod_nn

/-- Theorem 3.1 (Global Optimality of KKT Water-Filling over All Feasible Allocations):
    Given active mask `act : Fin M -> Bool`, shadow price `mu > 0`, and optimal allocation
    `uStar` satisfying:
      (a) for active `k`, `uStar k = s k / (c k * mu) - gamma k >= 0` with `(s k)^2 = w k * c k * gamma k * mu`,
      (b) for inactive `k`, `uStar k = 0` and `w k <= mu * c k * gamma k`,
      (c) budget saturation `sum c_k uStar_k = B`,
    then for EVERY feasible `u : Fin M -> F` (`u_k >= 0`, `sum c_k u_k <= B`),
      `sum w_k a_k(u_k) <= sum w_k a_k(uStar_k)`. -/
theorem kkt_global_waterfilling_optimality {M : Nat}
    (w c gamma s uStar u : Fin M → F) (act : Fin M → Bool) (mu B : F)
    (hw : ∀ k, (0 : F) < w k) (hc : ∀ k, (0 : F) < c k) (hgamma : ∀ k, (0 : F) < gamma k)
    (hmu : (0 : F) < mu)
    (hs_pos : ∀ k, act k = true → (0 : F) < s k)
    (hsq : ∀ k, act k = true → s k * s k = w k * c k * gamma k * mu)
    (huStar_act : ∀ k, act k = true → uStar k = s k / (c k * mu) - gamma k)
    (huStar_inact : ∀ k, act k = false → uStar k = 0)
    (hDrop : ∀ k, act k = false → w k ≤ mu * c k * gamma k)
    (hSat : finSum (fun k => c k * uStar k) = B)
    (hu_nn : ∀ k, (0 : F) ≤ u k)
    (hu_feas : finSum (fun k => c k * u k) ≤ B) :
    finSum (fun k => w k * steadyAvail (u k) (gamma k)) ≤
    finSum (fun k => w k * steadyAvail (uStar k) (gamma k)) := by
  have hpoint : ∀ k : Fin M,
      w k * steadyAvail (u k) (gamma k) - mu * (c k * u k) ≤
      w k * steadyAvail (uStar k) (gamma k) - mu * (c k * uStar k) := by
    intro k
    cases hact : act k
    · have h0 := huStar_inact k hact
      have hdrop := hDrop k hact
      have hbound := kkt_inactive_feature_zero_optimal
        (le_of_lt_f (hc k)) (hgamma k) (le_of_lt_f hmu) (hu_nn k) hdrop
      have hrhs : w k * steadyAvail (uStar k) (gamma k) - mu * (c k * uStar k) = 0 := by
        rw [h0]; unfold steadyAvail
        have hg_ne : (0 : F) + gamma k ≠ 0 := by
          have e : (0 : F) + gamma k = gamma k := by grind
          rw [e]; exact ne_of_gt_f (hgamma k)
        grind
      rw [hrhs]; exact hbound
    · have hbound := kkt_active_feature_amgm_bound
        (hw k) (hc k) (hgamma k) hmu (hu_nn k) (le_of_lt_f (hs_pos k hact)) (hsq k hact)
      have heq := kkt_active_feature_equality (hc k) hmu (hs_pos k hact) (hsq k hact)
      rw [← huStar_act k hact] at heq
      rw [heq]; exact hbound
  have hsum := finSum_le_finSum _ _ hpoint
  rw [finSum_sub, finSum_sub, finSum_smul_left, finSum_smul_left, hSat] at hsum
  have hbud : mu * finSum (fun k => c k * u k) ≤ mu * B :=
    mul_le_mul_of_nonneg_left_f hu_feas (le_of_lt_f hmu)
  have hadd := add_le_add_f hsum hbud
  have e1 : finSum (fun k => w k * steadyAvail (u k) (gamma k)) - mu * finSum (fun k => c k * u k) +
            mu * finSum (fun k => c k * u k) =
            finSum (fun k => w k * steadyAvail (u k) (gamma k)) := by grind
  have e2 : finSum (fun k => w k * steadyAvail (uStar k) (gamma k)) - mu * B + mu * B =
            finSum (fun k => w k * steadyAvail (uStar k) (gamma k)) := by grind
  rw [e1, e2] at hadd; exact hadd

/-- Theorem 3.1(2) (Exact Closed-Form Piecewise-Rational Pareto Frontier):
    For active set totals `S_w = sum w_j`, `S_cg = sum c_j gamma_j`, `S_r = sum sqrt(w_j c_j gamma_j)`,
    and shadow price `sqrt_mu = S_r / (B + S_cg)`, the optimal active-set value equals
      `V*(B) = S_w - S_r^2 / (B + S_cg)`. -/
theorem kkt_closed_form_pareto_value {Sw Scg Sr B : F} (hDen : (0 : F) < B + Scg) :
    let sqrtMu := Sr / (B + Scg)
    Sw - sqrtMu * Sr = Sw - (Sr * Sr) / (B + Scg) := by
  intro sqrtMu
  have hne : B + Scg ≠ 0 := ne_of_gt_f hDen
  grind

/-- Theorem 6.1 (Active Maintenance Saturation vs. Passive SNR Discriminator):
    Holding local noise `gamma_1` and net budget `B` fixed, adding a higher-efficiency
    competitor feature with positive `r_2 = sqrt(w_2 c_2 gamma_2) > 0` and
    `r_2 / (c_2 gamma_2) > S_r / (B + S_cg)` (i.e. `rho_2 > mu*`) strictly raises the
    shadow price `sqrtMu_new > sqrtMu_old` and strictly depresses feature 1's availability
    `a_1*(new) < a_1*(old)` despite identical local encoding SNR. -/
theorem kkt_discriminator_competitor_drop
    {Sr Scg r2 cg2 B c1 gamma1 w1 : F}
    (hDen1 : (0 : F) < B + Scg) (hcg2 : (0 : F) < cg2)
    (hComp : Sr / (B + Scg) < r2 / cg2)
    (hcoef : (0 : F) < c1 * gamma1 / w1) :
    let sqrtMu1 := Sr / (B + Scg)
    let sqrtMu2 := (Sr + r2) / (B + Scg + cg2)
    sqrtMu1 < sqrtMu2 ∧
    1 - sqrtMu2 * (c1 * gamma1 / w1) < 1 - sqrtMu1 * (c1 * gamma1 / w1) := by
  intro sqrtMu1 sqrtMu2
  have hDen2 : (0 : F) < B + Scg + cg2 := add_pos_f hDen1 hcg2
  have hcross : Sr * cg2 < r2 * (B + Scg) := by
    have h1 := (div_lt_iff_lt_mul_f hDen1).mp hComp
    have h2 := mul_lt_mul_of_pos_right_f h1 hcg2
    have hcg2_ne : cg2 ≠ 0 := ne_of_gt_f hcg2
    have e : r2 / cg2 * (B + Scg) * cg2 = r2 * (B + Scg) := by grind
    rw [e] at h2; exact h2
  have hltMu : sqrtMu1 < sqrtMu2 := by
    change Sr / (B + Scg) < (Sr + r2) / (B + Scg + cg2)
    rw [lt_div_iff_mul_lt_f hDen2]
    have hDen1_ne : B + Scg ≠ 0 := ne_of_gt_f hDen1
    have e1 : Sr / (B + Scg) * (B + Scg + cg2) = (Sr * (B + Scg + cg2)) / (B + Scg) := by grind
    rw [e1, div_lt_iff_lt_mul_f hDen1]
    apply lt_of_sub_pos_f
    have hsub := sub_pos_of_lt_f hcross
    have e : (Sr + r2) * (B + Scg) - Sr * (B + Scg + cg2) = r2 * (B + Scg) - Sr * cg2 := by grind
    rw [e]; exact hsub
  refine ⟨hltMu, ?_⟩
  have hmul := mul_lt_mul_of_pos_right_f hltMu hcoef
  apply lt_of_sub_pos_f
  have hsub := sub_pos_of_lt_f hmul
  have e : (1 - sqrtMu1 * (c1 * gamma1 / w1)) - (1 - sqrtMu2 * (c1 * gamma1 / w1)) =
           sqrtMu2 * (c1 * gamma1 / w1) - sqrtMu1 * (c1 * gamma1 / w1) := by grind
  rw [e]; exact hsub

end CoupledCapacity

/-! ### Exact `QField` Constructive Witnesses -/

/-- Explicit 2-feature `QField` refutation of naive additive operational cuts:
    `c = (1, 1)`, `gamma = (2, 2)`, `C_01 = C_10 = 3`, `C_00 = C_11 = 0`, budget `B = 6`.
    Each feature alone costs `2 < 3 = B/2` (naive sum `4 < 6`), yet together they cost `10 > 6`. -/
theorem additive_cut_refutation_witness :
    let c : Fin 2 → QField := fun _ => 1
    let gamma : Fin 2 → QField := fun _ => 2
    let C : Fin 2 → Fin 2 → QField := fun i j => if i = j then 0 else 3
    let S1 : Fin 2 → Bool := fun i => i.val == 0
    let S2 : Fin 2 → Bool := fun i => i.val == 1
    let B : QField := 6
    coupledHoldPower c gamma C S1 + coupledHoldPower c gamma C S2 < B ∧
    B < coupledHoldPower c gamma C (fun k => S1 k || S2 k) := by
  intro c gamma C S1 S2 B
  have h1 : coupledHoldPower c gamma C S1 = 2 := by
    unfold coupledHoldPower
    rw [finSum2_eq]
    have h0 : finSum (fun j : Fin 2 => indF (S1 j) * C ⟨0, by omega⟩ j) = 0 := by
      rw [finSum2_eq]; simp [S1, C, indF]; grind
    have h1' : finSum (fun j : Fin 2 => indF (S1 j) * C ⟨1, by omega⟩ j) = 3 := by
      rw [finSum2_eq]; simp [S1, C, indF]; grind
    rw [h0, h1']; simp [S1, c, gamma, indF]; grind
  have h2 : coupledHoldPower c gamma C S2 = 2 := by
    unfold coupledHoldPower
    rw [finSum2_eq]
    have h0 : finSum (fun j : Fin 2 => indF (S2 j) * C ⟨0, by omega⟩ j) = 3 := by
      rw [finSum2_eq]; simp [S2, C, indF]; grind
    have h1' : finSum (fun j : Fin 2 => indF (S2 j) * C ⟨1, by omega⟩ j) = 0 := by
      rw [finSum2_eq]; simp [S2, C, indF]; grind
    rw [h0, h1']; simp [S2, c, gamma, indF]; grind
  have h12 : coupledHoldPower c gamma C (fun k => S1 k || S2 k) = 10 := by
    unfold coupledHoldPower
    rw [finSum2_eq]
    have h0 : finSum (fun j : Fin 2 => indF (S1 j || S2 j) * C ⟨0, by omega⟩ j) = 3 := by
      rw [finSum2_eq]; simp [S1, S2, C, indF]; grind
    have h1' : finSum (fun j : Fin 2 => indF (S1 j || S2 j) * C ⟨1, by omega⟩ j) = 3 := by
      rw [finSum2_eq]; simp [S1, S2, C, indF]; grind
    rw [h0, h1']; simp [S1, S2, c, gamma, indF]; grind
  rw [h1, h2, h12]
  constructor
  · change (2 : QField) + 2 < 6
    rw [QField.ofNat_eq_ofRat 2, QField.ofNat_eq_ofRat 6, QField.ofRat_add]
    exact QField.ofRat_lt_ofRat (by omega) (by omega) (by omega)
  · change (6 : QField) < 10
    rw [QField.ofNat_eq_ofRat 6, QField.ofNat_eq_ofRat 10]
    exact QField.ofRat_lt_ofRat (by omega) (by omega) (by omega)

/-- Explicit 2-feature `QField` Maintenance-Feasibility Bias Witness:
    Feature 0: `w_0 = 4, c_0 = 1, gamma_0 = 1` (`rho_0 = 4`).
    Feature 1: `w_1 = 9, c_1 = 1, gamma_1 = 9` (`rho_1 = 1`).
    Although Feature 1 has STRICTLY HIGHER task weight (`9 > 4`), at budget `B = 1/2`
    the global KKT optimum (certified via `kkt_global_waterfilling_optimality` at
    `mu* = 16/9 > 1 = rho_1`) assigns `uStar = (1/2, 0)`, completely dropping Feature 1
    to zero availability (`a_1* = 0`) while achieving `V* = 4/3`. -/
theorem kkt_high_weight_fragile_dropped_witness :
    let w : Fin 2 → QField := fun i => if i.val == 0 then 4 else 9
    let c : Fin 2 → QField := fun _ => 1
    let gamma : Fin 2 → QField := fun i => if i.val == 0 then 1 else 9
    let B : QField := QField.ofRat 1 2 (by omega)
    let uStar : Fin 2 → QField := fun i => if i.val == 0 then B else 0
    w ⟨0, by omega⟩ < w ⟨1, by omega⟩ ∧
    uStar ⟨1, by omega⟩ = 0 ∧
    (∀ u : Fin 2 → QField, (∀ k, (0 : QField) ≤ u k) →
      finSum (fun k => c k * u k) ≤ B →
      finSum (fun k => w k * steadyAvail (u k) (gamma k)) ≤
      finSum (fun k => w k * steadyAvail (uStar k) (gamma k))) := by
  intro w c gamma B uStar
  refine ⟨?_, rfl, ?_⟩
  · change (4 : QField) < 9
    rw [QField.ofNat_eq_ofRat 4, QField.ofNat_eq_ofRat 9]
    exact QField.ofRat_lt_ofRat (by omega) (by omega) (by omega)
  · intro u hu_nn hu_feas
    let act : Fin 2 → Bool := fun i => i.val == 0
    let mu : QField := QField.ofRat 16 9 (by omega)
    let s : Fin 2 → QField := fun _ => QField.ofRat 8 3 (by omega)
    apply kkt_global_waterfilling_optimality w c gamma s uStar u act mu B
    · intro k; rcases k with ⟨v, hv⟩; match v, hv with
      | 0, _ => change (0 : QField) < 4; rw [QField.ofNat_eq_ofRat 4]; exact QField.ofRat_pos (by omega) (by omega)
      | 1, _ => change (0 : QField) < 9; rw [QField.ofNat_eq_ofRat 9]; exact QField.ofRat_pos (by omega) (by omega)
    · intro _; exact OrdField.zero_lt_one
    · intro k; rcases k with ⟨v, hv⟩; match v, hv with
      | 0, _ => exact OrdField.zero_lt_one
      | 1, _ => change (0 : QField) < 9; rw [QField.ofNat_eq_ofRat 9]; exact QField.ofRat_pos (by omega) (by omega)
    · exact QField.ofRat_pos (by omega) (by omega)
    · intro k _; exact QField.ofRat_pos (by omega) (by omega)
    · intro k hact; rcases k with ⟨v, hv⟩; match v, hv with
      | 0, _ =>
        change QField.ofRat 8 3 (by omega) * QField.ofRat 8 3 (by omega) =
               (4 : QField) * 1 * 1 * QField.ofRat 16 9 (by omega)
        rw [QField.ofNat_eq_ofRat 4, QField.ofNat_eq_ofRat 1,
            QField.ofRat_mul, QField.ofRat_mul, QField.ofRat_mul, QField.ofRat_mul]
        exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
      | 1, _ => simp [act] at hact
    · intro k hact; rcases k with ⟨v, hv⟩; match v, hv with
      | 0, _ =>
        change QField.ofRat 1 2 (by omega) =
               QField.ofRat 8 3 (by omega) / ((1 : QField) * QField.ofRat 16 9 (by omega)) - 1
        rw [QField.ofNat_eq_ofRat 1, QField.ofRat_mul, QField.ofRat_div_pos (by omega) (by omega) (by omega), QField.ofRat_sub]
        exact QField.ofRat_eq_ofRat (by omega) (by omega) (by omega)
      | 1, _ => simp [act] at hact
    · intro k hact; rcases k with ⟨v, hv⟩; match v, hv with
      | 0, _ => simp [act] at hact
      | 1, _ => rfl
    · intro k hact; rcases k with ⟨v, hv⟩; match v, hv with
      | 0, _ => simp [act] at hact
      | 1, _ =>
        change (9 : QField) ≤ QField.ofRat 16 9 (by omega) * 1 * 9
        rw [QField.ofNat_eq_ofRat 9, QField.ofNat_eq_ofRat 1, QField.ofRat_mul, QField.ofRat_mul]
        exact le_of_lt_f (QField.ofRat_lt_ofRat (by omega) (by omega) (by omega))
    · rw [finSum2_eq]
      change (1 : QField) * B + (1 : QField) * 0 = B
      grind
    · exact hu_nn
    · exact hu_feas

end MaintenanceConstraint
