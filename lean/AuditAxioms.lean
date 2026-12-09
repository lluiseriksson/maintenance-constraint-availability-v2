/-
  AuditAxioms.lean
  Axiom-purity audit for ALL 57 headline declarations across:
    - OrderedFieldCore.lean (15 audited declarations)
    - MarkovMaintenanceBounds.lean (15 audited declarations)
    - MultiFeatureCapacity.lean (17 audited declarations)
    - EncodingActiveInference.lean (10 audited declarations)
  Verifies that every theorem depends strictly on standard Lean 4 axioms
  subset of `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`,
  zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
-/

import OrderedFieldCore
import MarkovMaintenanceBounds
import MultiFeatureCapacity
import EncodingActiveInference

open MaintenanceConstraint

-- OrderedFieldCore.lean (13 declarations)
#print axioms QField.instOrdFieldQField
#print axioms bernoulli_ineq_f
#print axioms am_gm_sq
#print axioms am_gm_sq_eq_iff
#print axioms lagrange_identity_finSum
#print axioms cauchy_schwarz_finSum
#print axioms cauchy_schwarz_coarse_graining_block
#print axioms brahmagupta_fibonacci_hellinger_identity
#print axioms hellinger_ge_sq_diff
#print axioms atanhTwicePartial_mono
#print axioms atanhTwicePartial_ge_linear
#print axioms log_hellinger_partial_sum_bound
#print axioms strong_convexity_discrete_kl_step
#print axioms strong_convexity_discrete_pinsker_floor
#print axioms strong_convexity_continuous_kl_rate

-- MarkovMaintenanceBounds.lean (15 declarations)
#print axioms dirichletForm_nonneg
#print axioms dirichletForm_symm
#print axioms classical_microstate_entropy_prod_ge_dirichlet
#print axioms poincare_hellinger_variance_bound
#print axioms coarse_grained_bhattacharyya_defect
#print axioms coarse_grained_hellinger_maintenance_floor
#print axioms coarse_grained_floor_strictly_positive
#print axioms two_tier_engineering_floor
#print axioms nonreversible_flux_maintenance_bound
#print axioms regime_TT_equilibrium_witness
#print axioms regime_TF_refutes_v1_sec45_classical_4state
#print axioms regime_TF_quantum_pure_dephasing
#print axioms regime_FT_decoupled_protected
#print axioms regime_FF_generic_active
#print axioms four_regime_separation_theorem

-- MultiFeatureCapacity.lean (14 declarations)
#print axioms coupled_maintenance_superadditivity
#print axioms symmetric_coupled_power_quadratic
#print axioms symmetric_marginal_cost_linear_growth
#print axioms symmetric_sublinear_capacity_ceiling
#print axioms steady_state_avail_strictly_increasing
#print axioms uniform_overload_collapse_theorem
#print axioms loading_vs_holding_crossover_iff
#print axioms discrete_decay_geometric_evolution
#print axioms discrete_exit_time_rational_bound
#print axioms kkt_active_feature_amgm_bound
#print axioms kkt_active_feature_equality
#print axioms kkt_inactive_feature_zero_optimal
#print axioms kkt_global_waterfilling_optimality
#print axioms kkt_closed_form_pareto_value
#print axioms kkt_discriminator_competitor_drop
#print axioms additive_cut_refutation_witness
#print axioms kkt_high_weight_fragile_dropped_witness

-- EncodingActiveInference.lean (10 declarations)
#print axioms dimensional_calibration_invariance
#print axioms revealed_preference_power_monotone
#print axioms revealed_preference_free_energy_monotone
#print axioms policy_switch_exact_threshold_iff
#print axioms lagrangian_weak_duality_bound
#print axioms maintenance_feasibility_bias_selection
#print axioms global_workspace_broadcast_requires_maintenance
#print axioms encoding_infimum_lower_bound
#print axioms encoding_non_invariance_obstruction
#print axioms discrete_pareto_nonconvex_duality_gap_witness
