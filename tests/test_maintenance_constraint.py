"""Pytest suite for ARR-2025-4MV7NKFB2G9KXV82 v2 (zero-float exact verification)."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    count, violations = ast_zero_float_audit.run_audit(ROOT)
    assert count >= 3
    assert violations == []


def test_suite_1_classical_coarse_grained_bounds() -> None:
    res = exact_verify.verify_suite_1_classical_coarse_grained_bounds()
    assert res["grid_checks"] >= 32
    assert res["four_state_quadratic_floor"] == "1/4"


def test_suite_2_four_regime_separation() -> None:
    res = exact_verify.verify_suite_2_four_regime_separation()
    assert res["classical_TF_pop_drift"] == "0"
    assert res["classical_TF_parity_loss"] == "3/5"


def test_suite_3_coupled_capacity_collapse() -> None:
    res = exact_verify.verify_suite_3_coupled_capacity_collapse()
    assert res["additive_refutation"]["P12"] == "10"
    assert res["symmetric_capacities"]["100"]["coupled_exact"] < res["symmetric_capacities"]["100"]["naive_linear"]


def test_suite_4_crossover_and_discrete_exit() -> None:
    res = exact_verify.verify_suite_4_crossover_and_discrete_exit()
    assert res["T_star"] == "2"


def test_suite_5_kkt_waterfilling_and_discriminator() -> None:
    res = exact_verify.verify_suite_5_kkt_waterfilling_and_discriminator()
    assert res["critical_budgets"] == ["0", "1/3", "3/2", "6"]
    assert res["high_weight_drop_V_star"] == "4/3"
    assert res["discriminator_B2"]["a1_with_competitor"] == "1/4"


def test_suite_6_encoding_active_inference_duality() -> None:
    res = exact_verify.verify_suite_6_encoding_active_inference_duality()
    assert res["lambda_sw_12"] == "1/2"
    assert res["exact_duality_gap"] == "3/2"


def test_suite_7_two_tier_scale_audit() -> None:
    res = exact_verify.verify_suite_7_two_tier_scale_audit()
    assert res["cmos_over_landauer_floor_int"] > 100000
    assert res["cortical_over_landauer_floor_int"] > 10000000
