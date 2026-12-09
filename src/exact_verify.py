"""
Zero-Float Exact Rational & Symbolic Verification Suite for ARR-2025-4MV7NKFB2G9KXV82 v2:
"The Maintenance Constraint: Exact Resource-Feasibility Boundaries, Multi-Feature
Collapse Thresholds, and Encoding-Map Trade-Offs for Finite-Budget Cognitive Availability"

Uses strictly fractions.Fraction and sympy exact rationals/symbolics (0 floats).
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

import sympy as sp


def _rat(num: int, den: int = 1) -> sp.Rational:
    return sp.Rational(num, den)


def _bin_kl(p: sp.Expr, q: sp.Expr) -> sp.Expr:
    return p * sp.log(p / q) + (1 - p) * sp.log((1 - p) / (1 - q))


def _is_ge(lhs: sp.Expr, rhs: sp.Expr) -> bool:
    diff = sp.simplify(lhs - rhs)
    if diff.is_nonnegative is True:
        return True
    # Exact symbolic comparison via SymPy inequality / numerical-free sign check:
    # Use SymPy's exact interval arithmetic (not Python floats) only via sp.Ge / is_positive
    return bool(sp.ask(sp.Q.nonnegative(diff)) is True)


def _exact_ln_lower_atanh(num: int, den: int, order: int = 12) -> Fraction:
    """Strict rational lower bound on ln(num/den) for num >= den > 0 via atanh series."""
    assert num >= den > 0
    t = Fraction(num - den, num + den)
    acc = Fraction(0)
    t_pow = t
    t_sq = t * t
    for k in range(order):
        acc += t_pow / (2 * k + 1)
        t_pow *= t_sq
    return 2 * acc


def _exact_ln_upper_atanh(num: int, den: int, order: int = 12) -> Fraction:
    """Strict rational upper bound on ln(num/den) for num >= den > 0 via geometric tail."""
    assert num >= den > 0
    t = Fraction(num - den, num + den)
    t_sq = t * t
    low = _exact_ln_lower_atanh(num, den, order)
    # Tail <= 2 * t^(2*order+1) / ((2*order+1) * (1 - t^2))
    tail = 2 * (t ** (2 * order + 1)) / ((2 * order + 1) * (1 - t_sq))
    return low + tail


def verify_suite_1_classical_coarse_grained_bounds() -> dict[str, Any]:
    """
    Suite 1: Classical Coarse-Grained Markov Maintenance Power Floor &
    4-Strong-Convexity Discrete/Continuous Binary-KL Dissipation Bounds.
    """
    # 1a. Symbolic proof of 4-strong convexity of binary KL g(p) = d_KL(p || pi_B)
    p, piB, lam, gamma = sp.symbols("p piB lam gamma", positive=True)
    g = p * sp.log(p / piB) + (1 - p) * sp.log((1 - p) / (1 - piB))
    g2 = sp.simplify(sp.diff(g, p, 2))
    expected_g2 = sp.simplify(1 / (p * (1 - p)))
    assert sp.simplify(g2 - expected_g2) == 0
    # g''(p) - 4 = (2p - 1)^2 / (p(1-p)) >= 0
    excess = sp.factor(sp.together(g2 - 4))
    assert sp.simplify(excess - (2 * p - 1) ** 2 / (p * (1 - p))) == 0

    # 1b. Exact discrete-time 4-strong-convexity and Pinsker rational checks on rational grid
    grid_checks = 0
    for pi_num, pi_den in [(1, 2), (1, 4), (1, 5), (1, 10)]:
        pi_f = Fraction(pi_num, pi_den)
        for p_num, p_den in [(3, 5), (3, 4), (4, 5), (9, 10)]:
            p_f = Fraction(p_num, p_den)
            if p_f <= pi_f:
                continue
            for lam_f in [Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)]:
                p_next = (1 - lam_f) * p_f + lam_f * pi_f
                # Exact lower bound on d_KL(p||pi) and upper bound on d_KL(p'||pi)
                # d_KL(x||y) = x ln(x/y) - (1-x) ln((1-y)/(1-x)) for x > y
                def kl_lower(x: Fraction, y: Fraction) -> Fraction:
                    r1 = x / y
                    r2 = (1 - y) / (1 - x)
                    return x * _exact_ln_lower_atanh(r1.numerator, r1.denominator, 14) - (
                        1 - x
                    ) * _exact_ln_upper_atanh(r2.numerator, r2.denominator, 14)

                def kl_upper(x: Fraction, y: Fraction) -> Fraction:
                    r1 = x / y
                    r2 = (1 - y) / (1 - x)
                    return x * _exact_ln_upper_atanh(r1.numerator, r1.denominator, 14) - (
                        1 - x
                    ) * _exact_ln_lower_atanh(r2.numerator, r2.denominator, 14)

                kl_p_low = kl_lower(p_f, pi_f)
                kl_p_up = kl_upper(p_f, pi_f)
                kl_next_up = kl_upper(p_next, pi_f)
                delta_kl_low = kl_p_low - kl_next_up
                # Verify Pinsker: d_KL(p||pi) >= 2 (p - pi)^2
                assert kl_p_low >= 2 * (p_f - pi_f) ** 2
                # Verify 4-strong-convexity discrete floor:
                # Delta D_2 >= 2 * lam * (2 - lam) * (p - pi)^2
                rat_floor = 2 * lam_f * (2 - lam_f) * (p_f - pi_f) ** 2
                assert delta_kl_low >= rat_floor
                # Also verify continuous-time rate (p - pi) ln((p(1-pi))/(pi(1-p))) >= 4(p-pi)^2
                odds_ratio = (p_f * (1 - pi_f)) / (pi_f * (1 - p_f))
                cont_low = (p_f - pi_f) * _exact_ln_lower_atanh(
                    odds_ratio.numerator, odds_ratio.denominator, 14
                )
                assert cont_low >= kl_p_up + 2 * (p_f - pi_f) ** 2
                assert cont_low >= 4 * (p_f - pi_f) ** 2
                grid_checks += 1

    # 1c. Explicit 4-state reversible Markov chain with coarse-grained blocks B_1={0,1}, B_2={2,3}
    # Uniform stationary pi = (1/4, 1/4, 1/4, 1/4)
    # Complete-graph / symmetric jump rate q = 1/4 on every off-diagonal pair -> Q = (1/4) J - I
    # Exact eigenvalues of -Q: 0 (mult 1) and 1 (mult 3) -> spectral gap gamma_gap = 1!
    Q = sp.Matrix(
        [
            [_rat(-3, 4), _rat(1, 4), _rat(1, 4), _rat(1, 4)],
            [_rat(1, 4), _rat(-3, 4), _rat(1, 4), _rat(1, 4)],
            [_rat(1, 4), _rat(1, 4), _rat(-3, 4), _rat(1, 4)],
            [_rat(1, 4), _rat(1, 4), _rat(1, 4), _rat(-3, 4)],
        ]
    )
    eigs = (-Q).eigenvals()
    assert eigs == {sp.Integer(0): 1, sp.Integer(1): 3}
    gamma_gap = Fraction(1, 1)

    # Microstate mu = (1/2, 1/4, 1/8, 1/8): coarse block occupancy p = mu(B_1) = 3/4, pi_B = 1/2
    mu = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)]
    pi_vec = [Fraction(1, 4)] * 4
    rho = [mu[i] / pi_vec[i] for i in range(4)]  # [2, 1, 1/2, 1/2]
    assert sum(mu) == 1 and mu[0] + mu[1] == Fraction(3, 4)

    # Exact symbolic entropy production sigma(mu) = (1/2) sum_{i,j} pi_i Q_{ij} (rho_i - rho_j) ln(rho_i/rho_j)
    sigma_sym = sp.Integer(0)
    for i in range(4):
        for j in range(4):
            if i == j:
                continue
            ri = sp.Rational(rho[i].numerator, rho[i].denominator)
            rj = sp.Rational(rho[j].numerator, rho[j].denominator)
            sigma_sym += sp.Rational(1, 2) * sp.Rational(1, 4) * Q[i, j] * (ri - rj) * sp.log(ri / rj)
    sigma_sym = sp.simplify(sigma_sym)
    # Exact value: (1/32) * [2*(2-1)ln2 + 4*(2-1/2)ln4 + 4*(1-1/2)ln2]
    # = (1/32) * [2 ln2 + 12 ln2 + 2 ln2] = (16/32) ln2 = (1/2) ln2? Let's verify symbolically!
    # Wait: (rho_0 - rho_2) ln(rho_0/rho_2) = (3/2) * ln(4) = 3 ln 2; there are 2 pairs (0,2),(0,3) and symmetric (2,0),(3,0) -> 4 * 3 ln 2 = 12 ln 2
    # Pairs (0,1),(1,0): 2 * 1 * ln 2 = 2 ln 2
    # Pairs (1,2),(1,3),(2,1),(3,1): 4 * (1/2) * ln 2 = 2 ln 2
    # Total sum = 16 ln 2; multiplied by (1/2)*(1/4)*(1/4) = 1/32 -> sigma = (1/2) ln 2?
    # Wait: check sign/factor: (1/2) * (1/4) * (1/4) = 1/32, times 16 ln 2 = (1/2) ln 2?
    # Wait: for Q = (1/4)J - I, Q_{ij} = 1/4, pi_i = 1/4, so pi_i Q_{ij} = 1/16, times 1/2 = 1/32.
    # Let's check against 4 * gamma_gap * (sqrt(p(1-piB)) - sqrt((1-p)piB))^2:
    # p = 3/4, piB = 1/2 -> (sqrt(3/8) - sqrt(1/8))^2 = (3 + 1 - 2*sqrt(3))/8 = (2 - sqrt(3))/4
    # times 4 * 1 = 2 - sqrt(3) approx 0.26795; while (1/2) ln 2 approx 0.34657 > 0.26795 > 4*(1/4)^2 = 1/4 = 0.25!
    assert sp.simplify(sigma_sym - sp.Rational(1, 2) * sp.log(2)) == 0
    sigma_lower_rat = Fraction(1, 2) * _exact_ln_lower_atanh(2, 1, 14)
    # Exact Hellinger floor 4 * 1 * (2 - sqrt(3))/4 = 2 - sqrt(3); check (2 - sqrt(3))^2 vs rational:
    # 2 - sqrt(3) < 2 - 1732/1000 = 268/1000 < sigma_lower_rat (approx 0.34657)
    hellinger_floor_sym = 4 * sp.Integer(1) * (
        sp.sqrt(sp.Rational(3, 4) * sp.Rational(1, 2))
        - sp.sqrt(sp.Rational(1, 4) * sp.Rational(1, 2))
    ) ** 2
    assert sp.simplify(hellinger_floor_sym - (2 - sp.sqrt(3))) == 0
    quad_floor = 4 * gamma_gap * (Fraction(3, 4) - Fraction(1, 2)) ** 2
    assert quad_floor == Fraction(1, 4)
    # Verify exact rational chain: sigma_lower_rat > 27/100 > 2 - sqrt(3) > 1/4
    # Since (2 - 27/100)^2 = (173/100)^2 = 29929/10000 < 3 = 30000/10000 -> 2 - sqrt(3) < 27/100
    # And (2 - 1/4)^2 = (7/4)^2 = 49/16 > 48/16 = 3 -> 2 - sqrt(3) > 1/4
    assert Fraction(173, 100) ** 2 < 3 < Fraction(7, 4) ** 2
    assert sigma_lower_rat > Fraction(27, 100) > quad_floor

    return {
        "grid_checks": grid_checks,
        "four_state_sigma_exact": str(sigma_sym),
        "four_state_hellinger_floor_exact": str(sp.simplify(hellinger_floor_sym)),
        "four_state_quadratic_floor": str(quad_floor),
        "four_state_sigma_rational_lower": str(sigma_lower_rat),
    }


def verify_suite_2_four_regime_separation() -> dict[str, Any]:
    """
    Suite 2: Four-Regime Separation Theorem (Explicit Retraction of v1 Sec. 4.5).
    """
    # Classical 4-state witness for (FB=T, PS=F): mu = (2/5, 1/10, 1/4, 1/4), pi = (1/4)*4
    mu_tf = [Fraction(2, 5), Fraction(1, 10), Fraction(1, 4), Fraction(1, 4)]
    assert sum(mu_tf) == 1
    pop_B1 = mu_tf[0] + mu_tf[1]
    pop_B2 = mu_tf[2] + mu_tf[3]
    assert pop_B1 == Fraction(1, 2) and pop_B2 == Fraction(1, 2)
    pop_drift = pop_B2 - pop_B1
    assert pop_drift == 0  # Free-baseline holds!
    parity = mu_tf[0] - mu_tf[1]
    assert parity == Fraction(3, 10)
    parity_loss = 2 * Fraction(1, 1) * parity
    assert parity_loss == Fraction(3, 5)  # Strictly positive feature loss!

    # Exact entropy production for intra-block transitions 0 <-> 1 at rate gamma_in = 1:
    # sigma = (1/2) * 2 * (1/4) * 1 * (rho_0 - rho_1) * ln(rho_0 / rho_1)
    rho0 = mu_tf[0] / Fraction(1, 4)  # 8/5
    rho1 = mu_tf[1] / Fraction(1, 4)  # 2/5
    assert rho0 == Fraction(8, 5) and rho1 == Fraction(2, 5) and rho0 / rho1 == 4
    sigma_tf_sym = sp.Rational(1, 4) * (sp.Rational(8, 5) - sp.Rational(2, 5)) * sp.log(4)
    assert sp.simplify(sigma_tf_sym - sp.Rational(3, 5) * sp.log(2)) == 0
    sigma_tf_rat_low = Fraction(3, 5) * _exact_ln_lower_atanh(2, 1, 12)
    assert sigma_tf_rat_low > Fraction(2, 5)  # Matches Lean 4 certified lower bound 2/5!

    # Quantum pure-dephasing witness for (FB=T, PS=F): rho = [[1/2, c], [c, 1/2]], c = 1/4, Gamma_phi = 1
    # Coherence C(rho) = ln 2 - H_bin(1/2 + c) = (1/2 + c) ln(1 + 2c) + (1/2 - c) ln(1 - 2c)
    # Loss rate C_dot_loss = 2 * Gamma_phi * c * ln((1 + 2c)/(1 - 2c)) = 2 * (1/4) * ln(3) = (1/2) ln(3)
    c_q = Fraction(1, 4)
    c_dot_low = Fraction(1, 2) * _exact_ln_lower_atanh(3, 1, 12)
    # 2 * Gamma_phi * C(rho) <= 2 * Gamma_phi * (4 c^2 / (1 - 4 c^2))? Better: exact C(rho) upper bound
    c_val_up = (
        (Fraction(1, 2) + c_q) * _exact_ln_upper_atanh(3, 2, 12)
        - (Fraction(1, 2) - c_q) * _exact_ln_lower_atanh(2, 1, 12)
    )
    assert c_dot_low > 2 * c_val_up > Fraction(1, 4)

    # Regime (FB=F, PS=T): mu = (3/8, 3/8, 1/8, 1/8), gamma_in = 0, gamma_out = 1
    mu_ft = [Fraction(3, 8), Fraction(3, 8), Fraction(1, 8), Fraction(1, 8)]
    assert (mu_ft[2] + mu_ft[3]) - (mu_ft[0] + mu_ft[1]) == Fraction(-1, 2)
    assert 2 * Fraction(0, 1) * (mu_ft[0] - mu_ft[1]) == 0

    return {
        "classical_TF_pop_drift": str(pop_drift),
        "classical_TF_parity_loss": str(parity_loss),
        "classical_TF_sigma_exact": str(sp.simplify(sigma_tf_sym)),
        "classical_TF_sigma_rat_lower": str(sigma_tf_rat_low),
        "quantum_TF_cdot_rat_lower": str(c_dot_low),
    }


def verify_suite_3_coupled_capacity_collapse() -> dict[str, Any]:
    """
    Suite 3: Coupled Multi-Feature Superadditivity, Naive Additive-Cut Refutation,
    Symmetric Quadratic Capacity Ceiling, and Uniform Overload Collapse.
    """
    # 3a. 2-feature additive-cut refutation witness
    c = [Fraction(1), Fraction(1)]
    gamma = [Fraction(2), Fraction(2)]
    C = [[Fraction(0), Fraction(3)], [Fraction(3), Fraction(0)]]
    B = Fraction(6)

    def hold_power(S: set[int]) -> Fraction:
        return sum(
            (c[k] * (gamma[k] + sum(C[k][j] for j in S)) for k in S),
            Fraction(0),
        )

    p1 = hold_power({0})
    p2 = hold_power({1})
    p12 = hold_power({0, 1})
    assert p1 == 2 and p2 == 2 and p1 + p2 == 4 < B < p12 == 10
    assert p12 - (p1 + p2) == c[0] * C[0][1] + c[1] * C[1][0] == 6

    # 3b. Symmetric coupled capacity curve: c=1, gamma=2, kappa=1/2
    c_s, g_s, k_s = Fraction(1), Fraction(2), Fraction(1, 2)
    capacities = {}
    for B_int in [10, 25, 50, 100]:
        B_f = Fraction(B_int)
        m_naive = int(B_f // (c_s * g_s))
        m_coupled = 0
        while c_s * (m_coupled + 1) * (g_s + k_s * m_coupled) <= B_f:
            m_coupled += 1
        # Verify square-root ceiling c * kappa * m^2 <= B
        assert c_s * k_s * (m_coupled ** 2) <= B_f
        assert m_coupled < m_naive
        # Verify overload collapse at m_coupled + 1
        m_over = m_coupled + 1
        P_req = c_s * (g_s + k_s * (m_over - 1))
        assert B_f < m_over * P_req
        u_over = B_f / (m_over * c_s)
        u_req = P_req / c_s
        eff_g = g_s + k_s * (m_over - 1)
        assert u_over / (u_over + eff_g) < u_req / (u_req + eff_g)
        capacities[str(B_int)] = {"naive_linear": m_naive, "coupled_exact": m_coupled}

    return {
        "additive_refutation": {"P1": str(p1), "P2": str(p2), "B": str(B), "P12": str(p12)},
        "symmetric_capacities": capacities,
    }


def verify_suite_4_crossover_and_discrete_exit() -> dict[str, Any]:
    """
    Suite 4: Exact Loading-vs-Holding Crossover Horizon T* &
    Discrete-Time Geometric Decay / Bernoulli Exit-Time Upper Bound.
    """
    # Encoding A (cheap-to-load, expensive-to-hold): W_A = 1, P_A = 5
    # Encoding B (expensive-to-load, cheap-to-hold): W_B = 7, P_B = 2
    WA, PA = Fraction(1), Fraction(5)
    WB, PB = Fraction(7), Fraction(2)
    T_star = (WB - WA) / (PA - PB)
    assert T_star == Fraction(2)
    assert WB + Fraction(3, 2) * PB > WA + Fraction(3, 2) * PA
    assert WB + T_star * PB == WA + T_star * PA
    assert WB + Fraction(5, 2) * PB < WA + Fraction(5, 2) * PA

    # Discrete-time geometric decay and Bernoulli rational exit bound
    p0 = Fraction(9, 10)
    piB = Fraction(1, 5)
    eps = Fraction(2, 5)  # threshold 1 - eps = 3/5, so m_eps = 2/5, m_0 = 7/10
    m0 = p0 - piB
    m_eps = (1 - eps) - piB
    exit_checks = {}
    for lam in [Fraction(1, 10), Fraction(1, 5), Fraction(1, 4)]:
        # Exact exit step N_exact = smallest N with (1 - lam)^N * m0 < m_eps
        n_exact = 0
        while ((1 - lam) ** n_exact) * m0 >= m_eps:
            n_exact += 1
        # Bernoulli rational certificate threshold: N_bern = smallest N with (m0/m_eps - 1) < N * lam/(1-lam)
        thresh = (m0 / m_eps - 1) * (1 - lam) / lam
        n_bern = int(thresh) + 1
        assert ((1 - lam) ** n_bern) * m0 < m_eps
        assert n_exact <= n_bern
        exit_checks[str(lam)] = {"n_exact": n_exact, "n_bernoulli_cert": n_bern}

    return {"T_star": str(T_star), "discrete_exit_checks": exit_checks}


def verify_suite_5_kkt_waterfilling_and_discriminator() -> dict[str, Any]:
    """
    Suite 5: Exact KKT Water-Filling Pareto Frontier, High-Weight Fragile Drop Witness,
    and Active-Saturation vs. Passive-SNR Competitor Discriminator.
    """
    # 5a. 4-feature heterogeneous system with perfect-square w_k * c_k * gamma_k so ALL roots are EXACT RATIONALS!
    # Features sorted by rho_k = w_k / (c_k * gamma_k):
    # k=0: w=16, c=1, gamma=1  -> rho=16, r = sqrt(16)=4
    # k=1: w=9,  c=1, gamma=1  -> rho=9,  r = sqrt(9)=3
    # k=2: w=4,  c=1, gamma=1  -> rho=4,  r = sqrt(4)=2
    # k=3: w=16, c=1, gamma=16 -> rho=1,  r = sqrt(256)=16  (HIGH WEIGHT 16, LOW EFFICIENCY 1!)
    w = [Fraction(16), Fraction(9), Fraction(4), Fraction(16)]
    c = [Fraction(1)] * 4
    g = [Fraction(1), Fraction(1), Fraction(1), Fraction(16)]
    r = [Fraction(4), Fraction(3), Fraction(2), Fraction(16)]
    rho = [w[k] / (c[k] * g[k]) for k in range(4)]
    sqrt_rho = [Fraction(4), Fraction(3), Fraction(2), Fraction(1)]
    assert [r[k] ** 2 for k in range(4)] == [w[k] * c[k] * g[k] for k in range(4)]
    assert [sqrt_rho[k] ** 2 for k in range(4)] == rho

    # Exact critical budgets B_crit(m) = sum_{j < m} c_j g_j (sqrt(rho_j / rho_m) - 1)
    B_crit = []
    for m in range(4):
        bc = sum(
            (c[j] * g[j] * (sqrt_rho[j] / sqrt_rho[m] - 1) for j in range(m)),
            Fraction(0),
        )
        B_crit.append(bc)
    assert B_crit == [Fraction(0), Fraction(1, 3), Fraction(3, 2), Fraction(6)]

    # Verify exact KKT solution at one rational budget inside each of the 4 active-set phases
    phase_budgets = [Fraction(1, 6), Fraction(1), Fraction(3), Fraction(10)]
    phase_report = []
    for phase_idx, B_val in enumerate(phase_budgets):
        active_cnt = phase_idx + 1
        S_w = sum(w[:active_cnt], Fraction(0))
        S_cg = sum((c[j] * g[j] for j in range(active_cnt)), Fraction(0))
        S_r = sum(r[:active_cnt], Fraction(0))
        sqrt_mu = S_r / (B_val + S_cg)
        mu = sqrt_mu ** 2
        u_star = [
            (r[j] / (c[j] * sqrt_mu) - g[j] if j < active_cnt else Fraction(0))
            for j in range(4)
        ]
        assert all(u_star[j] > 0 for j in range(active_cnt))
        assert all(u_star[j] == 0 for j in range(active_cnt, 4))
        assert all(rho[j] > mu for j in range(active_cnt))
        assert all(rho[j] <= mu for j in range(active_cnt, 4))
        assert sum(c[j] * u_star[j] for j in range(4)) == B_val
        V_direct = sum(w[j] * u_star[j] / (u_star[j] + g[j]) for j in range(4))
        V_formula = S_w - (S_r ** 2) / (B_val + S_cg)
        assert V_direct == V_formula
        # Symbolic check of envelope theorem dV*/dB = mu* and strict concavity d2V*/dB2 < 0
        B_sym = sp.Symbol("B", positive=True)
        V_sym = sp.Rational(S_w.numerator, S_w.denominator) - (
            sp.Rational(S_r.numerator, S_r.denominator) ** 2
        ) / (B_sym + sp.Rational(S_cg.numerator, S_cg.denominator))
        dV = sp.diff(V_sym, B_sym)
        d2V = sp.diff(V_sym, B_sym, 2)
        assert sp.simplify(dV.subs(B_sym, sp.Rational(B_val.numerator, B_val.denominator)) - sp.Rational(mu.numerator, mu.denominator)) == 0
        assert sp.simplify(d2V.subs(B_sym, sp.Rational(B_val.numerator, B_val.denominator))) < 0
        phase_report.append(
            {
                "active_count": active_cnt,
                "B": str(B_val),
                "mu_star": str(mu),
                "V_star": str(V_formula),
                "u_star": [str(x) for x in u_star],
            }
        )

    # 5b. 2-feature High-Weight Fragile Drop Witness (matching Lean 4 theorem)
    w2, g2, B2 = [Fraction(4), Fraction(9)], [Fraction(1), Fraction(9)], Fraction(1, 2)
    u2_star = [Fraction(1, 2), Fraction(0)]
    V2_star = w2[0] * u2_star[0] / (u2_star[0] + g2[0])
    assert V2_star == Fraction(4, 3)
    # Exhaustive rational grid check on feasible simplex u0 + u1 = 1/2
    for num in range(1, 20):
        u1 = Fraction(num, 40)
        u0 = B2 - u1
        V_alt = w2[0] * u0 / (u0 + g2[0]) + w2[1] * u1 / (u1 + g2[1])
        assert V_alt < V2_star

    # 5c. Theorem 6.1 Competitor-Drop Discriminator (fixed gamma_1 = 1, fixed B = 1)
    # Solo feature 1: w=4, c=1, gamma=1 (r=2, rho=4) -> at B=1: sqrt_mu = 2/(1+1) = 1, a_1 = 1 - 1*(1/2) = 1/2
    # Add higher-efficiency competitor 0: w=16, c=1, gamma=1 (r=4, rho=16 > mu=1):
    # Joint at B=1: sqrt_mu = (4+2)/(1+1+1) = 2 -> a_1_new = 1 - 2*(1/2) = 0 (complete drop to 0!)
    # Even at B=2: solo a_1 = 2/3; with competitor 0: sqrt_mu = 6/(2+2) = 3/2, a_1_new = 1 - (3/2)*(1/2) = 1/4 < 2/3!
    a1_solo_B2 = Fraction(2, 3)
    sqrt_mu_joint_B2 = Fraction(6, 4)
    a1_joint_B2 = 1 - sqrt_mu_joint_B2 * Fraction(1, 2)
    assert a1_joint_B2 == Fraction(1, 4) < a1_solo_B2

    return {
        "critical_budgets": [str(x) for x in B_crit],
        "phases": phase_report,
        "high_weight_drop_V_star": str(V2_star),
        "discriminator_B2": {"a1_solo": str(a1_solo_B2), "a1_with_competitor": str(a1_joint_B2)},
    }


def verify_suite_6_encoding_active_inference_duality() -> dict[str, Any]:
    """
    Suite 6: Encoding Non-Invariance, Dimensional Scale Invariance, Policy-Switch Threshold,
    and Discrete Non-Convex Pareto Duality-Gap Witness.
    """
    # 6a. Symbolic dimensional invariance under energy scale alpha and time scale tau
    F_var, P, tilde_lam, beta_eff, T, alpha, tau = sp.symbols(
        "F_var P tilde_lam beta_eff T alpha tau", positive=True
    )
    J_orig = F_var + (tilde_lam * beta_eff * T) * P
    J_scaled = F_var + (tilde_lam * (beta_eff / alpha) * (tau * T)) * ((alpha / tau) * P)
    assert sp.simplify(J_orig - J_scaled) == 0

    # 6b. Exact policy-switch threshold lambda_sw = (F2 - F1) / (P1 - P2)
    e1 = (Fraction(1), Fraction(10))
    em = (Fraction(4), Fraction(6))
    e2 = (Fraction(5), Fraction(2))
    lam_sw_12 = (e2[0] - e1[0]) / (e1[1] - e2[1])
    assert lam_sw_12 == Fraction(1, 2)

    # 6c. Discrete non-convex Pareto duality gap at B = 7 across dense rational lambda grid
    B_hard = Fraction(7)
    assert em[1] <= B_hard < e1[1] and em[0] < e2[0]
    for num in range(0, 100):
        lam = Fraction(num, 20)
        j1 = e1[0] + lam * e1[1]
        jm = em[0] + lam * em[1]
        j2 = e2[0] + lam * e2[1]
        assert min(j1, j2) < jm  # em is strictly unreachable for EVERY lambda >= 0!

    # Check exact duality gap at B = 7: max_{lam >= 0} (min_i(F_i + lam P_i) - lam B)
    # At lam = 1/2: min(1+5, 4+3, 5+1) - (1/2)*7 = 6 - 7/2 = 5/2 < 4 = F*(7), gap = 3/2!
    dual_opt = (e1[0] + lam_sw_12 * e1[1]) - lam_sw_12 * B_hard
    duality_gap = em[0] - dual_opt
    assert dual_opt == Fraction(5, 2) and duality_gap == Fraction(3, 2)

    return {
        "lambda_sw_12": str(lam_sw_12),
        "hard_budget_opt_F": str(em[0]),
        "lagrangian_dual_opt": str(dual_opt),
        "exact_duality_gap": str(duality_gap),
    }


def verify_suite_7_two_tier_scale_audit() -> dict[str, Any]:
    """
    Suite 7: Exact Rational Tier I (Thermodynamic) vs. Tier II (CMOS / Cortical) Scale Audit.
    Separates universal physical floor k_B T from hardware/metabolic energy-per-bit multipliers.
    """
    # Exact SI Boltzmann constant k_B = 1.380649e-23 J/K = 1380649 / 10^29 J/K
    k_B = Fraction(1380649, 10 ** 29)
    T_bio = Fraction(310, 1)  # 310 K
    kBT = k_B * T_bio  # exact rational Joules
    # Landauer bit energy lower bound: kBT * ln 2
    E_landauer_low = kBT * _exact_ln_lower_atanh(2, 1, 12)
    # Representative Tier II operational scales (exact rational Joules per refresh/vesicle/SRAM-op):
    # CMOS SRAM refresh op ~ 1 fJ = 10^-15 J; cortical synaptic vesicle/ATP cost ~ 10^-13 J (Attwell-Laughlin order)
    E_cmos = Fraction(1, 10 ** 15)
    E_cortical_syn = Fraction(1, 10 ** 13)
    ratio_cmos = E_cmos / E_landauer_low
    ratio_cortical = E_cortical_syn / E_landauer_low
    assert ratio_cmos > 10 ** 5
    assert ratio_cortical > 10 ** 7

    return {
        "kBT_310K_J_exact": str(kBT),
        "cmos_over_landauer_floor_int": int(ratio_cmos),
        "cortical_over_landauer_floor_int": int(ratio_cortical),
    }


def run_all_suites(write_json: bool = True) -> dict[str, Any]:
    results = {
        "suite_1_classical_coarse_grained": verify_suite_1_classical_coarse_grained_bounds(),
        "suite_2_four_regime_separation": verify_suite_2_four_regime_separation(),
        "suite_3_coupled_capacity_collapse": verify_suite_3_coupled_capacity_collapse(),
        "suite_4_crossover_and_exit": verify_suite_4_crossover_and_discrete_exit(),
        "suite_5_kkt_waterfilling": verify_suite_5_kkt_waterfilling_and_discriminator(),
        "suite_6_encoding_active_inference": verify_suite_6_encoding_active_inference_duality(),
        "suite_7_two_tier_scale_audit": verify_suite_7_two_tier_scale_audit(),
    }
    if write_json:
        out_path = Path(__file__).resolve().parent.parent / "data" / "exact_certificates.json"
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return results


def main() -> int:
    results = run_all_suites(write_json=True)
    print(f"EXACT VERIFICATION PASSED: {len(results)}/7 zero-float rational/symbolic suites verified.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
