"""
Generate publication-grade vector PDF figures for ARR-2025-4MV7NKFB2G9KXV82 v2.
Note: scripts/generate_figures.py renders matplotlib figures only; all formal
verification lives in lean/ (Lean 4.36.0) and zero-float src/ + tests/.
"""

from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = Path(__file__).resolve().parent.parent / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "figure.dpi": 300,
    }
)


def make_fig1_classical_floors() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.6))

    # Panel A: Classical binary-KL rate vs Hellinger floor vs rational quadratic floor (pi_B = 1/5)
    pi_b = 0.2
    p = np.linspace(pi_b + 1e-4, 0.96, 400)
    kl_rate = (p - pi_b) * np.log((p * (1.0 - pi_b)) / (pi_b * (1.0 - p)))
    hellinger_floor = 4.0 * (np.sqrt(p * (1.0 - pi_b)) - np.sqrt((1.0 - p) * pi_b)) ** 2
    quad_floor = 4.0 * (p - pi_b) ** 2

    ax1.plot(p, kl_rate, color="#1b4f72", lw=2.0, label=r"Exact KL rate $\dot{D}_2(p)/\gamma$")
    ax1.plot(
        p,
        hellinger_floor,
        color="#1e8449",
        lw=1.8,
        ls="--",
        label=r"Hellinger floor $4(\sqrt{p(1-\pi_B)}-\sqrt{(1-p)\pi_B})^2$",
    )
    ax1.plot(
        p,
        quad_floor,
        color="#b03a2e",
        lw=1.6,
        ls=":",
        label=r"Rational floor $4(p-\pi_B)^2$",
    )
    ax1.fill_between(p, 0, quad_floor, color="#b03a2e", alpha=0.07)
    ax1.set_xlim(0.2, 0.97)
    ax1.set_ylim(0, 4.2)
    ax1.set_xlabel(r"Target block occupancy $p = 1 - \varepsilon$ ($\pi_B = 1/5$)")
    ax1.set_ylabel(r"Normalized dissipation rate $\sigma / \gamma$")
    ax1.set_title(r"(a) Classical Coarse-Grained Dissipation Floors")
    ax1.legend(loc="upper left", frameon=False)
    ax1.grid(True, alpha=0.25, ls=":")

    # Panel B: Discrete-time decay vs Bernoulli rational envelope
    p0, pi_b2, eps, lam = 0.9, 0.2, 0.4, 0.2
    m0 = p0 - pi_b2
    m_eps = (1.0 - eps) - pi_b2
    ns = np.arange(0, 11)
    exact_margin = ((1.0 - lam) ** ns) * m0
    d = lam / (1.0 - lam)
    bern_env = m0 / (1.0 + ns * d)

    ax2.plot(ns, exact_margin, "o-", color="#1b4f72", lw=1.8, ms=4.5, label=r"Exact margin $(1-\lambda)^n (p_0-\pi_B)$")
    ax2.plot(ns, bern_env, "s--", color="#7d3c98", lw=1.6, ms=4.0, label=r"Bernoulli envelope $(p_0-\pi_B)/(1+n\frac{\lambda}{1-\lambda})$")
    ax2.axhline(m_eps, color="#b03a2e", lw=1.4, ls="-.", label=r"Readout threshold $m_\varepsilon = 1-\varepsilon-\pi_B$")
    ax2.axvline(3, color="#1b4f72", lw=1.0, ls=":", alpha=0.8)
    ax2.axvline(4, color="#7d3c98", lw=1.0, ls=":", alpha=0.8)
    ax2.annotate(r"$N_{\mathrm{exit}}=3$", xy=(3, 0.36), xytext=(1.35, 0.22),
                 arrowprops=dict(arrowstyle="->", color="#1b4f72", lw=0.9), fontsize=8.5, color="#1b4f72")
    ax2.annotate(r"$N_{\mathrm{cert}}=4$", xy=(4, 0.35), xytext=(5.2, 0.49),
                 arrowprops=dict(arrowstyle="->", color="#7d3c98", lw=0.9), fontsize=8.5, color="#7d3c98")
    ax2.set_xlim(0, 10)
    ax2.set_ylim(0, 0.78)
    ax2.set_xlabel(r"Unmaintained discrete steps $n$ ($\lambda = 1/5$)")
    ax2.set_ylabel(r"Availability margin $p_n - \pi_B$")
    ax2.set_title(r"(b) Discrete-Time Decay and Exit-Time Certificate")
    ax2.legend(loc="upper right", frameon=False)
    ax2.grid(True, alpha=0.25, ls=":")

    fig.tight_layout(w_pad=2.0)
    fig.savefig(OUT_DIR / "fig1_classical_floors.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2_capacity_collapse() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.6))

    # Panel A: Coupled sublinear capacity vs naive additive linear capacity (c=1, gamma=2, kappa=1/2)
    B = np.linspace(0, 100, 400)
    c_s, g_s, k_s = 1.0, 2.0, 0.5
    m_naive = np.floor(B / (c_s * g_s))
    # Solve k_s m^2 + (g_s - k_s) m <= B -> m = floor((-(g-k) + sqrt((g-k)^2 + 4 k B))/(2k))
    m_coupled = np.floor((-(g_s - k_s) + np.sqrt((g_s - k_s) ** 2 + 4.0 * k_s * B)) / (2.0 * k_s))
    m_sqrt_ceil = np.sqrt(B / (c_s * k_s))

    ax1.step(B, m_naive, where="post", color="#7f8c8d", lw=1.7, ls="--", label=r"Naive additive ($\kappa=0$): $\lfloor B/(c\gamma)\rfloor$")
    ax1.step(B, m_coupled, where="post", color="#1b4f72", lw=2.0, label=r"Exact coupled ($\kappa=1/2$): $m_{\max}(B)$")
    ax1.plot(B, m_sqrt_ceil, color="#1e8449", lw=1.4, ls=":", label=r"Ceiling $\sqrt{B/(c\kappa)}$ (Thm. 2.2)")
    ax1.fill_between(B, m_coupled, m_naive, step="post", color="#b03a2e", alpha=0.12, label="Overload collapse zone")
    ax1.set_xlim(0, 100)
    ax1.set_ylim(0, 52)
    ax1.set_xlabel(r"Net active maintenance budget $B_{\mathrm{net}}$ ($c=1, \gamma=2$)")
    ax1.set_ylabel(r"Max maintainable features $m_{\max}$")
    ax1.set_title(r"(a) Sublinear Coupled Capacity Ceiling")
    ax1.legend(loc="upper left", frameon=False)
    ax1.grid(True, alpha=0.25, ls=":")

    # Panel B: Loading vs Holding crossover (W_A=1, P_A=5 vs W_B=7, P_B=2 -> T* = 2)
    T = np.linspace(0, 5.0, 200)
    E_A = 1.0 + 5.0 * T
    E_B = 7.0 + 2.0 * T
    ax2.plot(T, E_A, color="#b03a2e", lw=2.0, label=r"Encoding A: cheap load ($W_A=1$), high hold ($P_A=5$)")
    ax2.plot(T, E_B, color="#1b4f72", lw=2.0, label=r"Encoding B: costly load ($W_B=7$), low hold ($P_B=2$)")
    ax2.axvline(2.0, color="#1e8449", lw=1.4, ls="--")
    ax2.scatter([2.0], [11.0], color="#1e8449", zorder=5, s=42)
    ax2.axvspan(0, 2.0, color="#b03a2e", alpha=0.06)
    ax2.axvspan(2.0, 5.0, color="#1b4f72", alpha=0.06)
    ax2.text(0.45, 22.5, "Loading-dominated\n(A cheaper)", fontsize=8.3, color="#b03a2e")
    ax2.text(2.45, 22.5, "Holding-dominated\n(B cheaper)", fontsize=8.3, color="#1b4f72")
    ax2.annotate(r"$T^\star = \frac{W_B-W_A}{P_A-P_B} = 2$", xy=(2.0, 11.0), xytext=(2.45, 6.2),
                 arrowprops=dict(arrowstyle="->", color="#1e8449", lw=1.0), fontsize=8.8, color="#1e8449")
    ax2.set_xlim(0, 5.0)
    ax2.set_ylim(0, 27)
    ax2.set_xlabel(r"Required readout latency / holding horizon $T$")
    ax2.set_ylabel(r"Total energy $E_{\mathrm{tot}}(T) = W^{\mathrm{load}} + T P_{\mathrm{hold}}$")
    ax2.set_title(r"(b) Exact Loading-vs-Holding Crossover $T^\star$")
    ax2.legend(loc="lower right", frameon=False, fontsize=7.7)
    ax2.grid(True, alpha=0.25, ls=":")

    fig.tight_layout(w_pad=2.0)
    fig.savefig(OUT_DIR / "fig2_capacity_collapse.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3_kkt_waterfilling() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.6))

    # 4-feature exact KKT water-filling: w=(16,9,4,16), c=(1,1,1,1), gamma=(1,1,1,16)
    w = np.array([16.0, 9.0, 4.0, 16.0])
    c = np.array([1.0, 1.0, 1.0, 1.0])
    g = np.array([1.0, 1.0, 1.0, 16.0])
    r = np.sqrt(w * c * g)  # [4, 3, 2, 16]
    rho = w / (c * g)       # [16, 9, 4, 1]
    B_crit = [0.0, 1.0 / 3.0, 1.5, 6.0]

    Bs = np.linspace(0.0, 14.0, 500)
    avails = np.zeros((4, len(Bs)))
    V_star = np.zeros_like(Bs)
    for idx, B in enumerate(Bs):
        act = 1
        for k in range(1, 4):
            if B > B_crit[k]:
                act = k + 1
        S_w = np.sum(w[:act])
        S_cg = np.sum(c[:act] * g[:act])
        S_r = np.sum(r[:act])
        sqrt_mu = S_r / (B + S_cg)
        V_star[idx] = S_w - (S_r ** 2) / (B + S_cg)
        for j in range(act):
            avails[j, idx] = max(0.0, 1.0 - sqrt_mu * np.sqrt(c[j] * g[j] / w[j]))

    colors = ["#1b4f72", "#1e8449", "#d68910", "#b03a2e"]
    labels = [
        r"$k=1$ ($w=16,\gamma=1,\rho=16$)",
        r"$k=2$ ($w=9,\gamma=1,\rho=9$)",
        r"$k=3$ ($w=4,\gamma=1,\rho=4$)",
        r"$k=4$ ($w=16,\gamma=16,\rho=1$)",
    ]
    for j in range(4):
        ax1.plot(Bs, avails[j], color=colors[j], lw=1.9, label=labels[j])
    for bc, lbl in [(1.0 / 3.0, r"$B_2=\frac{1}{3}$"), (1.5, r"$B_3=\frac{3}{2}$"), (6.0, r"$B_4=6$")]:
        ax1.axvline(bc, color="#555555", lw=0.9, ls=":")
    ax1.text(0.42, 0.88, r"$B_2$", fontsize=8.0, color="#444444")
    ax1.text(1.62, 0.88, r"$B_3$", fontsize=8.0, color="#444444")
    ax1.text(6.15, 0.88, r"$B_4=6$ ($k=4$ enters)", fontsize=8.0, color="#b03a2e")
    ax1.set_xlim(0, 14.0)
    ax1.set_ylim(-0.03, 0.98)
    ax1.set_xlabel(r"Net active maintenance budget $B_{\mathrm{net}}$")
    ax1.set_ylabel(r"Optimal availability $a_k^\star(B_{\mathrm{net}})$")
    ax1.set_title(r"(a) Exact KKT Water-Filling & Sharp Cutoffs")
    ax1.legend(loc="lower right", frameon=False, fontsize=7.6)
    ax1.grid(True, alpha=0.25, ls=":")

    # Panel B: Theorem 6.1 Competitor-Drop Discriminator (Feature 1 solo vs with high-efficiency competitor)
    B_disc = np.linspace(0.0, 6.0, 300)
    # Solo feature 1: w1=4, c1=1, g1=1 -> a1_solo(B) = B / (B + 1)
    a1_solo = B_disc / (B_disc + 1.0)
    # With competitor 0 (w0=16, c0=1, g0=1, rho0=16 > rho1=4):
    # Feature 1 enters at B_crit = c0*g0*(sqrt(16/4) - 1) = 1.0!
    a1_comp = np.where(
        B_disc <= 1.0,
        0.0,
        1.0 - (6.0 / (B_disc + 2.0)) * 0.5,
    )
    ax2.plot(B_disc, a1_solo, color="#1b4f72", lw=2.0, label=r"Solo target ($w_1=4,\gamma_1=1$) / Passive SNR")
    ax2.plot(B_disc, a1_comp, color="#b03a2e", lw=2.0, ls="--", label=r"With competitor ($w_0=16,\gamma_0=1$)")
    ax2.fill_between(B_disc, a1_comp, a1_solo, color="#b03a2e", alpha=0.11, label="Shared-budget availability drop")
    ax2.scatter([2.0, 2.0], [2.0 / 3.0, 0.25], color=["#1b4f72", "#b03a2e"], zorder=5, s=36)
    ax2.annotate(r"At $B=2$: $\frac{2}{3} \to \frac{1}{4}$", xy=(2.0, 0.25), xytext=(2.55, 0.14),
                 arrowprops=dict(arrowstyle="->", color="#b03a2e", lw=0.9), fontsize=8.4, color="#b03a2e")
    ax2.axvline(1.0, color="#b03a2e", lw=0.9, ls=":")
    ax2.text(0.12, 0.08, r"Complete drop" + "\n" + r"($a_1^\star = 0$)", fontsize=7.8, color="#b03a2e")
    ax2.set_xlim(0, 6.0)
    ax2.set_ylim(-0.03, 0.92)
    ax2.set_xlabel(r"Shared net budget $B_{\mathrm{net}}$ (fixed local noise $\gamma_1=1$)")
    ax2.set_ylabel(r"Target feature availability $a_1^\star$")
    ax2.set_title(r"(b) Active Saturation vs. Passive SNR (Thm. 6.1)")
    ax2.legend(loc="upper left", frameon=False, fontsize=7.6)
    ax2.grid(True, alpha=0.25, ls=":")

    fig.tight_layout(w_pad=2.0)
    fig.savefig(OUT_DIR / "fig3_kkt_waterfilling.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig4_encoding_duality_regimes() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.6))

    # Panel A: Discrete 3-encoding Pareto non-convex duality gap witness
    P_pts = np.array([10.0, 6.0, 2.0])
    F_pts = np.array([1.0, 4.0, 5.0])
    ax1.plot([2.0, 10.0], [5.0, 1.0], color="#1e8449", lw=1.8, ls="--", label=r"Convex hull chord ($\lambda_{\mathrm{sw}} = 1/2$)")
    ax1.plot(P_pts, F_pts, color="#7f8c8d", lw=1.2, ls=":", label="Discrete Pareto front")
    ax1.scatter([10.0, 2.0], [1.0, 5.0], color="#1b4f72", s=58, zorder=6)
    ax1.scatter([6.0], [4.0], color="#b03a2e", s=70, marker="D", zorder=7, label=r"Unreachable $e_m=(6,4)$ (optimal at $B=7$)")
    ax1.axvline(7.0, color="#b03a2e", lw=1.3, ls="-.", label=r"Hard budget cap $B = 7$")
    ax1.plot([7.0, 7.0], [2.5, 4.0], color="#b03a2e", lw=2.4)
    ax1.annotate(r"Duality gap $\Delta = \frac{3}{2}$", xy=(7.0, 3.25), xytext=(7.45, 3.65),
                 arrowprops=dict(arrowstyle="->", color="#b03a2e", lw=0.9), fontsize=8.5, color="#b03a2e")
    ax1.text(9.35, 1.25, r"$e_1(10,1)$", fontsize=8.4, color="#1b4f72")
    ax1.text(2.25, 5.15, r"$e_2(2,5)$", fontsize=8.4, color="#1b4f72")
    ax1.text(4.65, 4.25, r"$e_m(6,4)$", fontsize=8.4, color="#b03a2e")
    ax1.set_xlim(1.0, 11.3)
    ax1.set_ylim(0.5, 5.8)
    ax1.set_xlabel(r"Physical maintenance power $P_{\mathrm{maint}}(\Phi(q,\pi))$")
    ax1.set_ylabel(r"Variational free energy $F_{\mathrm{var}}(q,\pi)$ [nats]")
    ax1.set_title(r"(a) Discrete Non-Convex Pareto Duality Gap (Thm. 4.2)")
    ax1.legend(loc="lower left", frameon=False, fontsize=7.5)
    ax1.grid(True, alpha=0.25, ls=":")

    # Panel B: 2x2 Four-Regime Separation Diagram (Retracting v1 Sec. 4.5)
    ax2.set_xlim(0, 2)
    ax2.set_ylim(0, 2)
    ax2.set_xticks([0.5, 1.5])
    ax2.set_xticklabels(["Passively Stable\n(PS = T: loss = 0)", "Actively Maintained\n(PS = F: loss > 0)"], fontsize=8.5)
    ax2.set_yticks([0.5, 1.5])
    ax2.set_yticklabels(["Non-Free Baseline\n(FB = F: pop drift $\\neq 0$)", "Free Baseline\n(FB = T: pop drift = 0)"], fontsize=8.5)
    ax2.tick_params(length=0)

    cells = [
        (0, 1, "#eafaf1", "#1e8449", "Regime (T, T)\nTrue Passive Stability",
         r"$\mu = (\frac{1}{4},\frac{1}{4},\frac{1}{4},\frac{1}{4})$" + "\n" + r"$\dot p=0,\ \dot h=0,\ \sigma=0$"),
        (1, 1, "#fdedec", "#b03a2e", "Regime (T, F) — REFUTES v1 §4.5",
         r"$\mu=(\frac{2}{5},\frac{1}{10},\frac{1}{4},\frac{1}{4})$: $\dot p=0$" + "\n" + r"$\dot h=\frac{3}{5}>0,\ \sigma\geq\frac{2}{5}>0$" + "\n+ Qubit pure dephasing"),
        (0, 0, "#ebf5fb", "#1b4f72", "Regime (F, T)\nDecoupled Protected",
         r"$\mu=(\frac{3}{8},\frac{3}{8},\frac{1}{8},\frac{1}{8}),\ \gamma_{\mathrm{in}}=0$" + "\n" + r"$\dot p=-\frac{1}{2}\neq 0,\ \dot h=0$"),
        (1, 0, "#fef9e7", "#b7950b", "Regime (F, F)\nGeneric Active",
         r"$\mu=(\frac{1}{2},\frac{1}{4},\frac{1}{8},\frac{1}{8})$" + "\n" + r"$\dot p=-\frac{1}{2},\ \dot h=\frac{1}{2}>0$"),
    ]
    for x0, y0, bg, fg, head, body in cells:
        rect = plt.Rectangle((x0 + 0.04, y0 + 0.04), 0.92, 0.92, facecolor=bg, edgecolor=fg, lw=1.5)
        ax2.add_patch(rect)
        ax2.text(x0 + 0.5, y0 + 0.77, head, ha="center", va="center", fontsize=8.0, fontweight="bold", color=fg)
        ax2.text(x0 + 0.5, y0 + 0.38, body, ha="center", va="center", fontsize=7.5, color="#222222")
    for sp_name in ["top", "right", "left", "bottom"]:
        ax2.spines[sp_name].set_visible(False)
    ax2.set_title(r"(b) Four-Regime Separation Theorem (Thm. 5.1)")

    fig.tight_layout(w_pad=1.8)
    fig.savefig(OUT_DIR / "fig4_encoding_duality_regimes.pdf", bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    make_fig1_classical_floors()
    make_fig2_capacity_collapse()
    make_fig3_kkt_waterfilling()
    make_fig4_encoding_duality_regimes()
    print(f"Generated 4 vector PDF figures in {OUT_DIR}")


if __name__ == "__main__":
    main()
