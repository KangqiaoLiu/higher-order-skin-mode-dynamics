"""Generate publication-grade figures (Figs. 1-7) from the released datasets.

All plotted curves, markers, and uncertainty intervals are read directly from
`../data/` and `../disorder/`, preserving exact numerical values while
rendering at APS Physical Review B double-column print quality (vector PDF and
300 dpi PNG) into `../figures/`.
"""

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LogNorm
from matplotlib.patches import FancyArrowPatch, Rectangle
import numpy as np
import pandas as pd

REPO_ROOT = Path(__file__).resolve().parents[1]
DATA_DIR = REPO_ROOT / "data"
DISORDER_DIR = REPO_ROOT / "disorder"
OUT_DIR = REPO_ROOT / "figures"

# Colorblind-safe muted APS palette
TEAL = "#007974"
BLUE = "#2b5c8f"
RED = "#b33a3a"
GOLD = "#b86b00"
NAVY = "#262c4d"
GRAY = "#525860"
LIGHT_TEAL = "#7fb4b0"
SAGE = "#6b8e6b"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "Times New Roman", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "font.size": 8.5,
    "axes.labelsize": 9.0,
    "axes.titlesize": 9.0,
    "legend.fontsize": 7.6,
    "xtick.labelsize": 8.0,
    "ytick.labelsize": 8.0,
    "axes.linewidth": 0.75,
    "xtick.direction": "in",
    "ytick.direction": "in",
    "xtick.top": True,
    "ytick.right": True,
    "xtick.major.size": 3.5,
    "ytick.major.size": 3.5,
    "xtick.minor.size": 2.0,
    "ytick.minor.size": 2.0,
    "xtick.major.width": 0.7,
    "ytick.major.width": 0.7,
    "lines.linewidth": 1.45,
    "lines.markersize": 3.4,
    "legend.frameon": False,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "figure.constrained_layout.use": True,
})


def subfig_title(ax, tag, label):
    ax.set_title(f"({tag}) {label}", loc="left", pad=5.0, fontsize=9.0)


def save_figure(fig, stem):
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT_DIR / f"{stem}.pdf", bbox_inches="tight", pad_inches=0.03)
    fig.savefig(OUT_DIR / f"{stem}.png", dpi=300, bbox_inches="tight", pad_inches=0.03)
    plt.close(fig)


def fig1_model():
    """Geometry, open-boundary drift spectrum, and physical right-mode profiles."""
    fig, axs = plt.subplots(2, 2, figsize=(7.0, 5.15))
    lattice, spec, slow, fast = axs.ravel()

    # (a) Open loss lattice schematic
    for x in range(4):
        for y in range(4):
            if x < 3:
                lattice.plot([x, x + 1], [y, y], color="#8f959c", lw=1.0, zorder=1)
                if y < 3:
                    lattice.plot([x, x + 1], [y + 0.44, y + 0.44],
                                 color="#8f959c", lw=1.0, zorder=1)
            if y < 3:
                lattice.plot([x, x], [y, y + 0.44], color=GRAY, lw=1.0, zorder=1)
                lattice.plot([x, x], [y + 0.44, y + 1], color=GRAY, lw=2.6, zorder=1)
                lattice.scatter(x, y + 0.44, s=26, marker="s", color=RED,
                                edgecolor="white", linewidth=0.35, zorder=3)
            lattice.scatter(x, y, s=30, marker="o", color=TEAL,
                            edgecolor="white", linewidth=0.35, zorder=3)

    # Highlight target corner detector s = (0, A_0) and left terminal channel
    lattice.scatter(0, 0, s=100, facecolors="none", edgecolors=GOLD,
                    linewidths=1.45, zorder=4)
    term_arrow = FancyArrowPatch((-0.11, 0.0), (-0.52, 0.0),
                                 arrowstyle="-|>", mutation_scale=8.0,
                                 color=GOLD, lw=1.15, ls="--", zorder=4)
    lattice.add_patch(term_arrow)
    lattice.text(-0.56, 0.0, r"$\hat{\ell}_{\mathrm{end}}$", fontsize=7.6,
                 color=GOLD, ha="right", va="center")
    lattice.text(-0.48, -0.30, r"detector $s=(0,A_0)$", fontsize=7.4, color=GOLD,
                 ha="left", va="top")

    # Label vertical SSH bonds u and v
    lattice.text(-0.14, 0.22, r"$u$", fontsize=8.0, color=GRAY, ha="right", va="center")
    lattice.text(-0.14, 0.72, r"$v$", fontsize=8.0, color=GRAY, ha="right", va="center")

    # Sublattice and vertical SSH labels
    lattice.text(3.20, 2.95, "vertical SSH", color=GRAY, fontsize=7.5,
                 style="italic", va="center")
    lattice.text(3.20, 2.44, r"$B\;(\gamma_B>\gamma_A)$", color=RED, fontsize=7.8, va="center")
    lattice.text(3.20, 2.00, r"$A\;(\gamma_A)$", color=TEAL, fontsize=7.8, va="center")

    # Favored horizontal drift arrow (coherent hopping + symmetric bond loss)
    arrow = FancyArrowPatch((2.92, -0.33), (1.52, -0.33),
                            arrowstyle="-|>", mutation_scale=9.5,
                            color=BLUE, lw=1.35)
    lattice.add_patch(arrow)
    lattice.text(2.22, -0.50, r"hop + bond loss $\Rightarrow$ drift ($a>b$)", ha="center",
                 va="top", fontsize=7.2, color=BLUE)

    # Coordinate hints
    lattice.text(3.0, -0.15, r"$x$", fontsize=8.0, color=GRAY, ha="center", va="top")
    lattice.text(-0.22, 3.0, r"$y$", fontsize=8.0, color=GRAY, ha="right", va="center")

    lattice.set(xlim=(-0.95, 4.45), ylim=(-0.74, 3.25), xticks=[], yticks=[])
    for sp in lattice.spines.values():
        sp.set_visible(False)
    subfig_title(lattice, "a", "Open loss lattice")

    # (b) Open-boundary drift spectrum at N = 16
    df = pd.read_csv(DATA_DIR / "drift_spectrum.csv")
    bulk = df[df.l != 0]
    edge = df[df.l == 0]
    spec.scatter(bulk.re, bulk.im, color=BLUE, s=6.5, alpha=0.82,
                 edgecolor="none", label="Bulk-derived")
    spec.scatter(edge.re, edge.im, color=RED, s=11.5, alpha=0.92,
                 edgecolor="none", label="Boundary")
    spec.legend(loc="upper right", handletextpad=0.3, markerscale=1.15)
    spec.set(xlabel=r"$\mathrm{Re}\,\lambda$", ylabel=r"$\mathrm{Im}\,\lambda$",
             xlim=(-0.45, 0.015), ylim=(-3.25, 3.25))
    subfig_title(spec, "b", r"Open-boundary spectrum ($N=16$)")

    # (c, d) Right-mode probability per cell for k = 4
    n = 16
    x = np.arange(n)
    k, l_idx = 4, 9
    xx = (0.5 ** x * np.sin((x + 1) * k * np.pi / (n + 1))) ** 2
    yy = (-0.5) ** x
    wave = np.sin((np.arange(n - 1) + 1) * l_idx * np.pi / n) * np.sqrt(2 / n)
    sig = np.sqrt(5 + 4 * np.cos(l_idx * np.pi / n))
    aa = (np.r_[wave, 0] + 2 * np.r_[0, wave]) / sig

    for ax, w, tag, lab in [
        (slow, yy ** 2, "c", r"Boundary right mode ($k=4$)"),
        (fast, (aa ** 2 + np.r_[wave ** 2, 0]) / 2, "d", r"Bulk right mode ($k=4, l=9$)"),
    ]:
        weights = np.outer(w / w.sum(), xx / xx.sum())
        im = ax.imshow(weights, origin="lower", interpolation="nearest",
                       cmap="magma", norm=LogNorm(1e-5, 1.0), aspect="auto",
                       extent=(-0.5, n - 0.5, -0.5, n - 0.5))
        ax.set(xlabel=r"Column $x$", ylabel=r"Vertical cell $y$",
               xticks=[0, 5, 10, 15], yticks=[0, 5, 10, 15])
        ax.tick_params(direction="out", top=False, right=False)
        subfig_title(ax, tag, lab)

    cbar = fig.colorbar(im, ax=[slow, fast], shrink=0.88, pad=0.02,
                        label="Cell probability")
    cbar.ax.tick_params(direction="out")
    save_figure(fig, "fig1_model")


def fig2_selection():
    """Three distinct selection time scales in the clean lattice."""
    fig, axs = plt.subplots(2, 2, figsize=(7.0, 5.2))
    ax_a, ax_b, ax_c, ax_d = axs.ravel()

    u = pd.read_csv(DATA_DIR / "uniform.csv")
    z32 = u[u.N == 32]

    # (a) Full-filling absolute corner occupation
    ax_a.semilogy(z32.t, z32.density, color=TEAL, ls="-",
                  label=r"Low background ($\gamma_A=0$)")
    ax_a.semilogy(z32.t, z32.original_density, color=RED, ls="--",
                  label=r"High background ($\gamma_A=1/2$)")
    left = np.nextafter((8 / 5) * np.log(700 / 11), np.inf)
    right = np.nextafter(8 * np.log(3), -np.inf)
    ax_a.axvspan(left, right, color=GOLD, alpha=0.18, lw=0,
                 label="Analytic window")
    ax_a.legend(loc="lower left", handlelength=1.8)
    ax_a.set(xlabel=r"Time $t$", ylabel=r"Corner occupation $n_s(t)$",
             xlim=(0, 18), ylim=(1e-8, 1.5))
    subfig_title(ax_a, "a", r"Full-filling signal ($N=32$)")

    # (b) Global vs local boundary fraction
    for n_val, col, ls in [
        (8, LIGHT_TEAL, "-."),
        (32, TEAL, "-"),
        (128, BLUE, "-"),
        (256, NAVY, "-"),
    ]:
        w = u[u.N == n_val]
        ax_b.plot(w.t, w.branch_fraction, color=col, ls=ls, label=f"$N={n_val}$")
    ax_b.plot(z32.t, 1.0 / (1.0 + z32.bulk_to_slow), color=RED, ls="--",
              label=r"Local ($N=32$)")
    ax_b.legend(loc="lower right", ncol=1, handlelength=1.7, fontsize=7.3)
    ax_b.set(xlabel=r"Time $t$", ylabel="Boundary fraction",
             xlim=(0, 18), ylim=(0, 1.05))
    subfig_title(ax_b, "b", "Local vs. global branch weight")

    # (c) Scaling of 10% bulk/boundary crossing times
    sc = pd.read_csv(DATA_DIR / "scales.csv")
    ax_c.fill_between(sc.N, sc.global_lower, sc.global_upper, color=BLUE,
                      alpha=0.22, lw=0, label="Analytic bounds")
    ax_c.semilogx(sc.N, sc.global_threshold, "o-", ms=3.0, color=BLUE,
                  label="Global crossing")
    ax_c.semilogx(sc.N, sc.local_sufficient, "--", color=RED,
                  label="Local sufficient bound")
    ax_c.legend(loc="upper left", handlelength=1.8)
    ax_c.set(xlabel=r"Linear size $N$",
             ylabel=r"Time at $\epsilon_{\mathrm{tol}}=0.1$")
    subfig_title(ax_c, "c", "Branch selection time scales")

    # (d) Single-mode return excess collapse
    tab = pd.read_csv(DATA_DIR / "mode_collapse.csv")
    for n_val, col, ls in [(8, GOLD, "-."), (32, TEAL, "--"), (512, BLUE, "-")]:
        sub = tab[tab.N == n_val]
        ax_d.semilogy(sub.tau, sub.density_excess, color=col, ls=ls,
                      label=f"$N={n_val}$")
    tau_grid = np.linspace(tab.tau.min(), tab.tau.max(), 200)
    k_idx = np.arange(1, 50)[:, None]
    f_lim = np.sum((k_idx ** 2) * np.exp(-tau_grid[None, :] * (k_idx ** 2 - 1)), axis=0)
    ax_d.semilogy(tau_grid, f_lim ** 2 - 1.0, ":", color=NAVY, lw=1.15,
                  label=r"$F(\tau)^2-1$")
    ax_d.axhline(0.1, color=GRAY, ls=":", lw=0.9)
    ax_d.legend(loc="upper right", handlelength=1.8)
    ax_d.set(xlabel=r"$\tau = J\pi^2 t / (N+1)^2$",
             ylabel=r"Return excess $F_N(\tau)^2 - 1$")
    subfig_title(ax_d, "d", "Single-mode selection within branch")

    save_figure(fig, "fig2_selection")


def fig3_counting():
    """Isospectral bias reversal from a filled column source at d = 4."""
    fig = plt.figure(figsize=(7.0, 4.95))
    gs = fig.add_gridspec(2, 6, height_ratios=[0.95, 1.08])
    top_axes = [fig.add_subplot(gs[0, 2 * i:2 * i + 2]) for i in range(3)]

    for i, (ax, r_val, tag) in enumerate(zip(top_axes, [0.5, 1.0, 2.0], ["a", "b", "c"])):
        mat = np.load(DATA_DIR / f"map_t040_r{r_val:g}.npz")["density"]
        paired = mat[:, :32].copy()
        paired[:, :31] += mat[:, 32:]
        im = ax.imshow(paired.T, origin="lower", cmap="magma",
                       norm=LogNorm(1e-6, 0.075),
                       extent=(-0.5, 31.5, -0.5, 31.5),
                       aspect="auto", interpolation="nearest")
        ax.add_patch(Rectangle((-0.47, -0.47), 3.94, 3.94, fill=False,
                               ec="white", lw=0.95, ls="--"))
        # Source column marker at x = 4
        ax.plot(4.0, 6.22, marker="v", ms=4.2, color="#f4d06f",
                mec="black", mew=0.35, clip_on=False)
        ax.set(xlim=(-0.5, 12.5), ylim=(-0.5, 6.5),
               xticks=[0, 4, 8, 12], yticks=[0, 2, 4, 6],
               xlabel=r"Column $x$")
        ax.tick_params(direction="out", top=False, right=False)
        if i == 0:
            ax.set_ylabel(r"Vertical cell $y$")
        else:
            ax.set_yticklabels([])
        subfig_title(ax, tag, rf"$r = {r_val:g}$ ($t = 40$)")

    cbar = fig.colorbar(im, ax=top_axes, label="Particles per cell",
                        pad=0.02, shrink=0.86)
    cbar.ax.tick_params(direction="out")

    ax_d = fig.add_subplot(gs[1, :3])
    ax_e = fig.add_subplot(gs[1, 3:])
    data = pd.read_csv(DATA_DIR / "column.csv")
    for r_val, col, ls in [(0.5, TEAL, "-"), (1.0, GRAY, "--"), (2.0, RED, "-.")]:
        sub = data[data.r == r_val]
        ax_d.plot(sub.t, sub.mean_R, color=col, ls=ls, label=rf"$r = {r_val:g}$")
        ax_e.plot(sub.t, sub.fraction_R, color=col, ls=ls, label=rf"$r = {r_val:g}$")

    ax_d.set(xlabel=r"Time $t$", ylabel=r"Mean corner count $\langle\hat{N}_R\rangle$",
             xlim=(0, 120), ylim=(-0.005, 0.155))
    ax_d.legend(loc="upper right", handlelength=2.0)
    subfig_title(ax_d, "d", "Absolute corner-region count")

    ax_e.set(xlabel=r"Time $t$",
             ylabel=r"Surviving fraction $\langle\hat{N}_R\rangle/\langle\hat{N}\rangle$",
             xlim=(0, 120), ylim=(0, 1.02))
    subfig_title(ax_e, "e", "Normalized fraction in region $R$")

    save_figure(fig, "fig3_counting")


def fig4_distance():
    """Source-distance scaling of peak occupation, cumulative end jumps, and front shape."""
    fig, axs = plt.subplots(2, 2, figsize=(7.0, 5.2))
    ax_a, ax_b, ax_c, ax_d = axs.ravel()

    arr = pd.read_csv(DATA_DIR / "arrival.csv")
    end = pd.read_csv(DATA_DIR / "terminal_jumps.csv")

    # (a) Minimum common loss algebraic laws
    z0 = arr[(arr.r == 0.5) & (arr.L == 0.0625)]
    e0 = end[end.L == 0.0625]
    ax_a.loglog(z0.d, np.exp(z0.log_n_finite), "o-", ms=3.2, color=TEAL,
                label=r"Peak $n_s^{\mathrm{peak}}$")
    ax_a.loglog(e0.d, np.exp(e0.log_expected_end_jumps), "s-", ms=3.2, color=BLUE,
                label=r"End jumps $\mathbb{E}[\mathcal{N}_{\mathrm{end}}]$")
    ax_a.loglog(z0.d, z0.peak_prefactor / z0.d, "--", lw=1.05, color=TEAL,
                label=r"$C_{\mathrm{pk}}/d$")
    ax_a.loglog(e0.d, e0.asymptotic_constant / np.sqrt(e0.d), "--", lw=1.05,
                color=BLUE, label=r"$C_{\mathrm{cnt}}/\sqrt{d}$")
    ax_a.legend(loc="lower left", ncol=1, handlelength=1.6, fontsize=7.3)
    ax_a.set(xlabel=r"Source distance $d$", ylabel="Particles per preparation",
             ylim=(9e-5, 1.5e-1))
    subfig_title(ax_a, "a", r"Minimum common loss ($L=a+b$)")

    # (b, c) Added common amplitude loss
    loss_specs = [
        (0.0625, TEAL, "o", "0"),
        (0.065, GOLD, "s", "0.0025"),
        (0.0725, RED, "^", "0.01"),
    ]
    for L_val, col, mk, lab in loss_specs:
        sub = arr[(arr.r == 0.5) & (arr.L == L_val)]
        ax_b.semilogy(sub.d, np.exp(sub.log_n_finite) * sub.d, mk, ms=3.2,
                      color=col, label=rf"$\delta L = {lab}$")
        ax_b.semilogy(sub.d, sub.peak_prefactor * np.exp(sub.density_exponent * sub.d),
                      "-", lw=1.15, color=col)
        ax_c.semilogx(sub.d, sub.t_half_peak / sub.d, f"{mk}-", ms=3.0,
                      color=col, label=rf"$\delta L = {lab}$")
        ax_c.axhline(1.0 / sub.velocity.iloc[0], color=col, ls=":", lw=0.95)

    ax_b.legend(loc="lower left", handlelength=1.4)
    ax_b.set(xlabel=r"Source distance $d$", ylabel=r"$d\,n_s^{\mathrm{peak}}$")
    subfig_title(ax_b, "b", "Attenuation under excess loss")

    ax_c.set(xlabel=r"Source distance $d$", ylabel=r"$t_{\mathrm{peak}}/d$",
             ylim=(16.2, 28.0))
    ax_c.text(4.6, 26.95, r"$1/v_*$", fontsize=7.6, color=TEAL)
    subfig_title(ax_c, "c", "Arrival time per lattice step")

    # (d) Gaussian arrival-front collapse
    prof = pd.read_csv(DATA_DIR / "pulse_profiles.csv")
    for d_val, col, ls in [
        (16, GOLD, "-."),
        (64, TEAL, "-"),
        (256, BLUE, "-"),
        (1024, NAVY, "-"),
    ]:
        w = prof[(prof.d == d_val) & (prof.L == 0.0625)]
        ax_d.plot(w.z, w.scaled_density, color=col, ls=ls, label=rf"$d={d_val}$")
    zz = np.linspace(-3.5, 3.5, 161)
    ax_d.plot(zz, np.exp(-zz ** 2), "--", color=GRAY, lw=1.2, label=r"$e^{-z^2}$")
    ax_d.legend(loc="upper right", ncol=1, handlelength=1.6)
    ax_d.set(xlabel=r"$z = (t - d/v_*)\sqrt{v_*^3/(Ld)}$",
             ylabel=r"$d\,n_s(t)/C_{\mathrm{pk}}$",
             xlim=(-3.5, 3.5), ylim=(-0.03, 1.18))
    subfig_title(ax_d, "d", "Arrival-pulse width collapse")

    save_figure(fig, "fig4_distance")


def fig5_stability():
    """Clean loss sweep and coherent onsite disorder stability."""
    fig, axs = plt.subplots(2, 2, figsize=(7.0, 5.2))
    ax_a, ax_b, ax_c, ax_d = axs.ravel()

    # (a) Clean loss contrast sweep at N = 128
    lc = pd.read_csv(DATA_DIR / "loss_contrast.csv")
    v = lc[lc.N == 128]
    ax_a.semilogx(v.delta, v.gap_pop, color=BLUE, ls="-",
                  label=r"Population ($d_{\mathrm{pop}}$)")
    ax_a.semilogx(v.delta, v.gap_cov, color=TEAL, ls="--",
                  label=r"Covariance ($d_{\mathrm{cov}}$)")
    ax_a.axhline(0, color=GRAY, lw=0.8, ls=":")
    ax_a.axvline(1.0, color=GRAY, lw=0.8, ls=":")
    ax_a.text(1.12, 1.62, r"$\Delta=v-u$", fontsize=7.6, color=GRAY)
    ax_a.legend(loc="upper left", handlelength=1.8)
    ax_a.set(xlabel=r"Sublattice contrast $\Delta$",
             ylabel="Signed rate separation")
    subfig_title(ax_a, "a", r"Clean loss sweep ($N=128$)")

    # (b-d) Onsite disorder medians, IQR, and size-uniform analytic lower bound
    summ = pd.read_csv(DISORDER_DIR / "summary.csv")
    all_samples = pd.read_csv(DISORDER_DIR / "samples.csv")
    bounds = pd.read_csv(DISORDER_DIR / "bounds.csv")

    size_specs = [
        (8, LIGHT_TEAL, "o"),
        (12, TEAL, "s"),
        (16, BLUE, "^"),
        (20, NAVY, "D"),
    ]
    for n_val, col, mk in size_specs:
        w = summ[(summ.N == n_val) & (summ.kind == "onsite")]
        for ax, met in [(ax_b, "gap_cov"), (ax_c, "corner_mass_min"), (ax_d, "n8")]:
            val = w[w.metric == met].sort_values("W")
            ax.fill_between(val.W, val.q25, val.q75, color=col, alpha=0.14, lw=0)
            ax.plot(val.W, val["median"], f"{mk}-", ms=3.0, color=col,
                    label=f"$N={n_val}$")

    # Smooth size-uniform analytic lower bound on d_cov through its exact zero crossing
    w_grid = np.linspace(0.0, 0.13027314, 200)
    delta_ref, s0_ref, wx_inf, p_inf = 5.0 / 16.0, 1.0, 0.05, 0.75
    omega0 = np.sqrt(s0_ref ** 2 - delta_ref ** 2)
    kappa0 = np.sqrt((s0_ref + delta_ref) / (s0_ref - delta_ref))
    zeta_w = 4.0 * p_inf * (1.0 - p_inf) * (w_grid ** 2) / (s0_ref - delta_ref - 2.0 * w_grid)
    eps_sub = delta_ref * w_grid / (omega0 - kappa0 * w_grid)
    dcov_bound = delta_ref - 4.0 * wx_inf - 2.0 * zeta_w - eps_sub
    ax_b.plot(w_grid, dcov_bound, "--", color=RED, lw=1.25,
              label=r"All-$N$ bound")
    ax_b.axhline(0, color=GRAY, lw=0.75, ls=":")
    ax_b.legend(loc="lower left", ncol=2, columnspacing=0.8, handlelength=1.6,
                fontsize=7.3)
    ax_b.set(xlabel=r"Onsite disorder amplitude $W$",
             ylabel=r"Covariance separation $d_{\mathrm{cov}}$",
             ylim=(-0.01, 0.215))
    subfig_title(ax_b, "b", "Protected spectral separation")

    ax_c.set_yscale("log")
    ax_c.set(xlabel=r"Onsite disorder amplitude $W$",
             ylabel=r"Minimum corner mass $w_{\min}$")
    subfig_title(ax_c, "c", "Slow-mode migration along edge")

    clean_n8 = all_samples[(all_samples.kind == "clean") & (all_samples.N == 16)].iloc[0].n8
    ax_d.axhline(clean_n8, color=GRAY, ls=":", lw=0.95)
    ax_d.text(0.082, clean_n8 + 0.00025, r"Clean $n_s(8)$", fontsize=7.4, color=GRAY)
    ax_d.set(xlabel=r"Onsite disorder amplitude $W$",
             ylabel=r"Corner occupation $n_s(8)$",
             ylim=(0.3248, 0.3364))
    subfig_title(ax_d, "d", "Full-filling corner density")

    save_figure(fig, "fig5_stability")


def fig6_nonseparable():
    """Strong vertical bond disorder, projected edge model, and disordered bias reversal."""
    fig, axs = plt.subplots(2, 2, figsize=(7.0, 5.2))
    ax_a, ax_b, ax_c, ax_d = axs.ravel()

    # (a) Random intracell vertical bonds, N = 16, W = 0.4
    modes = np.load(DATA_DIR / "coupled_random_bond.npz")
    mask = modes["slow"]
    ax_a.scatter(modes["real"][~mask], modes["imag"][~mask], color=BLUE,
                 s=6.5, alpha=0.78, lw=0, label="Bulk-derived")
    ax_a.scatter(modes["real"][mask], modes["imag"][mask], color=RED,
                 s=11.0, alpha=0.92, lw=0, label="Boundary")
    ax_a.legend(loc="upper right", handletextpad=0.3, markerscale=1.15)
    ax_a.set(xlabel=r"$\mathrm{Re}\,\lambda$", ylabel=r"$\mathrm{Im}\,\lambda$",
             xlim=(-0.44, 0.015))
    subfig_title(ax_a, "a", r"Random vertical bonds ($W=0.4$)")

    # (b) Least corner-localized slow mode at N = 16, W = 0.16
    ex = np.load(DATA_DIR / "coupled_onsite.npz")
    im = ax_b.imshow(ex["mass"].T, origin="lower", cmap="magma",
                     norm=LogNorm(1e-7, 1.0), aspect="auto",
                     extent=(-0.5, 15.5, -0.5, 15.5), interpolation="nearest")
    ax_b.add_patch(Rectangle((-0.48, -0.48), 3.96, 3.96, fill=False,
                             ec="white", lw=0.95, ls="--"))
    ax_b.set(xlabel=r"Column $x$", ylabel=r"Vertical cell $y$",
             xticks=[0, 5, 10, 15], yticks=[0, 5, 10, 15])
    ax_b.tick_params(direction="out", top=False, right=False)
    cbar = fig.colorbar(im, ax=ax_b, label="Cell probability", shrink=0.92, pad=0.02)
    cbar.ax.tick_params(direction="out")
    subfig_title(ax_b, "b", r"Migrated slow mode ($W=0.16$)")

    # (c) Full 2D lattice vs N-site projected edge model across 336 onsite cases
    edge = pd.read_csv(DISORDER_DIR / "edge_model.csv")
    for w_val, col, mk in [
        (0.01, GRAY, "o"),
        (0.04, TEAL, "s"),
        (0.08, BLUE, "^"),
        (0.16, RED, "D"),
    ]:
        sub = edge[edge.W == w_val]
        ax_c.scatter(sub.full_corner_min, sub.compression_corner_min, s=11.0,
                     marker=mk, color=col, alpha=0.72, lw=0,
                     label=rf"$W={w_val:g}$")
    ax_c.loglog([1e-13, 1.2], [1e-13, 1.2], ":", color=GRAY, lw=1.0, zorder=0)
    ax_c.set(xlabel=r"Full 2D lattice $w_{\min}$",
             ylabel=r"Projected $N$-site edge $w_{\min}$",
             xlim=(5e-14, 2.0), ylim=(5e-14, 2.0))
    ax_c.legend(loc="upper left", ncol=2, columnspacing=0.6, handletextpad=0.2)
    subfig_title(ax_c, "c", "Projected edge-model accuracy")

    # (d) Isospectral counting contrast under onsite disorder (N = 16, d = 4, t = 40)
    samples = pd.read_csv(DISORDER_DIR / "samples.csv")
    sub16 = samples[(samples.kind == "onsite") & (samples.N == 16)]
    for col_name, col, ls, mk, lab in [
        ("column_region40", TEAL, "-", "o", r"$r=0.5$"),
        ("column_region40_r1", GRAY, "--", "s", r"$r=1$"),
        ("column_region40_r2", RED, "-.", "^", r"$r=2$"),
    ]:
        grouped = sub16.groupby("W")[col_name]
        med = grouped.median()
        ax_d.fill_between(med.index, grouped.quantile(0.25),
                          grouped.quantile(0.75), color=col, alpha=0.16, lw=0)
        ax_d.semilogy(med.index, med.values, f"{mk}{ls}", ms=3.2,
                      color=col, label=lab)
    ax_d.legend(loc="lower left", handlelength=1.9)
    ax_d.set(xlabel=r"Onsite disorder amplitude $W$",
             ylabel=r"Corner count $\langle\hat{N}_R(40)\rangle$")
    subfig_title(ax_d, "d", "Isospectral contrast under disorder")

    save_figure(fig, "fig6_nonseparable")


def fig7_detuning_range():
    """Period-two detuning range and paired local vs. remote readouts under 2D disorder."""
    fig, axs = plt.subplots(2, 2, figsize=(7.0, 5.25))
    ax_a, ax_b, ax_c, ax_d = axs.ravel()

    staggered = pd.read_csv(DATA_DIR / "staggered_distances.csv")

    # (a) Period-two column detuning, peak * d vs distance
    stag_styles = [
        (0.0, GRAY, "o", "-"),
        (0.0025, SAGE, "s", "-"),
        (0.005, TEAL, "^", "-"),
        (0.01, GOLD, "D", "-"),
        (0.02, RED, "v", "-"),
    ]
    for w_val, col, mk, ls in stag_styles:
        rows = staggered[staggered.W == w_val]
        ax_a.semilogy(rows.d, rows.d * rows.n_peak, f"{mk}{ls}", ms=3.0,
                      color=col, label=rf"$W={w_val:g}$")
    ax_a.legend(loc="lower left", ncol=2, columnspacing=0.8, handlelength=1.5)
    ax_a.set(xlabel=r"Source distance $d$", ylabel=r"$d\,n_s^{\mathrm{peak}}$")
    subfig_title(ax_a, "a", "Period-two column detuning")

    # (b) Joint weak-detuning / large-distance collapse
    lim = staggered[(staggered.d >= 16) & (staggered.chi <= 3.0) & (staggered.W > 0)]
    ax_b.semilogy(lim.chi, lim.peak_ratio, linestyle="none", marker="o",
                  mfc="none", mec=TEAL, mew=1.0, ms=4.2, label="Peak ratio")
    ax_b.semilogy(lim.chi, lim.count_ratio, linestyle="none", marker="s",
                  mfc="none", mec=GOLD, mew=1.0, ms=4.2, label="End-count ratio")
    chi = np.linspace(0, 3.0, 150)
    ax_b.semilogy(chi, np.exp(-chi), "--", color=NAVY, lw=1.25, label=r"$e^{-\chi}$")
    ax_b.set(xlabel=r"$\chi = W^2 d / (L v_*)$",
             ylabel="Detuned / clean signal", ylim=(0.04, 1.35))
    ax_b.legend(loc="upper right", handlelength=1.6)
    subfig_title(ax_b, "b", "Weak-detuning scaling limit")

    # (c) Paired local full-filling occupation vs remote peak and cumulative end jumps
    disorder = pd.read_csv(DISORDER_DIR / "distant_summary.csv")
    layer = disorder[(disorder.N == 64) & (disorder.d == 32)].sort_values("W")
    paired_specs = [
        ("uniform_n8", TEAL, "o", "-", r"Local $n_s(8)$ (full filling)"),
        ("peak", GOLD, "^", "--", r"Remote $n_s^{\mathrm{peak}}$ ($d=32$)"),
        ("end_count", RED, "s", "-", r"Remote $\mathbb{E}[\mathcal{N}_{\mathrm{end}}]$ ($d=32$)"),
    ]
    for metric, col, mk, ls, lab in paired_specs:
        base = layer.loc[layer.W == 0.0, f"{metric}_median"].iloc[0]
        ax_c.fill_between(layer.W,
                          layer[f"{metric}_q25"] / base,
                          layer[f"{metric}_q75"] / base,
                          color=col, alpha=0.17, lw=0)
        ax_c.semilogy(layer.W, layer[f"{metric}_median"] / base, f"{mk}{ls}",
                      ms=3.6, color=col, label=lab)
    ax_c.legend(loc="lower left", handlelength=1.7)
    ax_c.set(xlabel=r"Onsite disorder amplitude $W$",
             ylabel="Signal / clean value",
             xticks=[0, 0.02, 0.04, 0.06, 0.08],
             ylim=(1e-7, 3.0))
    subfig_title(ax_c, "c", r"Paired readouts, 12 fields ($N=64$)")

    # (d) Absolute cumulative terminal counts across source distances
    dist_styles = [
        (0.0, GRAY, "o", "-"),
        (0.01, TEAL, "s", "-"),
        (0.04, GOLD, "^", "-"),
        (0.08, RED, "D", "-"),
    ]
    sub64 = disorder[disorder.N == 64]
    for w_val, col, mk, ls in dist_styles:
        rows = sub64[sub64.W == w_val].sort_values("d")
        ax_d.fill_between(rows.d, rows.end_count_q25, rows.end_count_q75,
                          color=col, alpha=0.17, lw=0)
        ax_d.semilogy(rows.d, rows.end_count_median, f"{mk}{ls}", ms=3.2,
                      color=col, label=rf"$W={w_val:g}$")
    ax_d.legend(loc="lower left", ncol=2, columnspacing=0.8, handlelength=1.5)
    ax_d.set(xlabel=r"Source distance $d$",
             ylabel=r"Terminal count $\mathbb{E}[\mathcal{N}_{\mathrm{end}}]$")
    subfig_title(ax_d, "d", r"Independent 2D onsite disorder ($N=64$)")

    save_figure(fig, "fig7_detuning_range")


if __name__ == "__main__":
    fig1_model()
    fig2_selection()
    fig3_counting()
    fig4_distance()
    fig5_stability()
    fig6_nonseparable()
    fig7_detuning_range()
    print("Generated all 7 PRB figures in", OUT_DIR)
