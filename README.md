# Higher-Order Skin Mode Dynamics: Local Survival and Remote Particle Collection

Reproducible calculation code, numerical datasets, independent verification scripts, figure-generation code, and formal witness archive accompanying the manuscript:

> **Local survival and remote particle collection in an open quantum lattice with higher-order skin modes**  
> Kangqiao Liu

## Overview

Open two-dimensional non-Hermitian lattices can host an $O(N)$ branch of corner-localized right eigenvectors whose decay rates separate from the bulk spectrum. This repository provides all numerical and symbolic-verification code supporting our study of how such higher-order skin modes behave at an actual corner particle detector in a passive, trace-preserving fermionic Lindblad lattice built from $N$ vertically oriented Su-Schrieffer-Heeger (SSH) chains coupled horizontally by coherent hopping and symmetric bond loss.

Key quantitative findings reproduced by this codebase:

1. **Exact one-body closure in the full Fock space**: Verification of all $4096$ many-body Liouvillian eigenvalues ($N = 2, M = 6$), the recycling similarity identity $\mathcal{L}e^{-\mathcal{R}} = e^{-\mathcal{R}}\mathcal{L}_0$, the particle-number selection rule on all $924$ number-conserving normal-ordered monomials, covariance closure, and exact equal-time regional Bernoulli counting statistics.
2. **Local survival vs. global and single-mode selection timescales**: Separation of $O(1)$ local corner selection, $O(\ln N)$ global branch dominance, and $O(N^2)$ single-mode convergence, showing that under full lattice filling the two columns nearest the detector supply $99.45\%$ of the corner occupation at $t = 8$.
3. **Isospectral bias reversal and clean transport asymptotics**: Reversing the horizontal bias ($r = 1/2 \to 2$) at identical open-boundary eigenvalues and identical Lindblad jump operators suppresses corner occupation from column $d = 4$ by the exact factor $4^{2d} = 65{,}536$. At minimum common loss $L = a + b = 1/16$, remote peak occupation and expected cumulative terminal jump yield decay algebraically as $C_{\mathrm{pk}}/d$ and $C_{\mathrm{cnt}}/\sqrt{d}$ with Gaussian pulse broadening $\sigma_d = \sqrt{L d / v_*^3}$.
4. **Stability of spectral separation vs. fragility of remote collection under disorder**: Across $480$ finite-lattice realizations ($N \in \{8, 12, 16, 20\}$) and $75$ paired distant-disorder generators ($N \in \{40, 64, 80\}$, $450$ generator-distance pairs), real onsite disorder of amplitude $W = 0.08$ preserves a positive all-$N$ decay-rate margin and retains $98.59\%$ to $99.85\%$ of the clean full-filling corner occupation at $t = 8$ ($N = 64$, $12$ realizations), while suppressing the median expected cumulative terminal jump count from $d = 32$ by more than six orders of magnitude (median ratio $4.52 \times 10^{-7}$). An analytically solvable period-two column potential explains how along-edge coherent scattering cuts off remote collection with scaling parameter $\chi = W^2 d / (L v_*)$.

## Directory Structure

```text
.
├── README.md                       # This guide
├── requirements.txt                # Verified Python package versions
├── reproduce.py                    # End-to-end reproduction driver (--figures-only, --fast, --all)
├── perturbation_maps.py            # Generates representative disordered spectrum and mode maps (Fig. 6)
├── dynamics/
│   ├── clean.py                    # Clean 2D passive lattice operators, exact propagators, and asymptotics
│   ├── calculate.py                # Clean spectra, timescales, arrival laws, controls, and terminal jumps
│   └── staggered.py                # Period-two column-staggered detuning traces and crossover tables
├── disorder/
│   ├── README.md                   # Detailed schema and seed documentation for disorder calculations
│   ├── disorder.py                 # 480-realization disorder ensemble across N = 8, 12, 16, 20
│   ├── validation.py               # Physical Riesz projector (Schur, contour, eig) and signed-response checks
│   ├── mode_accuracy.py            # Sparse inverse iteration resolving small corner weights (~1e-13)
│   ├── edge_reduction.py           # N-site projected edge-operator comparison across all 336 onsite cases
│   ├── bounds.py                   # Analytical clean, onsite, and vertical-bond spectral/density bounds
│   ├── distant.py                  # Paired local/remote propagation across N = 40, 64, 80 (t_end = 3072)
│   └── *.csv                       # Saved disorder tables and ensemble summaries
├── data/                           # Saved clean, staggered, and snapshot datasets (CSV, NPZ, JSON)
├── verification/
│   ├── fock_verification.py        # Standalone N = 2, M = 6 (4096 x 4096) full Fock-space verification
│   ├── terminal.py                 # Finite-chain uniformization, Sylvester, and full 2D Lyapunov checks
│   ├── staggered_frequency.py      # Full-real-axis frequency-domain staggered crossover up to d = 2049
│   └── outputs/                    # Saved independent verification outputs
├── plotting/
│   └── plot_prb_figures.py         # Generates publication-grade Figs. 1-7 (PDF and 300 dpi PNG)
├── figures/                        # Generated vector PDF and 300 dpi PNG copies of Figs. 1-7
└── formal_witness/
    ├── README.md                   # Provenance, exact scope, and verification notes for PC-2620
    └── Solution.lean               # Machine-verified Lean 4 spectral witness (fixed high-background case)
```

## Units, Parameters, and Random Seeds

All calculations use $\hbar = 1$ with energies, hoppings, potentials, and decay rates measured in units of a fixed reference energy scale $J_0 = 1$, times in units of $1/J_0$, coordinates $(x, y)$ and source distances $d$ in lattice spacings, and speeds in lattice spacings per unit time.

- **Clean reference lattice**: vertical SSH hoppings $u = 1$, $v = 2$ (unpaired top $A$ termination, $M = N(2N-1)$ orbitals); horizontal amplitude drift entries $a = 1/20$ (leftward) and $b = 1/80$ (rightward), giving reciprocal hopping $J = \sqrt{ab} = 1/40$, bias ratio $r = \sqrt{b/a} = 1/2$, horizontal common amplitude damping $g = a + b = 1/16$; low-background sublattice amplitude dampings $\gamma_A = 0$, $\gamma_B = 5/8$, giving $L = g + \gamma_A = 1/16$ and $\Delta = (\gamma_B - \gamma_A)/2 = 5/16$.
- **High-background comparison instance**: $\gamma_A = 1/2$, $\gamma_B = 9/8$ (same $\Delta = 5/16$, shifted $L = 9/16$).
- **Deterministic random seeds** (NumPy PCG64):
  - `disorder/disorder.py` and `disorder/edge_reduction.py`: `np.random.SeedSequence([2620, N, seed])`.
  - `disorder/distant.py`: `np.random.SeedSequence([2620, 413, seed, x, sublattice])`, guaranteeing identical nested site-potential prefixes across $N = 40, 64, 80$.
  - `disorder/mode_accuracy.py`: `np.random.default_rng(81620)` for inverse-iteration initial vectors.

## Environment Setup

The released datasets and figures were generated with Python 3.12 and the exact package versions listed in `requirements.txt` (`numpy==2.4.4`, `scipy==1.17.1`, `pandas==3.0.2`, `matplotlib==3.10.8`, `threadpoolctl==3.6.0`).

```bash
python -m venv .venv
source .venv/bin/activate
pip install -r requirements.txt
```

For reproducible floating-point reductions and parallel process scaling, single-threaded BLAS is enforced automatically inside `reproduce.py` and the disorder scripts (`OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`).

## Reproducing Results and Figures

All commands below should be run from the repository root.

### 1. Regenerate Figs. 1--7 from Included Datasets (~10 s)

```bash
python reproduce.py --figures-only
```

Or directly:

```bash
python plotting/plot_prb_figures.py
```

This writes `figures/fig1_model.{pdf,png}` through `figures/fig7_detuning_range.{pdf,png}` from `data/` and `disorder/`.

### 2. Fast Numerical Checks and Figures (~1 min)

```bash
python reproduce.py --fast
```

Runs `dynamics/calculate.py`, `disorder/bounds.py`, `perturbation_maps.py`, `verification/fock_verification.py`, and `plotting/plot_prb_figures.py`.

### 3. Complete End-to-End Regeneration

```bash
python reproduce.py --all --workers 4
```

This regenerates every dataset, independent check, and figure from scratch. Individual stages can also be run independently:

```bash
# Clean dynamics and period-two column detuning
python dynamics/calculate.py
python dynamics/staggered.py

# Independent verification (Fock space, finite-chain Sylvester/Lyapunov, frequency domain)
python verification/fock_verification.py
python verification/terminal.py
python verification/staggered_frequency.py

# Disorder ensembles, projector checks, reduced edge operator, and distant collection
python disorder/disorder.py --workers 4
python disorder/validation.py
python disorder/mode_accuracy.py
python disorder/edge_reduction.py
python disorder/bounds.py
python disorder/distant.py --workers 4
python perturbation_maps.py

# Publication figures
python plotting/plot_prb_figures.py
```

## Mapping to Manuscript Figures, Tables, and Verification Checks

| Manuscript Item | Generating Script(s) | Primary Data File(s) |
| --- | --- | --- |
| Fig. 1 (Model geometry, spectrum, right modes) | `dynamics/calculate.py`, `plotting/plot_prb_figures.py` | `data/drift_spectrum.csv` |
| Fig. 2 (Local, global, and single-mode selection) | `dynamics/calculate.py`, `plotting/plot_prb_figures.py` | `data/uniform.csv`, `data/scales.csv`, `data/mode_collapse.csv` |
| Fig. 3 (Isospectral bias reversal & regional counting) | `dynamics/calculate.py`, `plotting/plot_prb_figures.py` | `data/column.csv`, `data/map_t040_r*.npz` |
| Fig. 4 & Table II (Clean distance scaling & pulse collapse) | `dynamics/calculate.py`, `verification/terminal.py`, `plotting/plot_prb_figures.py` | `data/arrival.csv`, `data/terminal_jumps.csv`, `data/pulse_profiles.csv`, `verification/outputs/terminal_finite.csv` |
| Fig. 5 (Loss-contrast trade-off & onsite disorder stability) | `dynamics/calculate.py`, `disorder/disorder.py`, `disorder/bounds.py`, `disorder/edge_reduction.py` | `data/loss_contrast.csv`, `disorder/summary.csv`, `disorder/bounds.csv`, `disorder/edge_model.csv` |
| Fig. 6 (Nonseparable spectra, worst-mode maps, isospectral ratios) | `perturbation_maps.py`, `disorder/disorder.py`, `plotting/plot_prb_figures.py` | `data/coupled_random_bond.npz`, `data/coupled_onsite.npz`, `disorder/samples.csv` |
| Fig. 7 & Tables III--IV (Period-two detuning & paired distant disorder) | `dynamics/staggered.py`, `disorder/distant.py`, `verification/staggered_frequency.py` | `data/staggered_distances.csv`, `data/staggered_traces.npz`, `disorder/distant_samples.csv`, `disorder/distant_summary.csv`, `verification/outputs/staggered_frequency.csv` |
| Table I (Physical control regimes) | `dynamics/calculate.py` | `data/controls.csv`, `data/source_controls.csv` |
| Appendix F (Full Fock space, Sylvester/Lyapunov, Riesz projectors, inverse iteration) | `verification/fock_verification.py`, `verification/terminal.py`, `disorder/validation.py`, `disorder/mode_accuracy.py` | `verification/outputs/full_fock.json`, `verification/outputs/terminal_summary.json`, `verification/outputs/staggered_finite.csv`, `disorder/projector_validation.csv`, `disorder/mode_accuracy.csv`, `disorder/distant_validation.csv`, `disorder/distant_sizes.csv` |

## Formal Witness Provenance and Scope

The directory `formal_witness/` preserves the standalone Lean 4 formalization `Solution.lean` originally developed for [Physics Commons Problem PC-2620](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2620). That formal proof certifies the clean spectral witness and single-excitation visibility specifically for the **fixed high-background parameter instance** ($\gamma_A = 1/2$, $\gamma_B = 9/8$). All general parameter regimes, low-background ($\gamma_A = 0$) many-body dynamics, covariance closure, remote transport laws, period-two detuning asymptotics, and two-dimensional disorder analyses in the article are established analytically and numerically in the Python codebase. See [`formal_witness/README.md`](formal_witness/README.md) for details.
