# Disorder and Distant-Collection Calculations

This directory contains the calculation scripts and CSV datasets supporting the spectral-stability, mode-redistribution, reduced-edge, Riesz-projector, and distant-disorder results in the article.

All scripts use single-threaded BLAS per worker process (`OPENBLAS_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`, `OMP_NUM_THREADS=1`, `MKL_NUM_THREADS=1`) and can be run from this directory or from the repository root:

```bash
python disorder/disorder.py --workers 3
python disorder/validation.py
python disorder/mode_accuracy.py
python disorder/edge_reduction.py
python disorder/bounds.py
python disorder/distant.py --workers 4
```

## Scripts and Random Seeds

- `disorder.py` writes `samples.csv` (480 finite-lattice realizations across `N = 8, 12, 16, 20`) and `summary.csv` (ensemble statistics grouped by size, perturbation kind, strength, and metric). Random fields use NumPy PCG64 via `SeedSequence([2620, N, seed])`, with identical unit fields scaled across perturbation strengths. The six perturbation classes are `clean`, `onsite` (336 paired cases), `bond` (12 deterministic intracell vertical modulations), `random_bond` (72 random vertical intracell bond cases), `extra_loss` (48 nonnegative extra onsite amplitude-loss cases), and `cross_bond` (8 deterministic coherent cross-column links).
- `validation.py` writes `projector_validation.csv` (comparing eigenvector projectors, ordered complex Schur-Sylvester projectors, and 48-/96-node physical-coordinate sparse resolvent contour integrals across 12 nonseparable realizations) and `signed_response.csv` (sign-flipped coherent perturbation checks).
- `mode_accuracy.py` writes `mode_accuracy.csv`, verifying the smallest onsite-disorder corner weights (down to $w_{\min} \sim 1.7 \times 10^{-13}$) with sparse inverse iteration in physical and gauged coordinates.
- `edge_reduction.py` writes `edge_model.csv`, comparing all 336 full two-dimensional onsite-disorder realizations against the $N$-site projected edge operator $\widetilde{K}_{\mathrm{edge}}$ (and matching full 2D complex eigenvalues directly for seeds 0--3 per size and strength).
- `bounds.py` writes `bounds.csv`, evaluating the analytical clean, real onsite potential, and vertical-bond spectral and finite-time density bounds across sizes and strengths.
- `distant.py` propagates the physical adjoint detector vector $\bm{\psi}_s(t) = e^{K_V^\dagger t}\mathbf{e}_s$ up to $t_{\mathrm{end}} = 3072$ across $N \in \{40, 64, 80\}$ ($75$ generators and $450$ generator-distance combinations at $d \in \{4, 8, 12, 16, 24, 32\}$), writing `distant_samples.csv`, `distant_summary.csv`, `distant_curves.csv`, `distant_sizes.csv`, and `distant_validation.csv`. Independent site potentials use `SeedSequence([2620, 413, seed, x, sublattice])`, ensuring identical nested field prefixes across sizes $N = 40, 64, 80$.

## Column Definitions

All energies, hoppings, potentials, and rates use the fixed energy unit $J_0 = 1$ ($\hbar = 1$, with $u = 1$ in the reference parameter set). The slow cluster counted by `nslow` consists of drift eigenvalues with $\operatorname{Re}\lambda > -0.21875$.

- `gap_pop`, `gap_cov`, `slow_imag_max`, `bulk_imag_min`: signed population and covariance real-part separations $d_{\mathrm{pop}}$, $d_{\mathrm{cov}}$ and imaginary-part extrema.
- `corner_mass_min`, `corner_mass_median`: minimum and median corner-region weight $\|\Pi_R R_j\|_2^2$ in $R = \{x < 4, y < 4\}$ over physical unit-normalized slow right eigenvectors.
- `edge_overlap_min`: minimum squared overlap with the clean vertical edge orbital summed over all columns.
- `worst_x_physical`, `worst_x_gauged`, `worst_y_strip`: horizontal centroid (physical and gauged) and physical probability in $y < 4$ for the slow mode achieving `corner_mass_min`.
- `n8`, `n8_slow`, `n8_fast`, `n8_interference`, `rel8`: unconditional full-filling corner occupation $n_s(8)$, its physical slow/fast/interference decomposition, and relative slow-sector discrepancy $|n_s(8) - n_s^{\mathrm{b}}(8)| / n_s^{\mathrm{b}}(8)$.
- `projector_overlap_cond`, `projector_duality_res`, `projector_invariance_rel`: numerical conditioning and duality/invariance residuals of the slow-sector Riesz projector.
- `column_region40`, `column_fraction40` (and `_r1`, `_r2` suffixes): regional particle count $M_R(40)$ and surviving fraction from filled column $x_0 = 4$ at $r = 1/2$ and isospectral controls $r = 1, 2$ on the identical disorder realization.
- `uniform_n8`, `peak`, `t_peak`, `end_count`, `tail_count_bound` (in `distant_*.csv`): paired full-filling corner occupation at $t = 8$, remote filled-column arrival peak and time, cumulative expected terminal jump count $\mathbb{E}[\mathcal{N}_{\mathrm{end}}]$, and the upper bound on omitted counts beyond $t_{\mathrm{end}} = 3072$.
