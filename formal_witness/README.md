# Machine-Verified Spectral Witness (Physics Commons Problem PC-2620)

This directory retains the standalone Lean 4 formalization `Solution.lean` originally developed in connection with [Physics Commons Problem PC-2620](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2620) (recorded at [OpenRSI-Foundation/physics-commons#334](https://github.com/OpenRSI-Foundation/physics-commons/issues/334)).

## Exact Scope and Relation to the Article

`Solution.lean` certifies a **fixed-parameter, high-background instance** of the clean separable lattice:

- Vertical SSH couplings: $u = 1$, $v = 2$ (unpaired top $A$ termination, $N$ columns, $M = N(2N-1)$ orbitals for every $N \ge 2$).
- Horizontal drift entries: leftward $a = 1/20$, rightward $b = 1/80$ ($J = 1/40$, $r = 1/2$, symmetric bond-loss amplitude $1/4$ on padded anchors, horizontal common amplitude damping $g = 1/16$).
- Fixed high-background sublattice amplitude dampings: $\gamma_A = 1/2$ (population rate $1$ on $A$) and $\gamma_B = 9/8$ (population rate $9/4$ on $B$), giving $\Delta = (\gamma_B - \gamma_A)/2 = 5/16$ and $L = g + \gamma_A = 9/16$.

For this fixed instance (`Proof.M0` and `Proof.S0`), `Solution.lean` proves the registered target theorem `higherOrderSkinDistillation` with explicit rational witnesses $(r_x, r_y, C, q, \delta) = (1/2, 1, 32, 1/2, 1/5)$, establishing:

1. **Local Hermiticity and connected nonreciprocity** (`Proof.M0_localHermitian`, `Proof.M0_connectedNonreciprocal`).
2. **Reciprocal-gauge symmetry** (`Proof.M0_reciprocalDrift_isSymm`): Kronecker-sum structure and exact symmetry of the gauged drift matrix for every $N \ge 2$.
3. **Explicit diagonalization** (`Proof.S0_diagonalizes`): normalized finite sine basis horizontally, orthogonal singular-vector basis vertically, and explicit $2 \times 2$ block inverses.
4. **Boundary branch and corner tail bound** (`Proof.S0_boundaryBranch`): exactly $N$ corner-localized modes with $N$-uniform tail bound $24(1/2)^l$ and bulk reciprocal marginals bounded by $10/N$.
5. **Population decay-rate separation** (`Proof.S0_separatedRates`): unique slowest mode $k = 1$ with population-rate gap strictly exceeding $17/40$ (witness $\delta = 1/5$).
6. **Single-excitation density visibility** (`Proof.S0_visibleInDensity`): explicit modal trajectory in the vacuum-plus-single-excitation sector starting at $s = (0, A_0)$ with positive asymptotic corner weight.

All general parameter regimes, low-background ($\gamma_A = 0$) many-body dynamics, full Fock-space recycling similarity and covariance closure, covariance decay-rate separations, equal-time regional Bernoulli statistics, isospectral bias reversal, large-distance transport asymptotics, period-two detuning scaling, and two-dimensional disorder analyses presented in the *Physical Review B* article are established analytically and numerically in the main Python codebase rather than inside `Solution.lean`.

## Verification Notes

`Solution.lean` is a single self-contained Lean 4 / Mathlib source file (`3251` lines) that was verified locally with Lean 4 (Mathlib) without `sorry` or custom axioms. To check it in a Lean 4 + Mathlib project matching the Lean 4 / Mathlib API used in the file, place `Solution.lean` inside a Lake project depending on `mathlib` and run:

```bash
lake env lean Solution.lean
```
