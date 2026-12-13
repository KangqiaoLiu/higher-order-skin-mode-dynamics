import Mathlib

-- =========================================================================
-- Module: Base.lean
-- =========================================================================

namespace PC002620

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Bulk coefficients and high-side termination of a square lattice. -/
structure Lattice where
  orbitals : ℕ
  cutX : Fin orbitals → Bool
  cutY : Fin orbitals → Bool
  radius : ℕ
  channels : ℕ
  hopping : ℤ × ℤ → Fin orbitals → Fin orbitals → ℂ
  loss : Fin channels → ℤ × ℤ → Fin orbitals → ℂ

namespace Lattice

def WithinRange (M : Lattice) (d : ℤ × ℤ) : Prop :=
  d.1.natAbs ≤ M.radius ∧ d.2.natAbs ≤ M.radius

def LocalHermitian (M : Lattice) : Prop :=
  (∀ d a b, M.hopping (-d.1, -d.2) b a = star (M.hopping d a b)) ∧
  (∀ d, ¬ M.WithinRange d → ∀ a b, M.hopping d a b = 0) ∧
  (∀ d, ¬ M.WithinRange d → ∀ k a, M.loss k d a = 0)

abbrev Site (M : Lattice) (N : ℕ) :=
  Σ a : Fin M.orbitals,
    Fin (N - (if M.cutX a then 1 else 0)) × Fin (N - (if M.cutY a then 1 else 0))

abbrev Mat (M : Lattice) (N : ℕ) := Matrix (M.Site N) (M.Site N) ℂ
abbrev SectorMat (M : Lattice) (N : ℕ) :=
  Matrix (Option (M.Site N)) (Option (M.Site N)) ℂ

/-- Jump anchors range from `-radius` to `N - 1 + radius` along each axis. -/
abbrev Jump (M : Lattice) (N : ℕ) :=
  Fin M.channels × Fin (N + 2 * M.radius) × Fin (N + 2 * M.radius)

def x {M : Lattice} {N : ℕ} (p : M.Site N) : ℕ := p.2.1.val
def y {M : Lattice} {N : ℕ} (p : M.Site N) : ℕ := p.2.2.val

def oneParticleHamiltonian (M : Lattice) (N : ℕ) : M.Mat N :=
  fun p q => M.hopping ((x p : ℤ) - x q, (y p : ℤ) - y q) p.1 q.1

def lossAmplitude (M : Lattice) (N : ℕ) (k : M.Jump N) (p : M.Site N) : ℂ :=
  M.loss k.1 ((x p : ℤ) - k.2.1.val + M.radius, (y p : ℤ) - k.2.2.val + M.radius) p.1

def lossGram (M : Lattice) (N : ℕ) : M.Mat N :=
  fun p q => ∑ k : M.Jump N, star (M.lossAmplitude N k p) * M.lossAmplitude N k q

def drift (M : Lattice) (N : ℕ) : M.Mat N :=
  (-Complex.I) • M.oneParticleHamiltonian N - (1 / 2 : ℂ) • M.lossGram N

/-- `none` denotes the vacuum and `some p` the excitation at site `p`. -/
def sectorHamiltonian (M : Lattice) (N : ℕ) : M.SectorMat N
  | some p, some q => M.oneParticleHamiltonian N p q
  | _, _ => 0

def jumpMatrix (M : Lattice) (N : ℕ) (k : M.Jump N) : M.SectorMat N
  | none, some p => M.lossAmplitude N k p
  | _, _ => 0

def lindblad (M : Lattice) (N : ℕ) (ρ : M.SectorMat N) : M.SectorMat N :=
  let H := M.sectorHamiltonian N
  (-Complex.I) • (H * ρ - ρ * H) +
    ∑ k : M.Jump N,
      let J := M.jumpMatrix N k
      let Jdag := J.conjTranspose
      let G := Jdag * J
      J * ρ * Jdag - (1 / 2 : ℂ) • (G * ρ + ρ * G)

def siteProjector (M : Lattice) (N : ℕ) (p : Option (M.Site N)) : M.SectorMat N :=
  fun a b => if a = p ∧ b = p then 1 else 0

def occupation {M : Lattice} {N : ℕ} (ρ : M.SectorMat N) (p : M.Site N) : ℝ :=
  (ρ (some p) (some p)).re

def ConnectedNonreciprocal (M : Lattice) (N : ℕ) : Prop :=
  let A := M.drift N
  (∀ p q, Relation.ReflTransGen (fun i j => A i j ≠ 0) p q) ∧
  (∃ p q, x p + 1 = x q ∧ y p = y q ∧
    Complex.normSq (A p q) ≠ Complex.normSq (A q p)) ∧
  (∃ p q, x p = x q ∧ y p + 1 = y q ∧ A p q ≠ 0)

def gauge {M : Lattice} {N : ℕ} (rx ry : ℝ) (p : M.Site N) : ℂ :=
  ((rx ^ x p * ry ^ y p : ℝ) : ℂ)

/-- Drift conjugated by the diagonal matrix of positive gauge factors. -/
def reciprocalDrift (M : Lattice) (N : ℕ) (rx ry : ℝ) : M.Mat N :=
  fun p q => (gauge rx ry p)⁻¹ * M.drift N p q * gauge rx ry q

def mass {M : Lattice} {N : ℕ} (v : M.Site N → ℂ) (region : M.Site N → Prop) : ℝ := by
  classical
  exact ∑ p ∈ Finset.univ.filter region, Complex.normSq (v p)

def totalMass {M : Lattice} {N : ℕ} (v : M.Site N → ℂ) : ℝ :=
  ∑ p, Complex.normSq (v p)

end Lattice

open PC002620.Lattice

/-- Modes are labelled by a copy of the site index set. -/
structure Modes (M : Lattice) (N : ℕ) where
  vectors : M.Mat N
  inverse : M.Mat N
  eigenvalues : M.Site N → ℂ
  edge : Finset (M.Site N)
  target : M.Site N

namespace Modes

variable {M : Lattice} {N : ℕ}

def Diagonalizes (S : Modes M N) : Prop :=
  S.vectors * S.inverse = 1 ∧ S.inverse * S.vectors = 1 ∧
  M.drift N * S.vectors = S.vectors * Matrix.diagonal S.eigenvalues

def reciprocalVector (S : Modes M N) (rx ry : ℝ) (j : M.Site N) (p : M.Site N) : ℂ :=
  S.vectors p j / gauge rx ry p

def BoundaryBranch (S : Modes M N) (rx ry C q : ℝ) : Prop :=
  S.edge.card = N ∧ (∃ j, j ∉ S.edge) ∧
  (∀ j ∈ S.edge,
    let v := fun p => S.vectors p j
    let w := S.reciprocalVector rx ry j
    (∀ l : ℕ, mass w (fun p => l ≤ y p) ≤ C * q ^ l * totalMass w) ∧
    (∀ l : ℕ, mass w (fun p => x p = l) ≤ C / (N : ℝ) * totalMass w) ∧
    (∀ l : ℕ, mass v (fun p => l ≤ x p + y p) ≤ C * q ^ l * totalMass v)) ∧
  (∀ j, j ∉ S.edge →
    let w := S.reciprocalVector rx ry j
    (∀ l : ℕ, mass w (fun p => x p = l) ≤ C / (N : ℝ) * totalMass w) ∧
    (∀ l : ℕ, mass w (fun p => y p = l) ≤ C / (N : ℝ) * totalMass w))

def covarianceRate (S : Modes M N) (j k : M.Site N) : ℝ :=
  -(S.eigenvalues j).re - (S.eigenvalues k).re

def populationRate (S : Modes M N) (j : M.Site N) : ℝ :=
  S.covarianceRate j j

def SeparatedRates (S : Modes M N) (gap : ℝ) : Prop :=
  S.target ∈ S.edge ∧ 0 < S.populationRate S.target ∧
  (∀ j, j ≠ S.target → S.populationRate S.target < S.populationRate j) ∧
  (∀ j ∈ S.edge, ∀ k, k ∉ S.edge → S.populationRate j + 2 * gap ≤ S.populationRate k)

def amplitude (S : Modes M N) (s : M.Site N) (t : ℝ) (p : M.Site N) : ℂ :=
  ∑ j : M.Site N, S.vectors p j * Complex.exp (S.eigenvalues j * (t : ℂ)) * S.inverse j s

def trajectory (S : Modes M N) (s : M.Site N) (t : ℝ) : M.SectorMat N :=
  let u := S.amplitude s t
  fun a b =>
    match a, b with
    | none, none => ((1 - totalMass u : ℝ) : ℂ)
    | some p, some q => u p * star (u q)
    | _, _ => 0

def VisibleInDensity (S : Modes M N) (s : M.Site N) : Prop :=
  let ρ := S.trajectory s
  let vacuum := M.siteProjector N none
  let weight := Complex.normSq (S.vectors s S.target * S.inverse S.target s)
  ρ 0 = M.siteProjector N (some s) ∧ M.lindblad N vacuum = 0 ∧
  (∀ t : ℝ, 0 ≤ t → totalMass (S.amplitude s t) ≤ 1) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ a b,
    HasDerivAt (fun time : ℝ => ρ time a b) (M.lindblad N (ρ t) a b) t) ∧
  0 < weight ∧
  Tendsto (fun t : ℝ =>
    Real.exp (S.populationRate S.target * t) * (occupation (ρ t) s - occupation vacuum s))
    atTop (𝓝 weight)

end Modes

/-- One choice of couplings and constants must work for every square sample. -/
def Lattice.DistillsCorner (M : Lattice) (observedOrbital : Fin M.orbitals)
    (rx ry C q gap : ℝ) : Prop :=
  M.LocalHermitian ∧
  0 < rx ∧ rx < 1 ∧ 0 < ry ∧ ry ≤ 1 ∧ 0 < C ∧ 0 < q ∧ q < 1 ∧ 0 < gap ∧
  ∀ N : ℕ, 2 ≤ N →
    ∃ (S : Modes M N) (s : M.Site N),
      s.1 = observedOrbital ∧ x s = 0 ∧ y s = 0 ∧
      M.ConnectedNonreciprocal N ∧ (M.reciprocalDrift N rx ry).IsSymm ∧
      S.Diagonalizes ∧ S.BoundaryBranch rx ry C q ∧
      S.SeparatedRates gap ∧ S.VisibleInDensity s

-- =========================================================================
-- Part 1: Discrete Sine Basis Engine
-- =========================================================================

namespace Proof

private lemma two_mul_sin_mul_cos_eq (a b : ℝ) :
    2 * Real.sin a * Real.cos b = Real.sin (b + a) - Real.sin (b - a) := by
  rw [Real.sin_add, Real.sin_sub]; ring

private lemma two_mul_sin_mul_sin_eq (a b : ℝ) :
    2 * Real.sin a * Real.sin b = Real.cos (a - b) - Real.cos (a + b) := by
  rw [Real.cos_sub, Real.cos_add]; ring

private lemma sum_cos_mul_sin_half (M : ℕ) (α : ℝ) :
    2 * Real.sin (α / 2) * (∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) : ℝ) * α)) =
      Real.sin (((M : ℝ) + 1 / 2) * α) - Real.sin (α / 2) := by
  induction M with
  | zero => simp [div_eq_inv_mul]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hstep : 2 * Real.sin (α / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * α) =
        Real.sin ((((m + 1 : ℕ) : ℝ) + 1 / 2) * α) - Real.sin (((m : ℝ) + 1 / 2) * α) := by
      have h1 : (((m + 1 : ℕ) : ℝ) * α) + α / 2 = ((((m + 1 : ℕ) : ℝ) + 1 / 2) * α) := by push_cast; ring
      have h2 : (((m + 1 : ℕ) : ℝ) * α) - α / 2 = (((m : ℝ) + 1 / 2) * α) := by push_cast; ring
      rw [two_mul_sin_mul_cos_eq, h1, h2]
    linarith

private lemma sin_int_pi_sub (d : ℤ) (x : ℝ) :
    Real.sin ((d : ℝ) * Real.pi - x) = -((-1 : ℝ) ^ d * Real.sin x) := by
  rw [Real.sin_sub, Real.sin_int_mul_pi, Real.cos_int_mul_pi]
  ring

private lemma sum_cos_pi_div (M : ℕ) (d : ℤ) (hd0 : 0 < d) (hd1 : d < 2 * (M + 1 : ℤ)) :
    ∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) : ℝ) * ((d : ℝ) * Real.pi / (M + 1 : ℝ))) =
      -(((-1 : ℝ) ^ d + 1) / 2) := by
  set α : ℝ := (d : ℝ) * Real.pi / (M + 1 : ℝ)
  have hMpos : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hα_pos : 0 < α / 2 := by
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
    have : 0 < α := div_pos (mul_pos hd_r Real.pi_pos) hMpos
    linarith
  have hα_lt : α / 2 < Real.pi := by
    have hd_r : (d : ℝ) < 2 * (M + 1 : ℝ) := by exact_mod_cast hd1
    have h1 : α < 2 * Real.pi := by
      rw [div_lt_iff₀ hMpos]
      nlinarith [Real.pi_pos]
    linarith
  have hsin_ne : Real.sin (α / 2) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt)
  have hsum := sum_cos_mul_sin_half M α
  have harg : ((M : ℝ) + 1 / 2) * α = (d : ℝ) * Real.pi - α / 2 := by
    dsimp [α]; field_simp; ring
  rw [harg, sin_int_pi_sub] at hsum
  have hkey : 2 * Real.sin (α / 2) *
      (∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) : ℝ) * α)) =
      2 * Real.sin (α / 2) * (-(((-1 : ℝ) ^ d + 1) / 2)) := by
    rw [hsum]; ring
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin_ne) hkey

lemma abs_sin_nat_mul_le (m : ℕ) (θ : ℝ) :
    |Real.sin ((m : ℝ) * θ)| ≤ (m : ℝ) * |Real.sin θ| := by
  induction m with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((k : ℝ) * θ) * Real.cos θ| + |Real.cos ((k : ℝ) * θ) * Real.sin θ| := abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((k : ℝ) * θ)| * 1 + 1 * |Real.sin θ| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ (k : ℝ) * |Real.sin θ| + |Real.sin θ| := by linarith
      _ = ((k : ℝ) + 1) * |Real.sin θ| := by ring

def sineBasis (M : ℕ) (i k : Fin M) : ℝ :=
  Real.sqrt (2 / ((M + 1 : ℕ) : ℝ)) *
    Real.sin (((i.val + 1 : ℕ) : ℝ) * (((k.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)))

lemma sineBasis_symm (M : ℕ) (i k : Fin M) : sineBasis M i k = sineBasis M k i := by
  unfold sineBasis; congr 2; ring

lemma sineBasis_ortho (M : ℕ) (k₁ k₂ : Fin M) :
    ∑ i : Fin M, sineBasis M i k₁ * sineBasis M i k₂ = if k₁ = k₂ then 1 else 0 := by
  have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hsq : Real.sqrt (2 / ((M + 1 : ℕ) : ℝ)) * Real.sqrt (2 / ((M + 1 : ℕ) : ℝ)) =
      2 / ((M + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
  have hrew : ∑ i : Fin M, sineBasis M i k₁ * sineBasis M i k₂ =
      (1 / ((M + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range M,
        (Real.cos (((j + 1 : ℕ) : ℝ) * ((((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))) -
         Real.cos (((j + 1 : ℕ) : ℝ) * ((((k₁.val + k₂.val + 2 : ℕ) : ℤ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)))) := by
    simp only [sineBasis]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      Real.sqrt (2 / ((M + 1 : ℕ) : ℝ)) * Real.sin (((i + 1 : ℕ) : ℝ) * (((k₁.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))) *
      (Real.sqrt (2 / ((M + 1 : ℕ) : ℝ)) * Real.sin (((i + 1 : ℕ) : ℝ) * (((k₂.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)))))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul :
        Real.sqrt (2 / ((M + 1 : ℕ) : ℝ)) * Real.sin (((j + 1 : ℕ) : ℝ) * (((k₁.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))) *
        (Real.sqrt (2 / ((M + 1 : ℕ) : ℝ)) * Real.sin (((j + 1 : ℕ) : ℝ) * (((k₂.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)))) =
        (1 / ((M + 1 : ℕ) : ℝ)) * (2 * Real.sin (((j + 1 : ℕ) : ℝ) * (((k₁.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))) *
          Real.sin (((j + 1 : ℕ) : ℝ) * (((k₂.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)))) := by
      calc Real.sqrt (2 / ((M + 1 : ℕ) : ℝ)) * Real.sin (((j + 1 : ℕ) : ℝ) * (((k₁.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))) *
            (Real.sqrt (2 / ((M + 1 : ℕ) : ℝ)) * Real.sin (((j + 1 : ℕ) : ℝ) * (((k₂.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))))
          = (Real.sqrt (2 / ((M + 1 : ℕ) : ℝ)) * Real.sqrt (2 / ((M + 1 : ℕ) : ℝ))) *
            (Real.sin (((j + 1 : ℕ) : ℝ) * (((k₁.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))) *
             Real.sin (((j + 1 : ℕ) : ℝ) * (((k₂.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)))) := by ring
        _ = (2 / ((M + 1 : ℕ) : ℝ)) *
            (Real.sin (((j + 1 : ℕ) : ℝ) * (((k₁.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))) *
             Real.sin (((j + 1 : ℕ) : ℝ) * (((k₂.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)))) := by rw [hsq]
        _ = _ := by ring
    rw [hmul, two_mul_sin_mul_sin_eq]
    congr 1; congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hrew, Finset.sum_sub_distrib]
  have hdplus0 : (0 : ℤ) < ((k₁.val + k₂.val + 2 : ℕ) : ℤ) := by omega
  have hdplus1 : ((k₁.val + k₂.val + 2 : ℕ) : ℤ) < 2 * (M + 1 : ℤ) := by omega
  have hsum_plus := sum_cos_pi_div M ((k₁.val + k₂.val + 2 : ℕ) : ℤ) hdplus0 hdplus1
  have hplus_eq : ∑ j ∈ Finset.range M,
      Real.cos (((j + 1 : ℕ) : ℝ) * ((((k₁.val + k₂.val + 2 : ℕ) : ℤ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))) =
      -(((-1 : ℝ) ^ ((k₁.val + k₂.val + 2 : ℕ) : ℤ) + 1) / 2) := by
    convert hsum_plus using 2; push_cast; rfl
  rw [hplus_eq]
  split_ifs with heq
  · subst heq
    have hzero : ∑ j ∈ Finset.range M,
        Real.cos (((j + 1 : ℕ) : ℝ) * ((((k₁.val : ℤ) - (k₁.val : ℤ) : ℤ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))) = (M : ℝ) := by
      simp
    rw [hzero]
    have heven : (-1 : ℝ) ^ ((k₁.val + k₁.val + 2 : ℕ) : ℤ) = 1 := by
      have : ((k₁.val + k₁.val + 2 : ℕ) : ℤ) = 2 * ((k₁.val + 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_mul]; norm_num
    rw [heven]
    have hMne : ((M + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hMpos
    push_cast at hMne ⊢; field_simp; ring
  · have hne : k₁.val ≠ k₂.val := fun h => heq (Fin.ext h)
    have hminus_eq : ∑ j ∈ Finset.range M,
        Real.cos (((j + 1 : ℕ) : ℝ) * ((((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))) =
        -(((-1 : ℝ) ^ ((k₁.val : ℤ) - (k₂.val : ℤ)) + 1) / 2) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd0 : (0 : ℤ) < (k₂.val : ℤ) - (k₁.val : ℤ) := by omega
        have hd1 : (k₂.val : ℤ) - (k₁.val : ℤ) < 2 * (M + 1 : ℤ) := by omega
        have hs := sum_cos_pi_div M ((k₂.val : ℤ) - (k₁.val : ℤ)) hd0 hd1
        have hcos : ∑ j ∈ Finset.range M,
            Real.cos (((j + 1 : ℕ) : ℝ) * ((((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))) =
            ∑ j ∈ Finset.range M,
            Real.cos (((j + 1 : ℕ) : ℝ) * ((((k₂.val : ℤ) - (k₁.val : ℤ) : ℤ) : ℝ) * Real.pi / (M + 1 : ℝ))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Real.cos_neg]; congr 1; push_cast; ring
        rw [hcos, hs]
        have hpow : (-1 : ℝ) ^ ((k₂.val : ℤ) - (k₁.val : ℤ)) = (-1 : ℝ) ^ ((k₁.val : ℤ) - (k₂.val : ℤ)) := by
          have : ((k₂.val : ℤ) - (k₁.val : ℤ)) = -((k₁.val : ℤ) - (k₂.val : ℤ)) := by ring
          rw [this, zpow_neg, ← inv_zpow]; norm_num
        rw [hpow]
      · have hd0 : (0 : ℤ) < (k₁.val : ℤ) - (k₂.val : ℤ) := by omega
        have hd1 : (k₁.val : ℤ) - (k₂.val : ℤ) < 2 * (M + 1 : ℤ) := by omega
        have hs := sum_cos_pi_div M ((k₁.val : ℤ) - (k₂.val : ℤ)) hd0 hd1
        convert hs using 2; push_cast; rfl
    rw [hminus_eq]
    have hpar : (-1 : ℝ) ^ ((k₁.val + k₂.val + 2 : ℕ) : ℤ) = (-1 : ℝ) ^ ((k₁.val : ℤ) - (k₂.val : ℤ)) := by
      have : ((k₁.val + k₂.val + 2 : ℕ) : ℤ) = ((k₁.val : ℤ) - (k₂.val : ℤ)) + 2 * ((k₂.val + 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_add₀ (by norm_num), zpow_mul]; norm_num
    rw [hpar]; ring

lemma sineBasis_complete (M : ℕ) (i₁ i₂ : Fin M) :
    ∑ k : Fin M, sineBasis M i₁ k * sineBasis M i₂ k = if i₁ = i₂ then 1 else 0 := by
  simpa [sineBasis_symm] using sineBasis_ortho M i₁ i₂

lemma sineBasis_path_eigen (M : ℕ) (i k : Fin M) :
    ∑ j : Fin M, (if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℝ) else 0) * sineBasis M j k =
      2 * Real.cos (((k.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)) * sineBasis M i k := by
  set θ : ℝ := ((k.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)
  set c : ℝ := Real.sqrt (2 / ((M + 1 : ℕ) : ℝ))
  have htrig : ∀ n : ℕ, Real.sin (((n : ℝ) + 2) * θ) + Real.sin ((n : ℝ) * θ) =
      2 * Real.cos θ * Real.sin (((n : ℝ) + 1) * θ) := fun n => by
    have h1 : ((n : ℝ) + 2) * θ = ((n : ℝ) + 1) * θ + θ := by ring
    have h2 : (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have hsum_split :
      ∑ j : Fin M, (if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℝ) else 0) * sineBasis M j k =
      (if h : i.val + 1 < M then sineBasis M ⟨i.val + 1, h⟩ k else 0) +
      (if h : 0 < i.val then sineBasis M ⟨i.val - 1, by omega⟩ k else 0) := by
    have hdec : ∀ j : Fin M,
        (if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℝ) else 0) * sineBasis M j k =
        (if i.val + 1 = j.val then sineBasis M j k else 0) +
        (if j.val + 1 = i.val then sineBasis M j k else 0) := fun j => by
      by_cases h1 : i.val + 1 = j.val <;> by_cases h2 : j.val + 1 = i.val <;> simp [h1, h2]
      omega
    simp_rw [hdec, Finset.sum_add_distrib]
    congr 1
    · by_cases h : i.val + 1 < M
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
        · simp
        · intro b _ hb
          have : i.val + 1 ≠ b.val := fun heq => hb (Fin.ext heq.symm)
          simp [this]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · simp only [h, ↓reduceDIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have : i.val + 1 ≠ b.val := by omega
        simp [this]
    · by_cases h : 0 < i.val
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · have : i.val - 1 + 1 = i.val := by omega
          simp [this]
        · intro b _ hb
          have : b.val + 1 ≠ i.val := fun heq => hb (Fin.ext (show b.val = i.val - 1 by omega))
          simp [this]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · simp only [h, ↓reduceDIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have : b.val + 1 ≠ i.val := by omega
        simp [this]
  rw [hsum_split]
  have hhi : (if h : i.val + 1 < M then sineBasis M ⟨i.val + 1, h⟩ k else 0) =
      c * Real.sin (((i.val : ℝ) + 2) * θ) := by
    by_cases h : i.val + 1 < M
    · simp only [h, ↓reduceDIte, sineBasis, c, θ]; congr 2; push_cast; ring
    · simp only [h, ↓reduceDIte]
      have harg : ((i.val : ℝ) + 2) * θ = ((k.val + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [θ]
        have hiMr : ((i.val : ℝ) + 2) = ((M + 1 : ℕ) : ℝ) := by
          have : i.val + 2 = M + 1 := by omega
          exact_mod_cast this
        rw [hiMr]; field_simp
      rw [harg, Real.sin_nat_mul_pi, mul_zero]
  have hlo : (if h : 0 < i.val then sineBasis M ⟨i.val - 1, by omega⟩ k else 0) =
      c * Real.sin ((i.val : ℝ) * θ) := by
    by_cases h : 0 < i.val
    · simp only [h, ↓reduceDIte, sineBasis, c, θ]
      have : ((i.val - 1 + 1 : ℕ) : ℝ) = (i.val : ℝ) := by
        have : i.val - 1 + 1 = i.val := by omega
        exact_mod_cast this
      rw [this]
    · simp only [h, ↓reduceDIte]
      have hi0 : i.val = 0 := by omega
      simp [hi0]
  rw [hhi, hlo, ← mul_add, htrig i.val]
  simp only [sineBasis, c, θ]
  have : (((i.val + 1 : ℕ) : ℝ)) = (i.val : ℝ) + 1 := by push_cast; rfl
  rw [this]; ring

-- =========================================================================
end Proof

end

end PC002620

-- =========================================================================
-- Module: Part2a.lean
-- =========================================================================

namespace PC002620
namespace Proof

open Filter Topology
open scoped BigOperators
open PC002620.Lattice

noncomputable section

def M0 : Lattice where
  orbitals := 2
  cutX := fun _ => false
  cutY := fun a => decide (a.val = 1)
  radius := 1
  channels := 4
  hopping := fun d a b =>
    if d = (-1, 0) ∧ a = b then (3 / 160 : ℂ) * Complex.I
    else if d = (1, 0) ∧ a = b then (-3 / 160 : ℂ) * Complex.I
    else if d = (0, 0) ∧ a ≠ b then 1
    else if d = (0, 1) ∧ a.val = 0 ∧ b.val = 1 then 2
    else if d = (0, -1) ∧ a.val = 1 ∧ b.val = 0 then 2
    else 0
  loss := fun k d a =>
    if k.val = 0 then (if a.val = 0 ∧ d.1 = 0 ∧ d.2 = 0 then 1 else 0)
    else if k.val = 1 then (if a.val = 1 ∧ d.1 = 0 ∧ d.2 = 0 then (3 / 2 : ℂ) else 0)
    else if k.val = 2 then
      (if a.val = 0 ∧ d.2 = 0 then (if d.1 = 0 then (1 / 4 : ℂ) else if d.1 = 1 then (-1 / 4 : ℂ) else 0) else 0)
    else
      (if a.val = 1 ∧ d.2 = 0 then (if d.1 = 0 then (1 / 4 : ℂ) else if d.1 = 1 then (-1 / 4 : ℂ) else 0) else 0)

lemma M0_localHermitian : M0.LocalHermitian := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨dx, dy⟩ a b
    by_cases h1 : dx = -1 ∧ dy = 0
    · rcases h1 with ⟨rfl, rfl⟩
      fin_cases a <;> fin_cases b <;> simp [M0, Complex.conj_I] <;> ring
    · by_cases h2 : dx = 1 ∧ dy = 0
      · rcases h2 with ⟨rfl, rfl⟩
        fin_cases a <;> fin_cases b <;> simp [M0, Complex.conj_I] <;> ring
      · by_cases h3 : dx = 0 ∧ dy = 0
        · rcases h3 with ⟨rfl, rfl⟩
          fin_cases a <;> fin_cases b <;> simp [M0]
        · by_cases h4 : dx = 0 ∧ dy = 1
          · rcases h4 with ⟨rfl, rfl⟩
            fin_cases a <;> fin_cases b <;> simp [M0]
          · by_cases h5 : dx = 0 ∧ dy = -1
            · rcases h5 with ⟨rfl, rfl⟩
              fin_cases a <;> fin_cases b <;> simp [M0]
            · have ha : (-dx, -dy) ≠ (-1, 0) := by intro h; simp [Prod.mk.injEq] at h; omega
              have hb : (-dx, -dy) ≠ (1, 0) := by intro h; simp [Prod.mk.injEq] at h; omega
              have hc : (-dx, -dy) ≠ (0, 0) := by intro h; simp [Prod.mk.injEq] at h; omega
              have hd : (-dx, -dy) ≠ (0, 1) := by intro h; simp [Prod.mk.injEq] at h; omega
              have he : (-dx, -dy) ≠ (0, -1) := by intro h; simp [Prod.mk.injEq] at h; omega
              have hf : (dx, dy) ≠ (-1, 0) := by intro h; simp [Prod.mk.injEq] at h; omega
              have hg : (dx, dy) ≠ (1, 0) := by intro h; simp [Prod.mk.injEq] at h; omega
              have hh : (dx, dy) ≠ (0, 0) := by intro h; simp [Prod.mk.injEq] at h; omega
              have hi : (dx, dy) ≠ (0, 1) := by intro h; simp [Prod.mk.injEq] at h; omega
              have hj : (dx, dy) ≠ (0, -1) := by intro h; simp [Prod.mk.injEq] at h; omega
              simp [M0, ha, hb, hc, hd, he, hf, hg, hh, hi, hj]
  · intro ⟨dx, dy⟩ hwr a b
    simp only [Lattice.WithinRange, M0] at hwr ⊢
    have hne : ¬(dx = -1 ∧ dy = 0) ∧ ¬(dx = 1 ∧ dy = 0) ∧ ¬(dx = 0 ∧ dy = 0) ∧
               ¬(dx = 0 ∧ dy = 1) ∧ ¬(dx = 0 ∧ dy = -1) := by omega
    simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
  · intro ⟨dx, dy⟩ hwr k a
    simp only [Lattice.WithinRange, M0] at hwr ⊢
    fin_cases k <;> simp <;> (try omega)
    · intro _ hy; have : dx ≠ 0 ∧ dx ≠ 1 := by omega
      simp [this.1, this.2]
    · intro _ hy; have : dx ≠ 0 ∧ dx ≠ 1 := by omega
      simp [this.1, this.2]

private lemma sum_site_channel (N : ℕ) (p q : M0.Site N) (c : ℂ) (a0 : ℕ) :
    ∑ kx : Fin (N + 2), ∑ ky : Fin (N + 2),
      star (if p.1.val = a0 ∧ (x p : ℤ) - kx.val + 1 = 0 ∧ (y p : ℤ) - ky.val + 1 = 0 then c else 0) *
      (if q.1.val = a0 ∧ (x q : ℤ) - kx.val + 1 = 0 ∧ (y q : ℤ) - ky.val + 1 = 0 then c else 0) =
    if p.1.val = a0 ∧ q.1.val = a0 ∧ x p = x q ∧ y p = y q then star c * c else 0 := by
  have hxp : x p + 1 < N + 2 := by
    have := p.2.1.isLt; simp [M0] at this; unfold x; omega
  have hyp : y p + 1 < N + 2 := by
    have := p.2.2.isLt; unfold y; omega
  rw [Finset.sum_eq_single ⟨x p + 1, hxp⟩]
  · rw [Finset.sum_eq_single ⟨y p + 1, hyp⟩]
    · by_cases hpa : p.1.val = a0 <;> by_cases hqa : q.1.val = a0 <;>
      by_cases hx : x p = x q <;> by_cases hy : y p = y q <;>
      simp [hpa, hqa, hx, hy] <;> try omega
    · intro ky _ hky
      have : (y p : ℤ) - ky.val + 1 ≠ 0 := fun heq => hky (Fin.ext (show ky.val = y p + 1 by omega))
      simp [this]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro kx _ hkx
    refine Finset.sum_eq_zero fun ky _ => ?_
    have : (x p : ℤ) - kx.val + 1 ≠ 0 := fun heq => hkx (Fin.ext (show kx.val = x p + 1 by omega))
    simp [this]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma sum_bond_channel (N : ℕ) (p q : M0.Site N) (a0 : ℕ) :
    ∑ kx : Fin (N + 2), ∑ ky : Fin (N + 2),
      star (if p.1.val = a0 ∧ (y p : ℤ) - ky.val + 1 = 0 then
              if (x p : ℤ) - kx.val + 1 = 0 then (1 / 4 : ℂ)
              else if (x p : ℤ) - kx.val + 1 = 1 then (-1 / 4 : ℂ) else 0
            else 0) *
      (if q.1.val = a0 ∧ (y q : ℤ) - ky.val + 1 = 0 then
         if (x q : ℤ) - kx.val + 1 = 0 then (1 / 4 : ℂ)
         else if (x q : ℤ) - kx.val + 1 = 1 then (-1 / 4 : ℂ) else 0
       else 0) =
    if p.1.val = a0 ∧ q.1.val = a0 ∧ y p = y q then
      if x p = x q then (1 / 8 : ℂ)
      else if x p + 1 = x q ∨ x q + 1 = x p then (-1 / 16 : ℂ)
      else 0
    else 0 := by
  have hxp0 : x p < N + 2 := by
    have := p.2.1.isLt; simp [M0] at this; unfold x; omega
  have hxp1 : x p + 1 < N + 2 := by
    have := p.2.1.isLt; simp [M0] at this; unfold x; omega
  have hyp : y p + 1 < N + 2 := by
    have := p.2.2.isLt; unfold y; omega
  have hky_collapse : ∀ kx : Fin (N + 2),
      ∑ ky : Fin (N + 2),
        star (if p.1.val = a0 ∧ (y p : ℤ) - ky.val + 1 = 0 then
                if (x p : ℤ) - kx.val + 1 = 0 then (1 / 4 : ℂ)
                else if (x p : ℤ) - kx.val + 1 = 1 then (-1 / 4 : ℂ) else 0
              else 0) *
        (if q.1.val = a0 ∧ (y q : ℤ) - ky.val + 1 = 0 then
           if (x q : ℤ) - kx.val + 1 = 0 then (1 / 4 : ℂ)
           else if (x q : ℤ) - kx.val + 1 = 1 then (-1 / 4 : ℂ) else 0
         else 0) =
      if p.1.val = a0 ∧ q.1.val = a0 ∧ y p = y q then
        star (if (x p : ℤ) - kx.val + 1 = 0 then (1 / 4 : ℂ)
              else if (x p : ℤ) - kx.val + 1 = 1 then (-1 / 4 : ℂ) else 0) *
        (if (x q : ℤ) - kx.val + 1 = 0 then (1 / 4 : ℂ)
         else if (x q : ℤ) - kx.val + 1 = 1 then (-1 / 4 : ℂ) else 0)
      else 0 := fun kx => by
    rw [Finset.sum_eq_single ⟨y p + 1, hyp⟩]
    · by_cases hpa : p.1.val = a0 <;> by_cases hqa : q.1.val = a0 <;> by_cases hy : y p = y q <;>
      simp [hpa, hqa, hy] <;> try omega
    · intro ky _ hky
      have : (y p : ℤ) - ky.val + 1 ≠ 0 := fun heq => hky (Fin.ext (show ky.val = y p + 1 by omega))
      simp [this]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  simp_rw [hky_collapse]
  by_cases hcond : p.1.val = a0 ∧ q.1.val = a0 ∧ y p = y q
  · simp only [hcond, and_self, ↓reduceIte]
    have hkx_split : ∀ kx : Fin (N + 2),
        kx ≠ ⟨x p + 1, hxp1⟩ → kx ≠ ⟨x p, hxp0⟩ →
        star (if (x p : ℤ) - kx.val + 1 = 0 then (1 / 4 : ℂ)
              else if (x p : ℤ) - kx.val + 1 = 1 then (-1 / 4 : ℂ) else 0) *
        (if (x q : ℤ) - kx.val + 1 = 0 then (1 / 4 : ℂ)
         else if (x q : ℤ) - kx.val + 1 = 1 then (-1 / 4 : ℂ) else 0) = 0 := fun kx h1 h2 => by
      have hn1 : (x p : ℤ) - kx.val + 1 ≠ 0 := fun heq => h1 (Fin.ext (show kx.val = x p + 1 by omega))
      have hn2 : (x p : ℤ) - kx.val + 1 ≠ 1 := fun heq => h2 (Fin.ext (show kx.val = x p by omega))
      simp [hn1, hn2]
    have hne : (⟨x p + 1, hxp1⟩ : Fin (N + 2)) ≠ ⟨x p, hxp0⟩ := fun h => by
      have : x p + 1 = x p := congrArg Fin.val h
      omega
    have hsum2 : ∑ kx : Fin (N + 2),
        star (if (x p : ℤ) - kx.val + 1 = 0 then (1 / 4 : ℂ)
              else if (x p : ℤ) - kx.val + 1 = 1 then (-1 / 4 : ℂ) else 0) *
        (if (x q : ℤ) - kx.val + 1 = 0 then (1 / 4 : ℂ)
         else if (x q : ℤ) - kx.val + 1 = 1 then (-1 / 4 : ℂ) else 0) =
      (star (1 / 4 : ℂ) * (if (x q : ℤ) - (x p + 1 : ℕ) + 1 = 0 then (1 / 4 : ℂ)
                           else if (x q : ℤ) - (x p + 1 : ℕ) + 1 = 1 then (-1 / 4 : ℂ) else 0)) +
      (star (-1 / 4 : ℂ) * (if (x q : ℤ) - (x p : ℕ) + 1 = 0 then (1 / 4 : ℂ)
                            else if (x q : ℤ) - (x p : ℕ) + 1 = 1 then (-1 / 4 : ℂ) else 0)) := by
      rw [← Finset.sum_subset (s₁ := {⟨x p + 1, hxp1⟩, ⟨x p, hxp0⟩}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]; simp
      · intro kx _ hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        exact hkx_split kx hmem.1 hmem.2
    rw [hsum2]
    have eval_terms :
        (if (x q : ℤ) - (x p + 1 : ℕ) + 1 = 0 then (1 / 4 : ℂ)
         else if (x q : ℤ) - (x p + 1 : ℕ) + 1 = 1 then (-1 / 4 : ℂ) else 0) =
        (if x p = x q then (1 / 4 : ℂ) else if x p + 1 = x q then (-1 / 4 : ℂ) else 0) ∧
        (if (x q : ℤ) - (x p : ℕ) + 1 = 0 then (1 / 4 : ℂ)
         else if (x q : ℤ) - (x p : ℕ) + 1 = 1 then (-1 / 4 : ℂ) else 0) =
        (if x q + 1 = x p then (1 / 4 : ℂ) else if x p = x q then (-1 / 4 : ℂ) else 0) := by
      constructor
      · by_cases h1 : x p = x q
        · have hz : (x q : ℤ) - (x p + 1 : ℕ) + 1 = 0 := by omega
          rw [if_pos hz, if_pos h1]
        · by_cases h2 : x p + 1 = x q
          · have hz0 : (x q : ℤ) - (x p + 1 : ℕ) + 1 ≠ 0 := by omega
            have hz1 : (x q : ℤ) - (x p + 1 : ℕ) + 1 = 1 := by omega
            rw [if_neg hz0, if_pos hz1, if_neg h1, if_pos h2]
          · have hz0 : (x q : ℤ) - (x p + 1 : ℕ) + 1 ≠ 0 := by omega
            have hz1 : (x q : ℤ) - (x p + 1 : ℕ) + 1 ≠ 1 := by omega
            rw [if_neg hz0, if_neg hz1, if_neg h1, if_neg h2]
      · by_cases h1 : x q + 1 = x p
        · have hz : (x q : ℤ) - (x p : ℕ) + 1 = 0 := by omega
          rw [if_pos hz, if_pos h1]
        · by_cases h2 : x p = x q
          · have hz0 : (x q : ℤ) - (x p : ℕ) + 1 ≠ 0 := by omega
            have hz1 : (x q : ℤ) - (x p : ℕ) + 1 = 1 := by omega
            rw [if_neg hz0, if_pos hz1, if_neg h1, if_pos h2]
          · have hz0 : (x q : ℤ) - (x p : ℕ) + 1 ≠ 0 := by omega
            have hz1 : (x q : ℤ) - (x p : ℕ) + 1 ≠ 1 := by omega
            rw [if_neg hz0, if_neg hz1, if_neg h1, if_neg h2]
    rw [eval_terms.1, eval_terms.2]
    by_cases h0 : x p = x q
    · have h1 : ¬(x q + 1 = x p) := by omega
      simp only [h0, h1, ↓reduceIte]; norm_num
    · by_cases h1 : x p + 1 = x q
      · have h2 : ¬(x q + 1 = x p) := by omega
        have hor : x p + 1 = x q ∨ x q + 1 = x p := Or.inl h1
        simp only [h0, h1, h2, hor, ↓reduceIte]; norm_num
      · by_cases h2 : x q + 1 = x p
        · have hor : x p + 1 = x q ∨ x q + 1 = x p := Or.inr h2
          simp only [h0, h1, h2, hor, ↓reduceIte]; norm_num
        · have hnor : ¬(x p + 1 = x q ∨ x q + 1 = x p) := by tauto
          simp only [h0, h1, h2, hnor, ↓reduceIte]; norm_num
  · simp [hcond]

lemma M0_lossGram_eq (N : ℕ) (p q : M0.Site N) :
    M0.lossGram N p q =
      if p.1 = q.1 ∧ y p = y q then
        if x p = x q then (if p.1.val = 0 then (9 / 8 : ℂ) else (19 / 8 : ℂ))
        else if x p + 1 = x q ∨ x q + 1 = x p then (-1 / 16 : ℂ)
        else 0
      else 0 := by
  unfold Lattice.lossGram Lattice.lossAmplitude
  rw [Fintype.sum_prod_type]
  change ∑ ch : Fin 4, ∑ kxy : Fin (N + 2) × Fin (N + 2),
      star (M0.loss ch ((x p : ℤ) - kxy.1.val + 1, (y p : ℤ) - kxy.2.val + 1) p.1) *
      M0.loss ch ((x q : ℤ) - kxy.1.val + 1, (y q : ℤ) - kxy.2.val + 1) q.1 = _
  rw [Fin.sum_univ_four]
  simp_rw [Fintype.sum_prod_type]
  have h0 : ∑ kx : Fin (N + 2), ∑ ky : Fin (N + 2),
      star (M0.loss (0 : Fin 4) ((x p : ℤ) - kx.val + 1, (y p : ℤ) - ky.val + 1) p.1) *
      M0.loss (0 : Fin 4) ((x q : ℤ) - kx.val + 1, (y q : ℤ) - ky.val + 1) q.1 =
      if p.1.val = 0 ∧ q.1.val = 0 ∧ x p = x q ∧ y p = y q then (1 : ℂ) else 0 := by
    have h := sum_site_channel N p q 1 0
    have hstar : star (1 : ℂ) * 1 = 1 := by norm_num
    rw [hstar] at h; exact h
  have h1 : ∑ kx : Fin (N + 2), ∑ ky : Fin (N + 2),
      star (M0.loss (1 : Fin 4) ((x p : ℤ) - kx.val + 1, (y p : ℤ) - ky.val + 1) p.1) *
      M0.loss (1 : Fin 4) ((x q : ℤ) - kx.val + 1, (y q : ℤ) - ky.val + 1) q.1 =
      if p.1.val = 1 ∧ q.1.val = 1 ∧ x p = x q ∧ y p = y q then (9 / 4 : ℂ) else 0 := by
    have h := sum_site_channel N p q (3 / 2 : ℂ) 1
    have hstar : star (3 / 2 : ℂ) * (3 / 2 : ℂ) = 9 / 4 := by norm_num
    rw [hstar] at h; exact h
  have h2 : ∑ kx : Fin (N + 2), ∑ ky : Fin (N + 2),
      star (M0.loss (2 : Fin 4) ((x p : ℤ) - kx.val + 1, (y p : ℤ) - ky.val + 1) p.1) *
      M0.loss (2 : Fin 4) ((x q : ℤ) - kx.val + 1, (y q : ℤ) - ky.val + 1) q.1 =
      if p.1.val = 0 ∧ q.1.val = 0 ∧ y p = y q then
        if x p = x q then (1 / 8 : ℂ)
        else if x p + 1 = x q ∨ x q + 1 = x p then (-1 / 16 : ℂ)
        else 0
      else 0 := sum_bond_channel N p q 0
  have h3 : ∑ kx : Fin (N + 2), ∑ ky : Fin (N + 2),
      star (M0.loss (3 : Fin 4) ((x p : ℤ) - kx.val + 1, (y p : ℤ) - ky.val + 1) p.1) *
      M0.loss (3 : Fin 4) ((x q : ℤ) - kx.val + 1, (y q : ℤ) - ky.val + 1) q.1 =
      if p.1.val = 1 ∧ q.1.val = 1 ∧ y p = y q then
        if x p = x q then (1 / 8 : ℂ)
        else if x p + 1 = x q ∨ x q + 1 = x p then (-1 / 16 : ℂ)
        else 0
      else 0 := sum_bond_channel N p q 1
  rw [h0, h1, h2, h3]
  have hp2 : p.1.val = 0 ∨ p.1.val = 1 := by have := p.1.isLt; simp [M0] at this; omega
  have hq2 : q.1.val = 0 ∨ q.1.val = 1 := by have := q.1.isLt; simp [M0] at this; omega
  rcases hp2 with hp0 | hp1 <;> rcases hq2 with hq0 | hq1
  · have ha : p.1 = q.1 := Fin.ext (by omega)
    by_cases hy : y p = y q <;> by_cases hx : x p = x q <;> simp [hp0, hq0, ha, hy, hx] <;> norm_num
  · have ha : p.1 ≠ q.1 := fun h => by have := congrArg Fin.val h; omega
    simp [hp0, hq1, ha]
  · have ha : p.1 ≠ q.1 := fun h => by have := congrArg Fin.val h; omega
    simp [hp1, hq0, ha]
  · have ha : p.1 = q.1 := Fin.ext (by omega)
    by_cases hy : y p = y q <;> by_cases hx : x p = x q <;> simp [hp1, hq1, ha, hy, hx] <;> norm_num

private lemma M0_hopping_apply (d : ℤ × ℤ) (a b : Fin M0.orbitals) :
    M0.hopping d a b =
      if d = (-1, 0) ∧ a = b then (3 / 160 : ℂ) * Complex.I
      else if d = (1, 0) ∧ a = b then (-3 / 160 : ℂ) * Complex.I
      else if d = (0, 0) ∧ a ≠ b then 1
      else if d = (0, 1) ∧ a.val = 0 ∧ b.val = 1 then 2
      else if d = (0, -1) ∧ a.val = 1 ∧ b.val = 0 then 2
      else 0 := rfl

lemma M0_drift_eq (N : ℕ) (p q : M0.Site N) :
    M0.drift N p q =
      if p.1 = q.1 ∧ y p = y q then
        if x p = x q then (if p.1.val = 0 then (-9 / 16 : ℂ) else (-19 / 16 : ℂ))
        else if x p + 1 = x q then (1 / 20 : ℂ)
        else if x q + 1 = x p then (1 / 80 : ℂ)
        else 0
      else if x p = x q then
        if p.1 ≠ q.1 ∧ y p = y q then -Complex.I
        else if p.1.val = 0 ∧ q.1.val = 1 ∧ y p = y q + 1 then -2 * Complex.I
        else if p.1.val = 1 ∧ q.1.val = 0 ∧ y q = y p + 1 then -2 * Complex.I
        else 0
      else 0 := by
  have hdr : M0.drift N p q = (-Complex.I) * M0.oneParticleHamiltonian N p q - (1 / 2 : ℂ) * M0.lossGram N p q := by
    simp [Lattice.drift]
  rw [hdr, M0_lossGram_eq]
  unfold Lattice.oneParticleHamiltonian
  rw [M0_hopping_apply]
  have hp2 : p.1.val = 0 ∨ p.1.val = 1 := by have := p.1.isLt; simp [M0] at this; omega
  have hq2 : q.1.val = 0 ∨ q.1.val = 1 := by have := q.1.isLt; simp [M0] at this; omega
  rcases hp2 with hp0 | hp1 <;> rcases hq2 with hq0 | hq1
  · have ha : p.1 = q.1 := Fin.ext (by omega)
    by_cases hy : y p = y q
    · by_cases hx : x p = x q
      · have h1 : (x p : ℤ) - x q ≠ -1 := by omega
        have h2 : (x p : ℤ) - x q ≠ 1 := by omega
        simp [hp0, hq0, ha, hy, hx, h1, h2]; norm_num
      · by_cases hx1 : x p + 1 = x q
        · have h1 : (x p : ℤ) - x q = -1 := by omega
          have h2 : (y p : ℤ) - y q = 0 := by omega
          have h12 : ¬(x q + 1 = x p) := by omega
          simp [hp0, hq0, ha, hy, hx, hx1, h1, h2, h12]; ring_nf; simp [Complex.I_sq]; norm_num
        · by_cases hx2 : x q + 1 = x p
          · have h1 : (x p : ℤ) - x q = 1 := by omega
            have h1' : (x p : ℤ) - x q ≠ -1 := by omega
            have h2 : (y p : ℤ) - y q = 0 := by omega
            simp [hp0, hq0, ha, hy, hx, hx1, hx2, h1, h1', h2]; ring_nf; simp [Complex.I_sq]; norm_num
          · have h1 : (x p : ℤ) - x q ≠ -1 := by omega
            have h2 : (x p : ℤ) - x q ≠ 1 := by omega
            simp [hp0, hq0, ha, hy, hx, hx1, hx2, h1, h2]
    · have h2 : (y p : ℤ) - y q ≠ 0 := by omega
      simp [hp0, hq0, ha, hy, h2]
  · have ha : p.1 ≠ q.1 := fun h => by have := congrArg Fin.val h; omega
    by_cases hx : x p = x q
    · by_cases hy0 : y p = y q
      · have h1 : (x p : ℤ) - x q = 0 := by omega
        have h2 : (y p : ℤ) - y q = 0 := by omega
        simp [hp0, hq1, ha, hx, hy0, h1, h2]
      · by_cases hy1 : y p = y q + 1
        · have h1 : (x p : ℤ) - x q = 0 := by omega
          have h2 : (y p : ℤ) - y q = 1 := by omega
          have h2' : (y p : ℤ) - y q ≠ 0 := by omega
          simp [hp0, hq1, ha, hx, hy0, hy1, h1, h2, h2']; ring
        · have h2 : (y p : ℤ) - y q ≠ 0 := by omega
          have h3 : (y p : ℤ) - y q ≠ 1 := by omega
          simp [hp0, hq1, ha, hx, hy0, hy1, h2, h3]
    · have h1 : (x p : ℤ) - x q ≠ 0 := by omega
      simp [hp0, hq1, ha, hx, h1]
  · have ha : p.1 ≠ q.1 := fun h => by have := congrArg Fin.val h; omega
    by_cases hx : x p = x q
    · by_cases hy0 : y p = y q
      · have h1 : (x p : ℤ) - x q = 0 := by omega
        have h2 : (y p : ℤ) - y q = 0 := by omega
        simp [hp1, hq0, ha, hx, hy0, h1, h2]
      · by_cases hy1 : y q = y p + 1
        · have h1 : (x p : ℤ) - x q = 0 := by omega
          have h2 : (y p : ℤ) - y q = -1 := by omega
          have h2' : (y p : ℤ) - y q ≠ 0 := by omega
          simp [hp1, hq0, ha, hx, hy0, hy1, h1, h2, h2']; ring
        · have h2 : (y p : ℤ) - y q ≠ 0 := by omega
          have h3 : (y p : ℤ) - y q ≠ -1 := by omega
          simp [hp1, hq0, ha, hx, hy0, hy1, h2, h3]
    · have h1 : (x p : ℤ) - x q ≠ 0 := by omega
      simp [hp1, hq0, ha, hx, h1]
  · have ha : p.1 = q.1 := Fin.ext (by omega)
    by_cases hy : y p = y q
    · by_cases hx : x p = x q
      · have h1 : (x p : ℤ) - x q ≠ -1 := by omega
        have h2 : (x p : ℤ) - x q ≠ 1 := by omega
        simp [hp1, hq1, ha, hy, hx, h1, h2]; norm_num
      · by_cases hx1 : x p + 1 = x q
        · have h1 : (x p : ℤ) - x q = -1 := by omega
          have h2 : (y p : ℤ) - y q = 0 := by omega
          have h12 : ¬(x q + 1 = x p) := by omega
          simp [hp1, hq1, ha, hy, hx, hx1, h1, h2, h12]; ring_nf; simp [Complex.I_sq]; norm_num
        · by_cases hx2 : x q + 1 = x p
          · have h1 : (x p : ℤ) - x q = 1 := by omega
            have h1' : (x p : ℤ) - x q ≠ -1 := by omega
            have h2 : (y p : ℤ) - y q = 0 := by omega
            simp [hp1, hq1, ha, hy, hx, hx1, hx2, h1, h1', h2]; ring_nf; simp [Complex.I_sq]; norm_num
          · have h1 : (x p : ℤ) - x q ≠ -1 := by omega
            have h2 : (x p : ℤ) - x q ≠ 1 := by omega
            simp [hp1, hq1, ha, hy, hx, hx1, hx2, h1, h2]
    · have h2 : (y p : ℤ) - y q ≠ 0 := by omega
      simp [hp1, hq1, ha, hy, h2]

end

end Proof
end PC002620

-- =========================================================================
-- Module: Part2b.lean
-- =========================================================================

namespace PC002620
namespace Proof

open Filter Topology
open scoped BigOperators
open PC002620.Lattice

noncomputable section

lemma M0_reciprocalDrift_isSymm (N : ℕ) : (M0.reciprocalDrift N (1 / 2) 1).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, Lattice.reciprocalDrift, Lattice.gauge, one_pow, mul_one,
             M0_drift_eq]
  have hpow_ne : ∀ n : ℕ, (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) ≠ 0 := fun n => by
    exact_mod_cast (pow_ne_zero n (by norm_num : (1 / 2 : ℝ) ≠ 0))
  by_cases h1 : p.1 = q.1 ∧ y p = y q
  · rcases h1 with ⟨ha, hy⟩
    have h1a : p.1 = q.1 ∧ y p = y q := ⟨ha, hy⟩
    have h1' : q.1 = p.1 ∧ y q = y p := ⟨ha.symm, hy.symm⟩
    rw [if_pos h1', if_pos h1a]
    by_cases hx : x p = x q
    · rw [if_pos hx.symm, if_pos hx, hx, ha]
    · by_cases hx1 : x p + 1 = x q
      · have hx' : x q ≠ x p := Ne.symm hx
        have hx1' : ¬(x q + 1 = x p) := by omega
        rw [if_neg hx', if_neg hx1', if_pos hx1, if_neg hx, if_pos hx1]
        rw [← hx1]
        have hstep : (((1 / 2 : ℝ) ^ (x p + 1) : ℝ) : ℂ) = (((1 / 2 : ℝ) ^ x p : ℝ) : ℂ) * (1 / 2 : ℂ) := by
          push_cast [pow_succ]; ring
        rw [hstep]
        have hne := hpow_ne (x p)
        field_simp [hne]; norm_num
      · by_cases hx2 : x q + 1 = x p
        · have hx' : x q ≠ x p := Ne.symm hx
          rw [if_neg hx', if_pos hx2, if_neg hx, if_neg hx1, if_pos hx2]
          rw [← hx2]
          have hstep : (((1 / 2 : ℝ) ^ (x q + 1) : ℝ) : ℂ) = (((1 / 2 : ℝ) ^ x q : ℝ) : ℂ) * (1 / 2 : ℂ) := by
            push_cast [pow_succ]; ring
          rw [hstep]
          have hne := hpow_ne (x q)
          field_simp [hne]; norm_num
        · have hx' : x q ≠ x p := Ne.symm hx
          rw [if_neg hx', if_neg hx2, if_neg hx1, if_neg hx, if_neg hx1, if_neg hx2]
          simp
  · have h1' : ¬(q.1 = p.1 ∧ y q = y p) := fun ⟨ha, hy⟩ => h1 ⟨ha.symm, hy.symm⟩
    rw [if_neg h1, if_neg h1']
    by_cases hx : x p = x q
    · rw [if_pos hx, if_pos hx.symm, hx]
      have hne := hpow_ne (x q)
      have hcancel : ∀ z : ℂ, ((((1 / 2 : ℝ) ^ x q : ℝ) : ℂ))⁻¹ * z * (((1 / 2 : ℝ) ^ x q : ℝ) : ℂ) = z := fun z => by
        field_simp [hne]
      rw [hcancel, hcancel]
      by_cases ha : p.1 ≠ q.1 ∧ y p = y q
      · have ha' : q.1 ≠ p.1 ∧ y q = y p := ⟨ha.1.symm, ha.2.symm⟩
        rw [if_pos ha, if_pos ha']
      · have ha' : ¬(q.1 ≠ p.1 ∧ y q = y p) := fun ⟨a1, a2⟩ => ha ⟨a1.symm, a2.symm⟩
        rw [if_neg ha, if_neg ha']
        by_cases hb : p.1.val = 0 ∧ q.1.val = 1 ∧ y p = y q + 1
        · have hnot : ¬(q.1.val = 0 ∧ p.1.val = 1 ∧ y q = y p + 1) := by omega
          have hyes : q.1.val = 1 ∧ p.1.val = 0 ∧ y p = y q + 1 := ⟨hb.2.1, hb.1, hb.2.2⟩
          rw [if_pos hb, if_neg hnot, if_pos hyes]
        · by_cases hc : p.1.val = 1 ∧ q.1.val = 0 ∧ y q = y p + 1
          · have hyes : q.1.val = 0 ∧ p.1.val = 1 ∧ y q = y p + 1 := ⟨hc.2.1, hc.1, hc.2.2⟩
            rw [if_neg hb, if_pos hc, if_pos hyes]
          · have hnb : ¬(q.1.val = 0 ∧ p.1.val = 1 ∧ y q = y p + 1) := fun h => hc ⟨h.2.1, h.1, h.2.2⟩
            have hnc : ¬(q.1.val = 1 ∧ p.1.val = 0 ∧ y p = y q + 1) := fun h => hb ⟨h.2.1, h.1, h.2.2⟩
            rw [if_neg hb, if_neg hc, if_neg hnb, if_neg hnc]
    · rw [if_neg hx, if_neg (Ne.symm hx)]
      simp

def siteA (N : ℕ) (ix iy : Fin N) : M0.Site N := ⟨⟨0, by decide⟩, ix, iy⟩
def siteB (N : ℕ) (ix : Fin N) (iy : Fin (N - 1)) : M0.Site N := ⟨⟨1, by decide⟩, ix, iy⟩

lemma M0_connectedNonreciprocal (N : ℕ) (hN : 2 ≤ N) : M0.ConnectedNonreciprocal N := by
  set R : M0.Site N → M0.Site N → Prop := fun i j => M0.drift N i j ≠ 0
  have hA_step : ∀ (ix : Fin N) (k : ℕ) (hk : k + 1 < N),
      R (siteA N ix ⟨k, by omega⟩) (siteB N ix ⟨k, by omega⟩) ∧
      R (siteB N ix ⟨k, by omega⟩) (siteA N ix ⟨k, by omega⟩) ∧
      R (siteB N ix ⟨k, by omega⟩) (siteA N ix ⟨k + 1, hk⟩) ∧
      R (siteA N ix ⟨k + 1, hk⟩) (siteB N ix ⟨k, by omega⟩) := by
    intro ix k hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [R, M0_drift_eq, siteA, siteB, x, y]
    · simp [R, M0_drift_eq, siteA, siteB, x, y]
    · simp [R, M0_drift_eq, siteA, siteB, x, y]
    · simp [R, M0_drift_eq, siteA, siteB, x, y]
  have hX_step : ∀ (k : ℕ) (hk : k + 1 < N) (iy : Fin N),
      R (siteA N ⟨k, by omega⟩ iy) (siteA N ⟨k + 1, hk⟩ iy) ∧
      R (siteA N ⟨k + 1, hk⟩ iy) (siteA N ⟨k, by omega⟩ iy) := by
    intro k hk iy
    refine ⟨?_, ?_⟩
    · simp [R, M0_drift_eq, siteA, x, y]
    · have hne2 : ¬(k + 1 + 1 = k) := by omega
      simp [R, M0_drift_eq, siteA, x, y, hne2]
  let s0 : M0.Site N := siteA N ⟨0, by omega⟩ ⟨0, by omega⟩
  have hAy_down : ∀ (ix : Fin N) (k : ℕ) (hk : k < N),
      Relation.ReflTransGen R (siteA N ix ⟨k, hk⟩) (siteA N ix ⟨0, by omega⟩) := by
    intro ix k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm
      have hstep := hA_step ix m hm
      exact Relation.ReflTransGen.head hstep.2.2.2 (Relation.ReflTransGen.head hstep.2.1 (ih (by omega)))
  have hAy_up : ∀ (ix : Fin N) (k : ℕ) (hk : k < N),
      Relation.ReflTransGen R (siteA N ix ⟨0, by omega⟩) (siteA N ix ⟨k, hk⟩) := by
    intro ix k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm
      have hstep := hA_step ix m hm
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (ih (by omega)) hstep.1) hstep.2.2.1
  have hAx_left : ∀ (k : ℕ) (hk : k < N),
      Relation.ReflTransGen R (siteA N ⟨k, hk⟩ ⟨0, by omega⟩) s0 := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm
      exact Relation.ReflTransGen.head (hX_step m hm ⟨0, by omega⟩).2 (ih (by omega))
  have hAx_right : ∀ (k : ℕ) (hk : k < N),
      Relation.ReflTransGen R s0 (siteA N ⟨k, hk⟩ ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm
      exact Relation.ReflTransGen.tail (ih (by omega)) (hX_step m hm ⟨0, by omega⟩).1
  have hto : ∀ p : M0.Site N, Relation.ReflTransGen R p s0 := by
    rintro ⟨a, ix, iy⟩
    have ha : a = ⟨0, by decide⟩ ∨ a = ⟨1, by decide⟩ := by
      have hlt : a.val < 2 := a.isLt
      by_cases h0 : a.val = 0
      · left; exact Fin.ext h0
      · right; exact Fin.ext (show a.val = 1 by omega)
    rcases ha with rfl | rfl
    · have hp : (⟨⟨0, by decide⟩, ix, iy⟩ : M0.Site N) = siteA N ix iy := rfl
      rw [hp]
      have h1 := hAy_down ix iy.val iy.isLt
      have h2 := hAx_left ix.val ix.isLt
      have hix : (⟨ix.val, ix.isLt⟩ : Fin N) = ix := Fin.eta ix _
      have hiy : (⟨iy.val, iy.isLt⟩ : Fin N) = iy := Fin.eta iy _
      rw [hiy] at h1; rw [hix] at h2
      exact Relation.ReflTransGen.trans h1 h2
    · have hp : (⟨⟨1, by decide⟩, ix, iy⟩ : M0.Site N) = siteB N ix iy := rfl
      rw [hp]
      have hiy_lt : iy.val < N - 1 := iy.isLt
      have hstep := (hA_step ix iy.val (by omega)).2.1
      have hiy : (⟨iy.val, hiy_lt⟩ : Fin (N - 1)) = iy := Fin.eta iy _
      rw [hiy] at hstep
      have h1 := hAy_down ix iy.val (by omega)
      have h2 := hAx_left ix.val ix.isLt
      have hix : (⟨ix.val, ix.isLt⟩ : Fin N) = ix := Fin.eta ix _
      rw [hix] at h2
      exact Relation.ReflTransGen.head hstep (Relation.ReflTransGen.trans h1 h2)
  have hfrom : ∀ q : M0.Site N, Relation.ReflTransGen R s0 q := by
    rintro ⟨a, ix, iy⟩
    have ha : a = ⟨0, by decide⟩ ∨ a = ⟨1, by decide⟩ := by
      have hlt : a.val < 2 := a.isLt
      by_cases h0 : a.val = 0
      · left; exact Fin.ext h0
      · right; exact Fin.ext (show a.val = 1 by omega)
    rcases ha with rfl | rfl
    · have hq : (⟨⟨0, by decide⟩, ix, iy⟩ : M0.Site N) = siteA N ix iy := rfl
      rw [hq]
      have h1 := hAx_right ix.val ix.isLt
      have h2 := hAy_up ix iy.val iy.isLt
      have hix : (⟨ix.val, ix.isLt⟩ : Fin N) = ix := Fin.eta ix _
      have hiy : (⟨iy.val, iy.isLt⟩ : Fin N) = iy := Fin.eta iy _
      rw [hix] at h1; rw [hiy] at h2
      exact Relation.ReflTransGen.trans h1 h2
    · have hq : (⟨⟨1, by decide⟩, ix, iy⟩ : M0.Site N) = siteB N ix iy := rfl
      rw [hq]
      have hiy_lt : iy.val < N - 1 := iy.isLt
      have hstep := (hA_step ix iy.val (by omega)).1
      have hiy : (⟨iy.val, hiy_lt⟩ : Fin (N - 1)) = iy := Fin.eta iy _
      rw [hiy] at hstep
      have h1 := hAx_right ix.val ix.isLt
      have h2 := hAy_up ix iy.val (by omega)
      have hix : (⟨ix.val, ix.isLt⟩ : Fin N) = ix := Fin.eta ix _
      rw [hix] at h1
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.trans h1 h2) hstep
  refine ⟨fun p q => Relation.ReflTransGen.trans (hto p) (hfrom q), ?_, ?_⟩
  · refine ⟨siteA N ⟨0, by omega⟩ ⟨0, by omega⟩, siteA N ⟨1, by omega⟩ ⟨0, by omega⟩, rfl, rfl, ?_⟩
    simp only [M0_drift_eq, siteA, x, y]
    norm_num [Complex.normSq_apply]
  · refine ⟨siteB N ⟨0, by omega⟩ ⟨0, by omega⟩, siteA N ⟨0, by omega⟩ ⟨1, by omega⟩, rfl, rfl, ?_⟩
    simp [M0_drift_eq, siteA, siteB, x, y]

end

end Proof
end PC002620

-- =========================================================================
-- Module: Part3a.lean
-- =========================================================================

namespace PC002620
namespace Proof

open Filter Topology
open scoped BigOperators
open PC002620.Lattice

noncomputable section

def ZN (N : ℕ) : ℝ := ∑ y : Fin N, (1 / 4 : ℝ) ^ y.val

lemma one_le_ZN (N : ℕ) (hN : 2 ≤ N) : 1 ≤ ZN N := by
  unfold ZN
  have h0 : (⟨0, by omega⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
  have hnonneg : ∀ y ∈ (Finset.univ : Finset (Fin N)), (0 : ℝ) ≤ (1 / 4 : ℝ) ^ y.val := fun y _ => by positivity
  calc (1 : ℝ) = (1 / 4 : ℝ) ^ (⟨0, by omega⟩ : Fin N).val := by simp
    _ ≤ ∑ y : Fin N, (1 / 4 : ℝ) ^ y.val := Finset.single_le_sum hnonneg h0

lemma ZN_pos (N : ℕ) (hN : 2 ≤ N) : 0 < ZN N := by linarith [one_le_ZN N hN]

def v0 (N : ℕ) (y : Fin N) : ℝ := (-1 / 2 : ℝ) ^ y.val / Real.sqrt (ZN N)

lemma v0_norm_sq (N : ℕ) (hN : 2 ≤ N) : ∑ y : Fin N, v0 N y * v0 N y = 1 := by
  have hZ : 0 < ZN N := ZN_pos N hN
  have hsq : Real.sqrt (ZN N) * Real.sqrt (ZN N) = ZN N := Real.mul_self_sqrt (le_of_lt hZ)
  have hterm : ∀ y : Fin N, v0 N y * v0 N y = (1 / 4 : ℝ) ^ y.val / ZN N := fun y => by
    unfold v0
    rw [div_mul_div_comm, hsq, ← mul_pow]
    congr 1; norm_num
  simp_rw [hterm, ← Finset.sum_div]
  exact div_self (ne_of_gt hZ)

def bVec (N : ℕ) (l y : Fin (N - 1)) : ℝ := sineBasis (N - 1) y l

lemma bVec_ortho (N : ℕ) (l₁ l₂ : Fin (N - 1)) :
    ∑ y : Fin (N - 1), bVec N l₁ y * bVec N l₂ y = if l₁ = l₂ then 1 else 0 :=
  sineBasis_ortho (N - 1) l₁ l₂

def sVal (N : ℕ) (l : Fin (N - 1)) : ℝ :=
  Real.sqrt (5 + 4 * Real.cos (((l.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)))

lemma sVal_sq (N : ℕ) (hN : 2 ≤ N) (l : Fin (N - 1)) :
    (sVal N l) ^ 2 = 5 + 4 * Real.cos (((l.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
  unfold sVal
  exact Real.sq_sqrt (by linarith [Real.neg_one_le_cos (((l.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ))])

lemma one_lt_sVal (N : ℕ) (hN : 2 ≤ N) (l : Fin (N - 1)) : 1 < sVal N l := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpos : 0 < ((l.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) := by positivity
  have hlt : ((l.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have hl : ((l.val + 1 : ℕ) : ℝ) < (N : ℝ) := by
      have := l.isLt; exact_mod_cast (show l.val + 1 < N by omega)
    nlinarith [Real.pi_pos]
  have hcos : -1 < Real.cos (((l.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
    have h2 := Real.strictAntiOn_cos ⟨le_of_lt hpos, le_of_lt hlt⟩
      (Set.right_mem_Icc.mpr (le_of_lt Real.pi_pos)) hlt
    rw [Real.cos_pi] at h2
    exact h2
  have harg : 1 < 5 + 4 * Real.cos (((l.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by linarith
  calc (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ < Real.sqrt (5 + 4 * Real.cos (((l.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ))) :=
        Real.sqrt_lt_sqrt (by norm_num) harg

lemma sVal_pos (N : ℕ) (hN : 2 ≤ N) (l : Fin (N - 1)) : 0 < sVal N l := by
  linarith [one_lt_sVal N hN l]

def aVec (N : ℕ) (l : Fin (N - 1)) (y : Fin N) : ℝ :=
  ((if h : y.val < N - 1 then bVec N l ⟨y.val, h⟩ else 0) +
   (if h : 0 < y.val then 2 * bVec N l ⟨y.val - 1, by omega⟩ else 0)) / sVal N l

lemma T_transpose_aVec (N : ℕ) (hN : 2 ≤ N) (l : Fin (N - 1)) (y : Fin (N - 1)) :
    aVec N l ⟨y.val, by omega⟩ + 2 * aVec N l ⟨y.val + 1, by omega⟩ = sVal N l * bVec N l y := by
  have hspos : 0 < sVal N l := sVal_pos N hN l
  have hsne : sVal N l ≠ 0 := ne_of_gt hspos
  have h1 : aVec N l ⟨y.val, by omega⟩ =
      (bVec N l y + (if h : 0 < y.val then 2 * bVec N l ⟨y.val - 1, by omega⟩ else 0)) / sVal N l := by
    unfold aVec
    have hy : y.val < N - 1 := y.isLt
    simp only [hy, ↓reduceDIte]
  have h2 : aVec N l ⟨y.val + 1, by omega⟩ =
      ((if h : y.val + 1 < N - 1 then bVec N l ⟨y.val + 1, h⟩ else 0) + 2 * bVec N l y) / sVal N l := by
    unfold aVec
    have h0 : 0 < y.val + 1 := by omega
    simp only [h0, ↓reduceDIte, Nat.add_sub_cancel]
  rw [h1, h2]
  have hpath := sineBasis_path_eigen (N - 1) y l
  have hN1 : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
    have : N - 1 + 1 = N := by omega
    exact_mod_cast this
  rw [hN1] at hpath
  have hsum_eq :
      ∑ j : Fin (N - 1), (if y.val + 1 = j.val ∨ j.val + 1 = y.val then (1 : ℝ) else 0) * sineBasis (N - 1) j l =
      (if h : y.val + 1 < N - 1 then bVec N l ⟨y.val + 1, h⟩ else 0) +
      (if h : 0 < y.val then bVec N l ⟨y.val - 1, by omega⟩ else 0) := by
    have hdec : ∀ j : Fin (N - 1),
        (if y.val + 1 = j.val ∨ j.val + 1 = y.val then (1 : ℝ) else 0) * sineBasis (N - 1) j l =
        (if y.val + 1 = j.val then bVec N l j else 0) +
        (if j.val + 1 = y.val then bVec N l j else 0) := fun j => by
      unfold bVec
      by_cases ha : y.val + 1 = j.val <;> by_cases hb : j.val + 1 = y.val <;> simp [ha, hb]
      omega
    simp_rw [hdec, Finset.sum_add_distrib]
    congr 1
    · by_cases h : y.val + 1 < N - 1
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨y.val + 1, h⟩]
        · simp
        · intro b _ hb
          have : y.val + 1 ≠ b.val := fun heq => hb (Fin.ext heq.symm)
          simp [this]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · simp only [h, ↓reduceDIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have : y.val + 1 ≠ b.val := by omega
        simp [this]
    · by_cases h : 0 < y.val
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨y.val - 1, by omega⟩]
        · have : y.val - 1 + 1 = y.val := by omega
          simp [this]
        · intro b _ hb
          have : b.val + 1 ≠ y.val := fun heq => hb (Fin.ext (show b.val = y.val - 1 by omega))
          simp [this]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · simp only [h, ↓reduceDIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have : b.val + 1 ≠ y.val := by omega
        simp [this]
  rw [hsum_eq] at hpath
  have hsq : (sVal N l) ^ 2 = 5 + 4 * Real.cos (((l.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) := sVal_sq N hN l
  have hnum : (bVec N l y + (if h : 0 < y.val then 2 * bVec N l ⟨y.val - 1, by omega⟩ else 0)) +
      2 * ((if h : y.val + 1 < N - 1 then bVec N l ⟨y.val + 1, h⟩ else 0) + 2 * bVec N l y) =
      (5 + 4 * Real.cos (((l.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ))) * bVec N l y := by
    have h2b : (if h : 0 < y.val then 2 * bVec N l ⟨y.val - 1, by omega⟩ else 0) =
        2 * (if h : 0 < y.val then bVec N l ⟨y.val - 1, by omega⟩ else 0) := by
      split_ifs <;> ring
    rw [h2b]
    unfold bVec at hpath ⊢
    linarith
  field_simp [hsne]
  rw [hsq]; linarith [hnum]

lemma T_transpose_v0 (N : ℕ) (y : Fin (N - 1)) :
    v0 N ⟨y.val, by omega⟩ + 2 * v0 N ⟨y.val + 1, by omega⟩ = 0 := by
  unfold v0
  rw [pow_succ]
  ring

lemma sum_fin_N_T_mul (N : ℕ) (hN : 2 ≤ N) (g : Fin (N - 1) → ℝ) (f : Fin N → ℝ) :
    ∑ y : Fin N, ((if h : y.val < N - 1 then g ⟨y.val, h⟩ else 0) +
                  (if h : 0 < y.val then 2 * g ⟨y.val - 1, by omega⟩ else 0)) * f y =
    ∑ j : Fin (N - 1), g j * (f ⟨j.val, by omega⟩ + 2 * f ⟨j.val + 1, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at g ⊢
  simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.castSucc = (⟨j.val, by omega⟩ : Fin (m + 1)) := rfl
    simp only [j.isLt, ↓reduceDIte, hj, Fin.eta]
  · rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.succ = (⟨j.val + 1, by omega⟩ : Fin (m + 1)) := rfl
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hj, Fin.eta]
    ring

lemma sum_aVec_v0 (N : ℕ) (hN : 2 ≤ N) (l : Fin (N - 1)) :
    ∑ y : Fin N, aVec N l y * v0 N y = 0 := by
  simp only [aVec, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [sum_fin_N_T_mul N hN (bVec N l) (v0 N)]
  simp [T_transpose_v0]

lemma sum_aVec_ortho (N : ℕ) (hN : 2 ≤ N) (l₁ l₂ : Fin (N - 1)) :
    ∑ y : Fin N, aVec N l₁ y * aVec N l₂ y = if l₁ = l₂ then 1 else 0 := by
  simp only [aVec, div_mul_eq_mul_div, ← Finset.sum_div]
  have h := sum_fin_N_T_mul N hN (bVec N l₁) (aVec N l₂)
  rw [show (∑ y : Fin N,
      ((if h : y.val < N - 1 then bVec N l₁ ⟨y.val, h⟩ else 0) +
       (if h : 0 < y.val then 2 * bVec N l₁ ⟨y.val - 1, by omega⟩ else 0)) *
      (((if h : y.val < N - 1 then bVec N l₂ ⟨y.val, h⟩ else 0) +
        (if h : 0 < y.val then 2 * bVec N l₂ ⟨y.val - 1, by omega⟩ else 0)) / sVal N l₂)) =
      ∑ y : Fin N,
      ((if h : y.val < N - 1 then bVec N l₁ ⟨y.val, h⟩ else 0) +
       (if h : 0 < y.val then 2 * bVec N l₁ ⟨y.val - 1, by omega⟩ else 0)) * aVec N l₂ y from rfl]
  rw [h]
  simp_rw [T_transpose_aVec N hN l₂]
  have hmul : ∑ j : Fin (N - 1), bVec N l₁ j * (sVal N l₂ * bVec N l₂ j) =
      sVal N l₂ * ∑ j : Fin (N - 1), bVec N l₁ j * bVec N l₂ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmul, bVec_ortho]
  split_ifs with heq
  · subst heq; rw [mul_one]; exact div_self (ne_of_gt (sVal_pos N hN l₁))
  · simp

-- Frequency ω_l and unit-modulus complex numbers z_{l,±}
def ωVal (N : ℕ) (l : Fin (N - 1)) : ℝ :=
  Real.sqrt ((sVal N l) ^ 2 - (5 / 16 : ℝ) ^ 2)

lemma ωVal_sq (N : ℕ) (hN : 2 ≤ N) (l : Fin (N - 1)) :
    (ωVal N l) ^ 2 = (sVal N l) ^ 2 - (5 / 16 : ℝ) ^ 2 := by
  have hs := one_lt_sVal N hN l
  unfold ωVal
  exact Real.sq_sqrt (by nlinarith)

lemma ωVal_pos (N : ℕ) (hN : 2 ≤ N) (l : Fin (N - 1)) : 0 < ωVal N l := by
  have hs := one_lt_sVal N hN l
  exact Real.sqrt_pos.mpr (by nlinarith)

def zPlus (N : ℕ) (l : Fin (N - 1)) : ℂ :=
  ((5 / 16 : ℂ) - Complex.I * (ωVal N l : ℂ)) / (Complex.I * (sVal N l : ℂ))

def zMinus (N : ℕ) (l : Fin (N - 1)) : ℂ :=
  ((5 / 16 : ℂ) + Complex.I * (ωVal N l : ℂ)) / (Complex.I * (sVal N l : ℂ))

lemma zPlus_normSq (N : ℕ) (hN : 2 ≤ N) (l : Fin (N - 1)) :
    Complex.normSq (zPlus N l) = 1 := by
  have hs := sVal_pos N hN l
  have hω := ωVal_sq N hN l
  unfold zPlus
  rw [map_div₀, Complex.normSq_apply, Complex.normSq_apply]
  simp
  have hsne : sVal N l ≠ 0 := ne_of_gt hs
  field_simp [hsne]
  nlinarith

lemma zMinus_normSq (N : ℕ) (hN : 2 ≤ N) (l : Fin (N - 1)) :
    Complex.normSq (zMinus N l) = 1 := by
  have hs := sVal_pos N hN l
  have hω := ωVal_sq N hN l
  unfold zMinus
  rw [map_div₀, Complex.normSq_apply, Complex.normSq_apply]
  simp
  have hsne : sVal N l ≠ 0 := ne_of_gt hs
  field_simp [hsne]
  nlinarith

lemma zMinus_sub_zPlus_ne_zero (N : ℕ) (hN : 2 ≤ N) (l : Fin (N - 1)) :
    zMinus N l - zPlus N l ≠ 0 := by
  have hs : (sVal N l : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (sVal_pos N hN l)
  have hω : (ωVal N l : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (ωVal_pos N hN l)
  have hval : zMinus N l - zPlus N l = 2 * (ωVal N l : ℂ) / (sVal N l : ℂ) := by
    unfold zMinus zPlus
    field_simp [Complex.I_ne_zero, hs]
    ring
  rw [hval]
  exact div_ne_zero (mul_ne_zero two_ne_zero hω) hs

end

end Proof
end PC002620

-- =========================================================================
-- Module: Part3b.lean
-- =========================================================================

namespace PC002620
namespace Proof

open Filter Topology
open scoped BigOperators
open PC002620.Lattice

noncomputable section

abbrev VSite (N : ℕ) := Fin N ⊕ Fin (N - 1)

def toX {N : ℕ} (p : M0.Site N) : Fin N :=
  ⟨x p, by
    have hx : x p < N - if M0.cutX p.1 then 1 else 0 := p.2.1.isLt
    have hcx : M0.cutX p.1 = false := rfl
    rw [hcx] at hx
    simpa using hx⟩

def toV {N : ℕ} (p : M0.Site N) : VSite N :=
  if h : p.1.val = 0 then
    Sum.inl ⟨y p, by
      have hy : y p < N - if M0.cutY p.1 then 1 else 0 := p.2.2.isLt
      have hcut : M0.cutY p.1 = false := by simp [M0, h]
      rw [hcut] at hy; simpa using hy⟩
  else
    Sum.inr ⟨y p, by
      have hy : y p < N - if M0.cutY p.1 then 1 else 0 := p.2.2.isLt
      have h1 : p.1.val = 1 := by have := p.1.isLt; simp [M0] at this; omega
      have hcut : M0.cutY p.1 = true := by simp [M0, h1]
      rw [hcut] at hy; simpa using hy⟩

def fromXV {N : ℕ} (ix : Fin N) : VSite N → M0.Site N
  | Sum.inl iy => siteA N ix iy
  | Sum.inr iy => siteB N ix iy

def siteEquiv (N : ℕ) : M0.Site N ≃ Fin N × VSite N where
  toFun p := (toX p, toV p)
  invFun q := fromXV q.1 q.2
  left_inv p := by
    rcases p with ⟨a, ix, iy⟩
    have ha : a = ⟨0, by decide⟩ ∨ a = ⟨1, by decide⟩ := by
      have hlt : a.val < 2 := a.isLt
      by_cases h0 : a.val = 0
      · left; exact Fin.ext h0
      · right; exact Fin.ext (show a.val = 1 by omega)
    rcases ha with rfl | rfl
    · simp [toX, toV, fromXV, siteA, x, y]; exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    · simp [toX, toV, fromXV, siteB, x, y]; exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
  right_inv q := by
    rcases q with ⟨ix, iy | iy⟩
    · simp [toX, toV, fromXV, siteA, x, y]
    · simp [toX, toV, fromXV, siteB, x, y]

-- Vertical eigenvector matrix Y (rows = VSite N, cols = VSite N)
-- Column indexing:
--   Sum.inl 0         -> zero mode v0
--   Sum.inl (l + 1)   -> bulk (l, +) mode
--   Sum.inr l         -> bulk (l, -) mode
def Ymat (N : ℕ) : VSite N → VSite N → ℂ
  | Sum.inl py, Sum.inl jy =>
    if h : jy.val = 0 then (v0 N py : ℂ)
    else (aVec N ⟨jy.val - 1, by omega⟩ py : ℂ) / (Real.sqrt 2 : ℂ)
  | Sum.inl py, Sum.inr jy =>
    (aVec N jy py : ℂ) / (Real.sqrt 2 : ℂ)
  | Sum.inr _, Sum.inl jy =>
    if h : jy.val = 0 then 0
    else zPlus N ⟨jy.val - 1, by omega⟩ * (bVec N ⟨jy.val - 1, by omega⟩ ‹_› : ℂ) / (Real.sqrt 2 : ℂ)
  | Sum.inr py, Sum.inr jy =>
    zMinus N jy * (bVec N jy py : ℂ) / (Real.sqrt 2 : ℂ)

def Yimat (N : ℕ) : VSite N → VSite N → ℂ
  | Sum.inl jy, Sum.inl py =>
    if h : jy.val = 0 then (v0 N py : ℂ)
    else
      let l : Fin (N - 1) := ⟨jy.val - 1, by omega⟩
      ((Real.sqrt 2 : ℂ) / (zMinus N l - zPlus N l)) * zMinus N l * (aVec N l py : ℂ)
  | Sum.inl jy, Sum.inr py =>
    if h : jy.val = 0 then 0
    else
      let l : Fin (N - 1) := ⟨jy.val - 1, by omega⟩
      ((Real.sqrt 2 : ℂ) / (zMinus N l - zPlus N l)) * (-1) * (bVec N l py : ℂ)
  | Sum.inr jy, Sum.inl py =>
    ((Real.sqrt 2 : ℂ) / (zMinus N jy - zPlus N jy)) * (-zPlus N jy) * (aVec N jy py : ℂ)
  | Sum.inr jy, Sum.inr py =>
    ((Real.sqrt 2 : ℂ) / (zMinus N jy - zPlus N jy)) * (1) * (bVec N jy py : ℂ)

def lamY (N : ℕ) : VSite N → ℂ
  | Sum.inl jy =>
    if h : jy.val = 0 then (-9 / 16 : ℂ)
    else (-7 / 8 : ℂ) + Complex.I * (ωVal N ⟨jy.val - 1, by omega⟩ : ℂ)
  | Sum.inr jy =>
    (-7 / 8 : ℂ) - Complex.I * (ωVal N jy : ℂ)

-- Prove Yi * Y = 1 on VSite N
lemma Yimat_mul_Ymat (N : ℕ) (hN : 2 ≤ N) (j k : VSite N) :
    ∑ v : VSite N, Yimat N j v * Ymat N v k = if j = k then 1 else 0 := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  rw [Fintype.sum_sum_type]
  cases j with
  | inl jy =>
    by_cases hj0 : jy.val = 0
    · -- j = (inl 0)
      cases k with
      | inl ky =>
        by_cases hk0 : ky.val = 0
        · have heq : (Sum.inl jy : VSite N) = Sum.inl ky := congrArg Sum.inl (Fin.ext (by omega))
          simp only [Yimat, Ymat, hj0, hk0, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero, heq, ↓reduceIte]
          have h := v0_norm_sq N hN
          exact_mod_cast h
        · have hne : (Sum.inl jy : VSite N) ≠ Sum.inl ky := fun h => hk0 (by cases h; exact hj0)
          simp only [Yimat, Ymat, hj0, hk0, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero, hne, ↓reduceIte]
          have h := sum_aVec_v0 N hN ⟨ky.val - 1, by omega⟩
          have hsum : ∑ x : Fin N, (v0 N x : ℂ) * ((aVec N ⟨ky.val - 1, by omega⟩ x : ℂ) / (Real.sqrt 2 : ℂ)) =
              ((∑ x : Fin N, aVec N ⟨ky.val - 1, by omega⟩ x * v0 N x : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) := by
            push_cast [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
          rw [hsum, h]; simp
      | inr ky =>
        simp only [Yimat, Ymat, hj0, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero, reduceCtorEq, ↓reduceIte]
        have h := sum_aVec_v0 N hN ky
        have hsum : ∑ x : Fin N, (v0 N x : ℂ) * ((aVec N ky x : ℂ) / (Real.sqrt 2 : ℂ)) =
            ((∑ x : Fin N, aVec N ky x * v0 N x : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) := by
          push_cast [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [hsum, h]; simp
    · -- j = (inl (l+1))
      set l : Fin (N - 1) := ⟨jy.val - 1, by omega⟩
      have hdz : zMinus N l - zPlus N l ≠ 0 := zMinus_sub_zPlus_ne_zero N hN l
      cases k with
      | inl ky =>
        by_cases hk0 : ky.val = 0
        · have hne : (Sum.inl jy : VSite N) ≠ Sum.inl ky := fun h => hj0 (by cases h; exact hk0)
          simp only [Yimat, Ymat, hj0, hk0, ↓reduceDIte, mul_zero, Finset.sum_const_zero, add_zero, hne, ↓reduceIte]
          have h := sum_aVec_v0 N hN l
          have hsum : ∑ x : Fin N,
              ((Real.sqrt 2 : ℂ) / (zMinus N l - zPlus N l)) * zMinus N l * (aVec N l x : ℂ) * (v0 N x : ℂ) =
              ((Real.sqrt 2 : ℂ) / (zMinus N l - zPlus N l)) * zMinus N l *
                ((∑ x : Fin N, aVec N l x * v0 N x : ℝ) : ℂ) := by
            push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          rw [hsum, h]; simp
        · set l' : Fin (N - 1) := ⟨ky.val - 1, by omega⟩
          simp only [Yimat, Ymat, hj0, hk0, ↓reduceDIte]
          have ha : ∑ x : Fin N,
              ((Real.sqrt 2 : ℂ) / (zMinus N l - zPlus N l)) * zMinus N l * (aVec N l x : ℂ) *
                ((aVec N l' x : ℂ) / (Real.sqrt 2 : ℂ)) =
              (zMinus N l / (zMinus N l - zPlus N l)) *
                ((∑ x : Fin N, aVec N l x * aVec N l' x : ℝ) : ℂ) := by
            push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by field_simp [hs2, hdz]
          have hb : ∑ x : Fin (N - 1),
              ((Real.sqrt 2 : ℂ) / (zMinus N l - zPlus N l)) * (-1) * (bVec N l x : ℂ) *
                (zPlus N l' * (bVec N l' x : ℂ) / (Real.sqrt 2 : ℂ)) =
              (-zPlus N l' / (zMinus N l - zPlus N l)) *
                ((∑ x : Fin (N - 1), bVec N l x * bVec N l' x : ℝ) : ℂ) := by
            push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by field_simp [hs2, hdz]
          rw [ha, hb, sum_aVec_ortho N hN l l', bVec_ortho N l l']
          by_cases hl : l = l'
          · have heq : (Sum.inl jy : VSite N) = Sum.inl ky := by
              have hval : jy.val - 1 = ky.val - 1 := congrArg Fin.val hl
              exact congrArg Sum.inl (Fin.ext (by omega))
            rw [hl]
            simp only [↓reduceIte, heq, Complex.ofReal_one, mul_one]
            rw [← hl]
            field_simp [hdz]; ring
          · have hne : (Sum.inl jy : VSite N) ≠ Sum.inl ky := fun h => hl (Fin.ext (by cases h; rfl))
            simp [hl, hne]
      | inr ky =>
        simp only [Yimat, Ymat, hj0, ↓reduceDIte, reduceCtorEq, ↓reduceIte]
        have ha : ∑ x : Fin N,
            ((Real.sqrt 2 : ℂ) / (zMinus N l - zPlus N l)) * zMinus N l * (aVec N l x : ℂ) *
              ((aVec N ky x : ℂ) / (Real.sqrt 2 : ℂ)) =
            (zMinus N l / (zMinus N l - zPlus N l)) *
              ((∑ x : Fin N, aVec N l x * aVec N ky x : ℝ) : ℂ) := by
          push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by field_simp [hs2, hdz]
        have hb : ∑ x : Fin (N - 1),
            ((Real.sqrt 2 : ℂ) / (zMinus N l - zPlus N l)) * (-1) * (bVec N l x : ℂ) *
              (zMinus N ky * (bVec N ky x : ℂ) / (Real.sqrt 2 : ℂ)) =
            (-zMinus N ky / (zMinus N l - zPlus N l)) *
              ((∑ x : Fin (N - 1), bVec N l x * bVec N ky x : ℝ) : ℂ) := by
          push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by field_simp [hs2, hdz]
        rw [ha, hb, sum_aVec_ortho N hN l ky, bVec_ortho N l ky]
        by_cases hl : l = ky
        · subst hl; simp; ring
        · simp [hl]
  | inr jy =>
    have hdz : zMinus N jy - zPlus N jy ≠ 0 := zMinus_sub_zPlus_ne_zero N hN jy
    cases k with
    | inl ky =>
      by_cases hk0 : ky.val = 0
      · simp only [Yimat, Ymat, hk0, ↓reduceDIte, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq, ↓reduceIte]
        have h := sum_aVec_v0 N hN jy
        have hsum : ∑ x : Fin N,
            ((Real.sqrt 2 : ℂ) / (zMinus N jy - zPlus N jy)) * (-zPlus N jy) * (aVec N jy x : ℂ) * (v0 N x : ℂ) =
            ((Real.sqrt 2 : ℂ) / (zMinus N jy - zPlus N jy)) * (-zPlus N jy) *
              ((∑ x : Fin N, aVec N jy x * v0 N x : ℝ) : ℂ) := by
          push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [hsum, h]; simp
      · set l' : Fin (N - 1) := ⟨ky.val - 1, by omega⟩
        simp only [Yimat, Ymat, hk0, ↓reduceDIte, reduceCtorEq, ↓reduceIte]
        have ha : ∑ x : Fin N,
            ((Real.sqrt 2 : ℂ) / (zMinus N jy - zPlus N jy)) * (-zPlus N jy) * (aVec N jy x : ℂ) *
              ((aVec N l' x : ℂ) / (Real.sqrt 2 : ℂ)) =
            (-zPlus N jy / (zMinus N jy - zPlus N jy)) *
              ((∑ x : Fin N, aVec N jy x * aVec N l' x : ℝ) : ℂ) := by
          push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by field_simp [hs2, hdz]
        have hb : ∑ x : Fin (N - 1),
            ((Real.sqrt 2 : ℂ) / (zMinus N jy - zPlus N jy)) * 1 * (bVec N jy x : ℂ) *
              (zPlus N l' * (bVec N l' x : ℂ) / (Real.sqrt 2 : ℂ)) =
            (zPlus N l' / (zMinus N jy - zPlus N jy)) *
              ((∑ x : Fin (N - 1), bVec N jy x * bVec N l' x : ℝ) : ℂ) := by
          push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by field_simp [hs2, hdz]
        rw [ha, hb, sum_aVec_ortho N hN jy l', bVec_ortho N jy l']
        by_cases hl : jy = l'
        · subst hl; simp; ring
        · simp [hl]
    | inr ky =>
      simp only [Yimat, Ymat]
      have ha : ∑ x : Fin N,
          ((Real.sqrt 2 : ℂ) / (zMinus N jy - zPlus N jy)) * (-zPlus N jy) * (aVec N jy x : ℂ) *
            ((aVec N ky x : ℂ) / (Real.sqrt 2 : ℂ)) =
          (-zPlus N jy / (zMinus N jy - zPlus N jy)) *
            ((∑ x : Fin N, aVec N jy x * aVec N ky x : ℝ) : ℂ) := by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by field_simp [hs2, hdz]
      have hb : ∑ x : Fin (N - 1),
          ((Real.sqrt 2 : ℂ) / (zMinus N jy - zPlus N jy)) * 1 * (bVec N jy x : ℂ) *
            (zMinus N ky * (bVec N ky x : ℂ) / (Real.sqrt 2 : ℂ)) =
          (zMinus N ky / (zMinus N jy - zPlus N jy)) *
            ((∑ x : Fin (N - 1), bVec N jy x * bVec N ky x : ℝ) : ℂ) := by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by field_simp [hs2, hdz]
      rw [ha, hb, sum_aVec_ortho N hN jy ky, bVec_ortho N jy ky]
      by_cases hl : jy = ky
      · subst hl; simp only [↓reduceIte, Complex.ofReal_one, mul_one]; field_simp [hdz]; ring
      · have hne : (Sum.inr jy : VSite N) ≠ Sum.inr ky := fun h => hl (by cases h; rfl)
        simp [hl, hne]

-- Vertical drift action K_y * Y = Y * diag(lamY)
def KyMat (N : ℕ) : VSite N → VSite N → ℂ
  | Sum.inl py, Sum.inl qy => if py = qy then (-9 / 16 : ℂ) else 0
  | Sum.inl py, Sum.inr qy =>
    if py.val = qy.val then -Complex.I
    else if py.val = qy.val + 1 then -2 * Complex.I
    else 0
  | Sum.inr py, Sum.inl qy =>
    if py.val = qy.val then -Complex.I
    else if qy.val = py.val + 1 then -2 * Complex.I
    else 0
  | Sum.inr py, Sum.inr qy => if py = qy then (-19 / 16 : ℂ) else 0

lemma KyMat_mul_Ymat (N : ℕ) (hN : 2 ≤ N) (v j : VSite N) :
    ∑ u : VSite N, KyMat N v u * Ymat N u j = Ymat N v j * lamY N j := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  -- Key 2x2 block algebraic identities for zPlus, zMinus
  have hz_eqs : ∀ l : Fin (N - 1),
      ((-9 / 16 : ℂ) - Complex.I * (sVal N l : ℂ) * zPlus N l = (-7 / 8 : ℂ) + Complex.I * (ωVal N l : ℂ)) ∧
      (-Complex.I * (sVal N l : ℂ) + (-19 / 16 : ℂ) * zPlus N l = zPlus N l * ((-7 / 8 : ℂ) + Complex.I * (ωVal N l : ℂ))) ∧
      ((-9 / 16 : ℂ) - Complex.I * (sVal N l : ℂ) * zMinus N l = (-7 / 8 : ℂ) - Complex.I * (ωVal N l : ℂ)) ∧
      (-Complex.I * (sVal N l : ℂ) + (-19 / 16 : ℂ) * zMinus N l = zMinus N l * ((-7 / 8 : ℂ) - Complex.I * (ωVal N l : ℂ))) := by
    intro l
    have hs : (sVal N l : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (sVal_pos N hN l)
    have hω : (ωVal N l : ℂ) ^ 2 = (sVal N l : ℂ) ^ 2 - (5 / 16 : ℂ) ^ 2 := by
      have h := congrArg ((↑) : ℝ → ℂ) (ωVal_sq N hN l)
      push_cast at h; exact h
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    unfold zPlus zMinus
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [Complex.I_ne_zero, hs]; ring
    · field_simp [Complex.I_ne_zero, hs]
      ring_nf; simp only [Complex.I_sq]; rw [hω]; ring
    · field_simp [Complex.I_ne_zero, hs]; ring
    · field_simp [Complex.I_ne_zero, hs]
      ring_nf; simp only [Complex.I_sq]; rw [hω]; ring
  -- Helper: sum of Ky(inl py, inr qy) * f qy = -I * (T f)(py)
  have hT_act : ∀ (py : Fin N) (f : Fin (N - 1) → ℂ),
      ∑ qy : Fin (N - 1), KyMat N (Sum.inl py) (Sum.inr qy) * f qy =
      (-Complex.I) * ((if h : py.val < N - 1 then f ⟨py.val, h⟩ else 0) +
                      (if h : 0 < py.val then 2 * f ⟨py.val - 1, by omega⟩ else 0)) := by
    intro py f
    have hdec : ∀ qy : Fin (N - 1),
        KyMat N (Sum.inl py) (Sum.inr qy) * f qy =
        (if py.val = qy.val then (-Complex.I) * f qy else 0) +
        (if py.val = qy.val + 1 then (-2 * Complex.I) * f qy else 0) := fun qy => by
      simp only [KyMat]
      by_cases h1 : py.val = qy.val
      · have h2 : py.val ≠ qy.val + 1 := by omega
        simp [h1]
      · by_cases h2 : py.val = qy.val + 1
        · simp [h1, h2]
        · simp [h1, h2]
    simp_rw [hdec, Finset.sum_add_distrib]
    have s1 : ∑ qy : Fin (N - 1), (if py.val = qy.val then (-Complex.I) * f qy else 0) =
        (-Complex.I) * (if h : py.val < N - 1 then f ⟨py.val, h⟩ else 0) := by
      by_cases h : py.val < N - 1
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨py.val, h⟩]
        · simp
        · intro b _ hb
          have : py.val ≠ b.val := fun heq => hb (Fin.ext heq.symm)
          simp [this]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · simp only [h, ↓reduceDIte, mul_zero]
        refine Finset.sum_eq_zero fun b _ => ?_
        have : py.val ≠ b.val := by omega
        simp [this]
    have s2 : ∑ qy : Fin (N - 1), (if py.val = qy.val + 1 then (-2 * Complex.I) * f qy else 0) =
        (-Complex.I) * (if h : 0 < py.val then 2 * f ⟨py.val - 1, by omega⟩ else 0) := by
      by_cases h : 0 < py.val
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨py.val - 1, by omega⟩]
        · have : py.val = py.val - 1 + 1 := by omega
          rw [if_pos this]; ring
        · intro b _ hb
          have : py.val ≠ b.val + 1 := fun heq => hb (Fin.ext (show b.val = py.val - 1 by omega))
          simp [this]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · simp only [h, ↓reduceDIte, mul_zero]
        refine Finset.sum_eq_zero fun b _ => ?_
        have : py.val ≠ b.val + 1 := by omega
        simp [this]
    rw [s1, s2]; ring
  -- Helper: sum of Ky(inr py, inl qy) * f qy = -I * (f(py) + 2 f(py+1))
  have hTT_act : ∀ (py : Fin (N - 1)) (f : Fin N → ℂ),
      ∑ qy : Fin N, KyMat N (Sum.inr py) (Sum.inl qy) * f qy =
      (-Complex.I) * (f ⟨py.val, by omega⟩ + 2 * f ⟨py.val + 1, by omega⟩) := by
    intro py f
    have hdec : ∀ qy : Fin N,
        KyMat N (Sum.inr py) (Sum.inl qy) * f qy =
        (if py.val = qy.val then (-Complex.I) * f qy else 0) +
        (if qy.val = py.val + 1 then (-2 * Complex.I) * f qy else 0) := fun qy => by
      simp only [KyMat]
      by_cases h1 : py.val = qy.val
      · have h2 : qy.val ≠ py.val + 1 := by omega
        simp [h1, h2]
      · by_cases h2 : qy.val = py.val + 1
        · simp [h1, h2]
        · simp [h1, h2]
    simp_rw [hdec, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single ⟨py.val, by omega⟩, Finset.sum_eq_single ⟨py.val + 1, by omega⟩]
    · simp; ring
    · intro b _ hb
      have : b.val ≠ py.val + 1 := fun heq => hb (Fin.ext heq)
      simp [this]
    · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro b _ hb
      have : py.val ≠ b.val := fun heq => hb (Fin.ext heq.symm)
      simp [this]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [Fintype.sum_sum_type]
  cases v with
  | inl py =>
    have hdiag : ∑ qy : Fin N, KyMat N (Sum.inl py) (Sum.inl qy) * Ymat N (Sum.inl qy) j =
        (-9 / 16 : ℂ) * Ymat N (Sum.inl py) j := by
      simp only [KyMat, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hdiag, hT_act]
    cases j with
    | inl jy =>
      by_cases hj0 : jy.val = 0
      · simp [Ymat, lamY, hj0]; ring
      · set l : Fin (N - 1) := ⟨jy.val - 1, by omega⟩
        simp only [Ymat, lamY, hj0, ↓reduceDIte]
        have hTa : ((if h : py.val < N - 1 then zPlus N l * (bVec N l ⟨py.val, h⟩ : ℂ) / (Real.sqrt 2 : ℂ) else 0) +
                    (if h : 0 < py.val then 2 * (zPlus N l * (bVec N l ⟨py.val - 1, by omega⟩ : ℂ) / (Real.sqrt 2 : ℂ)) else 0)) =
            zPlus N l * (sVal N l : ℂ) * ((aVec N l py : ℂ) / (Real.sqrt 2 : ℂ)) := by
          have hs : (sVal N l : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (sVal_pos N hN l)
          unfold aVec
          push_cast
          by_cases h1 : py.val < N - 1 <;> by_cases h2 : 0 < py.val <;>
          simp only [h1, h2, ↓reduceDIte, Complex.ofReal_zero] <;> push_cast <;> field_simp [hs, hs2] <;> ring
        rw [hTa]
        have heq := (hz_eqs l).1
        calc (-9 / 16 : ℂ) * ((aVec N l py : ℂ) / (Real.sqrt 2 : ℂ)) +
              (-Complex.I) * (zPlus N l * (sVal N l : ℂ) * ((aVec N l py : ℂ) / (Real.sqrt 2 : ℂ)))
            = ((-9 / 16 : ℂ) - Complex.I * (sVal N l : ℂ) * zPlus N l) * ((aVec N l py : ℂ) / (Real.sqrt 2 : ℂ)) := by ring
          _ = ((-7 / 8 : ℂ) + Complex.I * (ωVal N l : ℂ)) * ((aVec N l py : ℂ) / (Real.sqrt 2 : ℂ)) := by rw [heq]
          _ = _ := by ring
    | inr jy =>
      simp only [Ymat, lamY]
      have hTa : ((if h : py.val < N - 1 then zMinus N jy * (bVec N jy ⟨py.val, h⟩ : ℂ) / (Real.sqrt 2 : ℂ) else 0) +
                  (if h : 0 < py.val then 2 * (zMinus N jy * (bVec N jy ⟨py.val - 1, by omega⟩ : ℂ) / (Real.sqrt 2 : ℂ)) else 0)) =
          zMinus N jy * (sVal N jy : ℂ) * ((aVec N jy py : ℂ) / (Real.sqrt 2 : ℂ)) := by
        have hs : (sVal N jy : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (sVal_pos N hN jy)
        unfold aVec
        push_cast
        by_cases h1 : py.val < N - 1 <;> by_cases h2 : 0 < py.val <;>
        simp only [h1, h2, ↓reduceDIte, Complex.ofReal_zero] <;> push_cast <;> field_simp [hs, hs2] <;> ring
      rw [hTa]
      have heq := (hz_eqs jy).2.2.1
      calc (-9 / 16 : ℂ) * ((aVec N jy py : ℂ) / (Real.sqrt 2 : ℂ)) +
            (-Complex.I) * (zMinus N jy * (sVal N jy : ℂ) * ((aVec N jy py : ℂ) / (Real.sqrt 2 : ℂ)))
          = ((-9 / 16 : ℂ) - Complex.I * (sVal N jy : ℂ) * zMinus N jy) * ((aVec N jy py : ℂ) / (Real.sqrt 2 : ℂ)) := by ring
        _ = ((-7 / 8 : ℂ) - Complex.I * (ωVal N jy : ℂ)) * ((aVec N jy py : ℂ) / (Real.sqrt 2 : ℂ)) := by rw [heq]
        _ = _ := by ring
  | inr py =>
    have hdiag : ∑ qy : Fin (N - 1), KyMat N (Sum.inr py) (Sum.inr qy) * Ymat N (Sum.inr qy) j =
        (-19 / 16 : ℂ) * Ymat N (Sum.inr py) j := by
      simp only [KyMat, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hdiag, hTT_act]
    cases j with
    | inl jy =>
      by_cases hj0 : jy.val = 0
      · simp only [Ymat, lamY, hj0, ↓reduceDIte, mul_zero, add_zero]
        have hv : (v0 N ⟨py.val, by omega⟩ : ℂ) + 2 * (v0 N ⟨py.val + 1, by omega⟩ : ℂ) = 0 := by
          exact_mod_cast T_transpose_v0 N py
        rw [hv, mul_zero]; ring
      · set l : Fin (N - 1) := ⟨jy.val - 1, by omega⟩
        simp only [Ymat, lamY, hj0, ↓reduceDIte]
        have hTTa : (aVec N l ⟨py.val, by omega⟩ : ℂ) / (Real.sqrt 2 : ℂ) +
            2 * ((aVec N l ⟨py.val + 1, by omega⟩ : ℂ) / (Real.sqrt 2 : ℂ)) =
            (sVal N l : ℂ) * ((bVec N l py : ℂ) / (Real.sqrt 2 : ℂ)) := by
          have h := T_transpose_aVec N hN l py
          have hc : (aVec N l ⟨py.val, by omega⟩ : ℂ) + 2 * (aVec N l ⟨py.val + 1, by omega⟩ : ℂ) =
              (sVal N l : ℂ) * (bVec N l py : ℂ) := by exact_mod_cast h
          field_simp [hs2]; linear_combination hc
        rw [hTTa]
        have heq := (hz_eqs l).2.1
        calc (-Complex.I) * ((sVal N l : ℂ) * ((bVec N l py : ℂ) / (Real.sqrt 2 : ℂ))) +
              (-19 / 16 : ℂ) * (zPlus N l * (bVec N l py : ℂ) / (Real.sqrt 2 : ℂ))
            = (-Complex.I * (sVal N l : ℂ) + (-19 / 16 : ℂ) * zPlus N l) * ((bVec N l py : ℂ) / (Real.sqrt 2 : ℂ)) := by ring
          _ = zPlus N l * ((-7 / 8 : ℂ) + Complex.I * (ωVal N l : ℂ)) * ((bVec N l py : ℂ) / (Real.sqrt 2 : ℂ)) := by rw [heq]
          _ = _ := by ring
    | inr jy =>
      simp only [Ymat, lamY]
      have hTTa : (aVec N jy ⟨py.val, by omega⟩ : ℂ) / (Real.sqrt 2 : ℂ) +
          2 * ((aVec N jy ⟨py.val + 1, by omega⟩ : ℂ) / (Real.sqrt 2 : ℂ)) =
          (sVal N jy : ℂ) * ((bVec N jy py : ℂ) / (Real.sqrt 2 : ℂ)) := by
        have h := T_transpose_aVec N hN jy py
        have hc : (aVec N jy ⟨py.val, by omega⟩ : ℂ) + 2 * (aVec N jy ⟨py.val + 1, by omega⟩ : ℂ) =
            (sVal N jy : ℂ) * (bVec N jy py : ℂ) := by exact_mod_cast h
        field_simp [hs2]; linear_combination hc
      rw [hTTa]
      have heq := (hz_eqs jy).2.2.2
      calc (-Complex.I) * ((sVal N jy : ℂ) * ((bVec N jy py : ℂ) / (Real.sqrt 2 : ℂ))) +
            (-19 / 16 : ℂ) * (zMinus N jy * (bVec N jy py : ℂ) / (Real.sqrt 2 : ℂ))
          = (-Complex.I * (sVal N jy : ℂ) + (-19 / 16 : ℂ) * zMinus N jy) * ((bVec N jy py : ℂ) / (Real.sqrt 2 : ℂ)) := by ring
        _ = zMinus N jy * ((-7 / 8 : ℂ) - Complex.I * (ωVal N jy : ℂ)) * ((bVec N jy py : ℂ) / (Real.sqrt 2 : ℂ)) := by rw [heq]
        _ = _ := by ring

end

end Proof
end PC002620

-- =========================================================================
-- Module: Part3c.lean
-- =========================================================================

namespace PC002620
namespace Proof

open Filter Topology
open scoped BigOperators
open PC002620.Lattice

noncomputable section

def KxMat (N : ℕ) (ix jx : Fin N) : ℂ :=
  if ix.val + 1 = jx.val then (1 / 20 : ℂ)
  else if jx.val + 1 = ix.val then (1 / 80 : ℂ)
  else 0

def lamX (N : ℕ) (jx : Fin N) : ℂ :=
  (1 / 20 : ℂ) * (Real.cos (((jx.val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) : ℂ)

lemma KxMat_mul_Xvec (N : ℕ) (ix jx : Fin N) :
    ∑ kx : Fin N, KxMat N ix kx * (((1 / 2 : ℝ) ^ kx.val : ℂ) * (sineBasis N kx jx : ℂ)) =
    (((1 / 2 : ℝ) ^ ix.val : ℂ) * (sineBasis N ix jx : ℂ)) * lamX N jx := by
  have hterm : ∀ kx : Fin N,
      KxMat N ix kx * (((1 / 2 : ℝ) ^ kx.val : ℂ) * (sineBasis N kx jx : ℂ)) =
      (((1 / 2 : ℝ) ^ ix.val : ℂ) * (1 / 40 : ℂ)) *
        ((if ix.val + 1 = kx.val ∨ kx.val + 1 = ix.val then (1 : ℝ) else 0) * sineBasis N kx jx : ℝ) := by
    intro kx
    unfold KxMat
    by_cases h1 : ix.val + 1 = kx.val
    · have h2 : kx.val + 1 ≠ ix.val := by omega
      simp only [h1, true_or, ↓reduceIte, one_mul]
      rw [← h1, pow_succ]
      push_cast; ring
    · by_cases h2 : kx.val + 1 = ix.val
      · simp only [h1, h2, or_true, ↓reduceIte, one_mul]
        rw [← h2, pow_succ]
        push_cast; ring
      · simp [h1, h2]
  simp_rw [hterm, ← Finset.mul_sum]
  have hcast : ∑ kx : Fin N, (((if ix.val + 1 = kx.val ∨ kx.val + 1 = ix.val then (1 : ℝ) else 0) * sineBasis N kx jx : ℝ) : ℂ) =
      ((∑ kx : Fin N, (if ix.val + 1 = kx.val ∨ kx.val + 1 = ix.val then (1 : ℝ) else 0) * sineBasis N kx jx : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, sineBasis_path_eigen N ix jx]
  unfold lamX
  push_cast; ring

lemma toX_val {N : ℕ} (p : M0.Site N) : (toX p).val = x p := rfl

lemma toV_eq_iff {N : ℕ} (p q : M0.Site N) :
    toV p = toV q ↔ p.1 = q.1 ∧ y p = y q := by
  have hp2 : p.1.val = 0 ∨ p.1.val = 1 := by have := p.1.isLt; simp [M0] at this; omega
  have hq2 : q.1.val = 0 ∨ q.1.val = 1 := by have := q.1.isLt; simp [M0] at this; omega
  rcases hp2 with hp0 | hp1 <;> rcases hq2 with hq0 | hq1
  · have h1 : p.1 = q.1 := Fin.ext (by omega)
    simp [toV, hp0, hq0, h1, Fin.ext_iff]
  · have h1 : p.1 ≠ q.1 := fun h => by have := congrArg Fin.val h; omega
    simp [toV, hp0, hq1, h1]
  · have h1 : p.1 ≠ q.1 := fun h => by have := congrArg Fin.val h; omega
    simp [toV, hp1, hq0, h1]
  · have h1 : p.1 = q.1 := Fin.ext (by omega)
    simp [toV, hp1, hq1, h1, Fin.ext_iff]

lemma M0_drift_decomp (N : ℕ) (p q : M0.Site N) :
    M0.drift N p q =
      (if toV p = toV q then KxMat N (toX p) (toX q) else 0) +
      (if toX p = toX q then KyMat N (toV p) (toV q) else 0) := by
  rw [M0_drift_eq]
  have hv := toV_eq_iff p q
  have hx : (toX p = toX q) ↔ (x p = x q) := by simp [Fin.ext_iff, toX]
  have hp2 : p.1.val = 0 ∨ p.1.val = 1 := by have := p.1.isLt; simp [M0] at this; omega
  have hq2 : q.1.val = 0 ∨ q.1.val = 1 := by have := q.1.isLt; simp [M0] at this; omega
  by_cases hveq : toV p = toV q
  · have hpy : p.1 = q.1 ∧ y p = y q := hv.mp hveq
    rw [if_pos hveq, if_pos hpy]
    by_cases hxeq : toX p = toX q
    · have hxv : x p = x q := hx.mp hxeq
      rw [if_pos hxeq, if_pos hxv]
      unfold KxMat
      have h1 : (toX p).val + 1 ≠ (toX q).val := by rw [toX_val, toX_val]; omega
      have h2 : (toX q).val + 1 ≠ (toX p).val := by rw [toX_val, toX_val]; omega
      simp only [h1, h2, ↓reduceIte, zero_add]
      rcases hp2 with hp0 | hp1
      · simp [toV, hp0, hpy.1.symm, hpy.2, KyMat]
      · simp [toV, hp1, hpy.1.symm, hpy.2, KyMat]
    · have hxv : x p ≠ x q := fun h => hxeq (hx.mpr h)
      rw [if_neg hxeq, if_neg hxv, add_zero]
      unfold KxMat
      simp only [toX_val]; rfl
  · have hpy : ¬ (p.1 = q.1 ∧ y p = y q) := fun h => hveq (hv.mpr h)
    rw [if_neg hveq, if_neg hpy, zero_add]
    by_cases hxeq : toX p = toX q
    · have hxv : x p = x q := hx.mp hxeq
      rw [if_pos hxeq, if_pos hxv]
      rcases hp2 with hp0 | hp1 <;> rcases hq2 with hq0 | hq1
      · have ha : p.1 = q.1 := Fin.ext (by omega)
        have hyne : y p ≠ y q := fun h => hpy ⟨ha, h⟩
        simp [toV, hp0, hq0, ha, KyMat, Fin.ext_iff, hyne]
      · have ha : p.1 ≠ q.1 := fun h => by have := congrArg Fin.val h; omega
        simp [toV, hp0, hq1, ha, KyMat]
      · have ha : p.1 ≠ q.1 := fun h => by have := congrArg Fin.val h; omega
        simp [toV, hp1, hq0, ha, KyMat]
      · have ha : p.1 = q.1 := Fin.ext (by omega)
        have hyne : y p ≠ y q := fun h => hpy ⟨ha, h⟩
        simp [toV, hp1, hq1, ha, KyMat, Fin.ext_iff, hyne]
    · have hxv : x p ≠ x q := fun h => hxeq (hx.mpr h)
      rw [if_neg hxeq, if_neg hxv]

def S0 (N : ℕ) (hN : 2 ≤ N) : Modes M0 N where
  vectors p j :=
    (((1 / 2 : ℝ) ^ (toX p).val : ℂ) * (sineBasis N (toX p) (toX j) : ℂ)) * Ymat N (toV p) (toV j)
  inverse j p :=
    (((2 : ℝ) ^ (toX p).val : ℂ) * (sineBasis N (toX j) (toX p) : ℂ)) * Yimat N (toV j) (toV p)
  eigenvalues j := lamX N (toX j) + lamY N (toV j)
  edge := Finset.univ.filter (fun j : M0.Site N => j.1.val = 0 ∧ y j = 0)
  target := siteA N ⟨0, by omega⟩ ⟨0, by omega⟩

lemma S0_inv_mul (N : ℕ) (hN : 2 ≤ N) :
    (S0 N hN).inverse * (S0 N hN).vectors = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Fintype.sum_equiv (siteEquiv N) _ (fun q : Fin N × VSite N =>
    (((2 : ℝ) ^ q.1.val : ℂ) * (sineBasis N (toX j) q.1 : ℂ) * Yimat N (toV j) q.2) *
    (((1 / 2 : ℝ) ^ q.1.val : ℂ) * (sineBasis N q.1 (toX k) : ℂ) * Ymat N q.2 (toV k)))]
  · rw [Fintype.sum_prod_type]
    have hpow : ∀ n : ℕ, ((2 : ℝ) ^ n : ℂ) * ((1 / 2 : ℝ) ^ n : ℂ) = 1 := fun n => by
      rw [← mul_pow]; norm_num
    have hfactor : ∀ (qx : Fin N) (qv : VSite N),
        (((2 : ℝ) ^ qx.val : ℂ) * (sineBasis N (toX j) qx : ℂ) * Yimat N (toV j) qv) *
        (((1 / 2 : ℝ) ^ qx.val : ℂ) * (sineBasis N qx (toX k) : ℂ) * Ymat N qv (toV k)) =
        ((sineBasis N (toX j) qx : ℂ) * (sineBasis N qx (toX k) : ℂ)) *
        (Yimat N (toV j) qv * Ymat N qv (toV k)) := fun qx qv => by
      have hp := hpow qx.val
      calc _ = (((2 : ℝ) ^ qx.val : ℂ) * ((1 / 2 : ℝ) ^ qx.val : ℂ)) *
              ((sineBasis N (toX j) qx : ℂ) * (sineBasis N qx (toX k) : ℂ)) *
              (Yimat N (toV j) qv * Ymat N qv (toV k)) := by ring
        _ = _ := by rw [hp, one_mul]
    simp_rw [hfactor, ← Finset.mul_sum, Yimat_mul_Ymat N hN (toV j) (toV k), ← Finset.sum_mul]
    have hxsum : ∑ qx : Fin N, (sineBasis N (toX j) qx : ℂ) * (sineBasis N qx (toX k) : ℂ) =
        if toX j = toX k then 1 else 0 := by
      have hsym : ∀ qx : Fin N, sineBasis N (toX j) qx = sineBasis N qx (toX j) :=
        fun qx => sineBasis_symm N (toX j) qx
      have hreal : ∑ qx : Fin N, sineBasis N (toX j) qx * sineBasis N qx (toX k) =
          if toX j = toX k then 1 else 0 := by
        simp_rw [hsym]
        exact sineBasis_ortho N (toX j) (toX k)
      have hcast : ∑ qx : Fin N, (sineBasis N (toX j) qx : ℂ) * (sineBasis N qx (toX k) : ℂ) =
          ((∑ qx : Fin N, sineBasis N (toX j) qx * sineBasis N qx (toX k) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, hreal]
      by_cases h : toX j = toX k <;> simp [h]
    rw [hxsum]
    have hjk : (j = k) ↔ (toX j = toX k ∧ toV j = toV k) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨hx, hv⟩
        exact (siteEquiv N).injective (Prod.ext hx hv)
    by_cases h1 : toX j = toX k <;> by_cases h2 : toV j = toV k
    · have heq : j = k := hjk.mpr ⟨h1, h2⟩
      simp [h1, h2, heq]
    · have hne : j ≠ k := fun h => h2 (hjk.mp h).2
      simp [h1, h2, hne]
    · have hne : j ≠ k := fun h => h1 (hjk.mp h).1
      simp [h1, h2, hne]
    · have hne : j ≠ k := fun h => h1 (hjk.mp h).1
      simp [h1, h2, hne]
  · intro p
    simp [S0, siteEquiv]

lemma S0_mul_inv (N : ℕ) (hN : 2 ≤ N) :
    (S0 N hN).vectors * (S0 N hN).inverse = 1 :=
  mul_eq_one_comm.mp (S0_inv_mul N hN)

lemma S0_drift_mul (N : ℕ) (hN : 2 ≤ N) :
    M0.drift N * (S0 N hN).vectors =
    (S0 N hN).vectors * Matrix.diagonal (S0 N hN).eigenvalues := by
  ext p j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp_rw [M0_drift_decomp]
  rw [Fintype.sum_equiv (siteEquiv N) _ (fun q : Fin N × VSite N =>
    ((if toV p = q.2 then KxMat N (toX p) q.1 else 0) +
     (if toX p = q.1 then KyMat N (toV p) q.2 else 0)) *
    ((((1 / 2 : ℝ) ^ q.1.val : ℂ) * (sineBasis N q.1 (toX j) : ℂ)) * Ymat N q.2 (toV j)))]
  · simp_rw [add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]
    have h1 : ∑ qx : Fin N, ∑ qv : VSite N,
        (if toV p = qv then KxMat N (toX p) qx else 0) *
          ((((1 / 2 : ℝ) ^ qx.val : ℂ) * (sineBasis N qx (toX j) : ℂ)) * Ymat N qv (toV j)) =
        (((1 / 2 : ℝ) ^ (toX p).val : ℂ) * (sineBasis N (toX p) (toX j) : ℂ)) * lamX N (toX j) * Ymat N (toV p) (toV j) := by
      have hinner : ∀ qx : Fin N, ∑ qv : VSite N,
          (if toV p = qv then KxMat N (toX p) qx else 0) *
            ((((1 / 2 : ℝ) ^ qx.val : ℂ) * (sineBasis N qx (toX j) : ℂ)) * Ymat N qv (toV j)) =
          (KxMat N (toX p) qx * (((1 / 2 : ℝ) ^ qx.val : ℂ) * (sineBasis N qx (toX j) : ℂ))) * Ymat N (toV p) (toV j) := by
        intro qx
        rw [Finset.sum_eq_single (toV p)]
        · simp; ring
        · intro b _ hb; simp [hb.symm]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      simp_rw [hinner, ← Finset.sum_mul, KxMat_mul_Xvec]
    have h2 : ∑ qx : Fin N, ∑ qv : VSite N,
        (if toX p = qx then KyMat N (toV p) qv else 0) *
          ((((1 / 2 : ℝ) ^ qx.val : ℂ) * (sineBasis N qx (toX j) : ℂ)) * Ymat N qv (toV j)) =
        (((1 / 2 : ℝ) ^ (toX p).val : ℂ) * (sineBasis N (toX p) (toX j) : ℂ)) * (Ymat N (toV p) (toV j) * lamY N (toV j)) := by
      rw [Finset.sum_eq_single (toX p)]
      · simp only [↓reduceIte]
        have hpull : ∀ qv : VSite N,
            KyMat N (toV p) qv * ((((1 / 2 : ℝ) ^ (toX p).val : ℂ) * (sineBasis N (toX p) (toX j) : ℂ)) * Ymat N qv (toV j)) =
            (((1 / 2 : ℝ) ^ (toX p).val : ℂ) * (sineBasis N (toX p) (toX j) : ℂ)) * (KyMat N (toV p) qv * Ymat N qv (toV j)) :=
          fun qv => by ring
        simp_rw [hpull, ← Finset.mul_sum, KyMat_mul_Ymat N hN]
      · intro b _ hb
        refine Finset.sum_eq_zero fun qv _ => ?_
        simp [hb.symm]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [h1, h2]
    simp only [S0]
    ring
  · intro q
    simp [S0, siteEquiv]; left; rfl

lemma S0_diagonalizes (N : ℕ) (hN : 2 ≤ N) :
    (S0 N hN).Diagonalizes :=
  ⟨S0_mul_inv N hN, S0_inv_mul N hN, S0_drift_mul N hN⟩

end

end Proof
end PC002620

-- =========================================================================
-- Module: Part4.lean
-- =========================================================================

namespace PC002620
namespace Proof

open Filter Topology
open scoped BigOperators
open PC002620.Lattice

noncomputable section

-- Elementary finite-sum bounds for corner and edge tails
lemma sum_half_pow_range (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

lemma sum_half_pow_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  rw [sum_half_pow_range]
  have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
  linarith

lemma sum_sq_half_pow_range (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k =
      12 - (2 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12) * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast; ring

lemma sum_sq_half_pow_le (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k ≤ 12 := by
  rw [sum_sq_half_pow_range]
  have : (0 : ℝ) ≤ (2 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12) * (1 / 2 : ℝ) ^ n := by positivity
  linarith

-- Tail bound directly on Finset.range N
lemma sum_half_pow_tail_range_le (N l : ℕ) :
    ∑ k ∈ Finset.range N, (if l ≤ k then (1 / 2 : ℝ) ^ k else 0) ≤ 2 * (1 / 2 : ℝ) ^ l := by
  have hle : ∑ k ∈ Finset.range N, (if l ≤ k then (1 / 2 : ℝ) ^ k else 0) ≤
      ∑ k ∈ Finset.range (N + l), (if l ≤ k then (1 / 2 : ℝ) ^ k else 0) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
    intro i _ _; split_ifs <;> positivity
  have heq : ∑ k ∈ Finset.range (N + l), (if l ≤ k then (1 / 2 : ℝ) ^ k else 0) =
      (1 / 2 : ℝ) ^ l * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by
    rw [Nat.add_comm, Finset.sum_range_add]
    have hz : ∑ k ∈ Finset.range l, (if l ≤ k then (1 / 2 : ℝ) ^ k else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      simp [show ¬ l ≤ k by omega]
    rw [hz, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Nat.le_add_right, pow_add]
  calc ∑ k ∈ Finset.range N, (if l ≤ k then (1 / 2 : ℝ) ^ k else 0)
      ≤ (1 / 2 : ℝ) ^ l * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by linarith
    _ ≤ (1 / 2 : ℝ) ^ l * 2 := by
        exact mul_le_mul_of_nonneg_left (sum_half_pow_le N) (by positivity)
    _ = 2 * (1 / 2 : ℝ) ^ l := by ring

-- Pointwise sineBasis square bound
lemma sineBasis_sq_le (M : ℕ) (i k : Fin M) :
    (sineBasis M i k) ^ 2 ≤ 2 / ((M + 1 : ℕ) : ℝ) := by
  unfold sineBasis
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsin := Real.sin_sq_le_one (((i.val + 1 : ℕ) : ℝ) * (((k.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)))
  nlinarith [show (0 : ℝ) ≤ 2 / ((M + 1 : ℕ) : ℝ) by positivity]

lemma sineBasis_sq_le_scale (M : ℕ) (hM : 1 ≤ M) (i k : Fin M) :
    (sineBasis M i k) ^ 2 ≤ ((i.val + 1 : ℝ) ^ 2) * (sineBasis M ⟨0, by omega⟩ k) ^ 2 := by
  unfold sineBasis
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hc : (0 : ℝ) ≤ 2 / ((M + 1 : ℕ) : ℝ) := by positivity
  set θ : ℝ := ((k.val + 1 : ℕ) : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)
  have h0 : (((⟨0, by omega⟩ : Fin M).val + 1 : ℕ) : ℝ) * θ = θ := by simp
  rw [h0]
  have habs := abs_sin_nat_mul_le (i.val + 1) θ
  have hsq : (Real.sin (((i.val + 1 : ℕ) : ℝ) * θ)) ^ 2 ≤
      (((i.val + 1 : ℕ) : ℝ) * |Real.sin θ|) ^ 2 := by
    rw [← sq_abs (Real.sin (((i.val + 1 : ℕ) : ℝ) * θ))]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [mul_pow, sq_abs] at hsq
  push_cast at hsq ⊢
  have : 2 / ((M : ℝ) + 1) * Real.sin (((i.val : ℝ) + 1) * θ) ^ 2 ≤
      2 / ((M : ℝ) + 1) * (((i.val : ℝ) + 1) ^ 2 * Real.sin θ ^ 2) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

-- NormSq of Ymat columns
lemma Ymat_col_normSq_sum (N : ℕ) (hN : 2 ≤ N) (v : VSite N) :
    ∑ u : VSite N, Complex.normSq (Ymat N u v) = 1 := by
  have hs2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [Fintype.sum_sum_type]
  cases v with
  | inl jy =>
    by_cases hj0 : jy.val = 0
    · simp only [Ymat, hj0, ↓reduceDIte, map_zero, Finset.sum_const_zero, add_zero, Complex.normSq_ofReal]
      have h := v0_norm_sq N hN
      simpa [sq] using h
    · set l : Fin (N - 1) := ⟨jy.val - 1, by omega⟩
      simp only [Ymat, hj0, ↓reduceDIte]
      have ha : ∑ py : Fin N, Complex.normSq ((aVec N l py : ℂ) / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
        simp_rw [map_div₀, Complex.normSq_ofReal, ← sq, hs2, ← Finset.sum_div]
        have h := sum_aVec_ortho N hN l l
        simp only [↓reduceIte] at h
        have hsq : ∑ py : Fin N, aVec N l py ^ 2 = 1 := by simpa [sq] using h
        rw [hsq]
      have hb : ∑ py : Fin (N - 1), Complex.normSq (zPlus N l * (bVec N l py : ℂ) / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
        simp_rw [map_div₀, map_mul, Complex.normSq_ofReal, zPlus_normSq N hN l, one_mul, ← sq, hs2, ← Finset.sum_div]
        have h := bVec_ortho N l l
        simp only [↓reduceIte] at h
        have hsq : ∑ py : Fin (N - 1), bVec N l py ^ 2 = 1 := by simpa [sq] using h
        rw [hsq]
      rw [ha, hb]; norm_num
  | inr jy =>
    simp only [Ymat]
    have ha : ∑ py : Fin N, Complex.normSq ((aVec N jy py : ℂ) / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
      simp_rw [map_div₀, Complex.normSq_ofReal, ← sq, hs2, ← Finset.sum_div]
      have h := sum_aVec_ortho N hN jy jy
      simp only [↓reduceIte] at h
      have hsq : ∑ py : Fin N, aVec N jy py ^ 2 = 1 := by simpa [sq] using h
      rw [hsq]
    have hb : ∑ py : Fin (N - 1), Complex.normSq (zMinus N jy * (bVec N jy py : ℂ) / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
      simp_rw [map_div₀, map_mul, Complex.normSq_ofReal, zMinus_normSq N hN jy, one_mul, ← sq, hs2, ← Finset.sum_div]
      have h := bVec_ortho N jy jy
      simp only [↓reduceIte] at h
      have hsq : ∑ py : Fin (N - 1), bVec N jy py ^ 2 = 1 := by simpa [sq] using h
      rw [hsq]
    rw [ha, hb]; norm_num

-- Reciprocal vector of S0 for rx = 1/2, ry = 1
lemma S0_reciprocal_eq (N : ℕ) (hN : 2 ≤ N) (j p : M0.Site N) :
    (S0 N hN).reciprocalVector (1 / 2) 1 j p =
      (sineBasis N (toX p) (toX j) : ℂ) * Ymat N (toV p) (toV j) := by
  unfold Modes.reciprocalVector S0 PC002620.Lattice.gauge
  simp only [one_pow, mul_one, toX_val]
  have hne : (((1 / 2 : ℝ) : ℂ) ^ x p) ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp [hne]

lemma S0_reciprocal_totalMass (N : ℕ) (hN : 2 ≤ N) (j : M0.Site N) :
    totalMass ((S0 N hN).reciprocalVector (1 / 2) 1 j) = 1 := by
  unfold totalMass
  simp_rw [S0_reciprocal_eq N hN j]
  rw [Fintype.sum_equiv (siteEquiv N) _ (fun q : Fin N × VSite N =>
    Complex.normSq ((sineBasis N q.1 (toX j) : ℂ) * Ymat N q.2 (toV j)))]
  · rw [Fintype.sum_prod_type]
    simp_rw [map_mul, Complex.normSq_ofReal, ← Finset.mul_sum, Ymat_col_normSq_sum N hN (toV j), mul_one]
    have h := sineBasis_ortho N (toX j) (toX j)
    simp only [↓reduceIte] at h
    exact h
  · intro p; simp [siteEquiv]

-- Edge characterization
lemma mem_S0_edge_iff (N : ℕ) (hN : 2 ≤ N) (j : M0.Site N) :
    j ∈ (S0 N hN).edge ↔ toV j = Sum.inl ⟨0, by omega⟩ := by
  simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h0, hy0⟩
    simp [toV, h0, hy0]
  · intro h
    by_cases h0 : j.1.val = 0
    · simp only [toV, h0, ↓reduceDIte] at h
      have hy0 : y j = 0 := congrArg Fin.val (Sum.inl.inj h)
      exact ⟨h0, hy0⟩
    · simp only [toV, h0, ↓reduceDIte] at h
      exact absurd h (by simp)

-- Bound on aVec^2 and bVec^2 for bulk y-marginal
lemma bVec_sq_le (N : ℕ) (hN : 2 ≤ N) (l py : Fin (N - 1)) :
    (bVec N l py) ^ 2 ≤ 2 / (N : ℝ) := by
  unfold bVec
  have h := sineBasis_sq_le (N - 1) py l
  have hN1 : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
    have : N - 1 + 1 = N := by omega
    exact_mod_cast this
  rw [hN1] at h
  exact h

lemma aVec_sq_le (N : ℕ) (hN : 2 ≤ N) (l : Fin (N - 1)) (py : Fin N) :
    (aVec N l py) ^ 2 ≤ 18 / (N : ℝ) := by
  unfold aVec
  have hs1 : 1 < sVal N l := one_lt_sVal N hN l
  have hs0 : 0 < sVal N l := by linarith
  have hb : ∀ q : Fin (N - 1), |bVec N l q| ≤ Real.sqrt (2 / (N : ℝ)) := fun q => by
    have hsq := bVec_sq_le N hN l q
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hnum : |(if h : py.val < N - 1 then bVec N l ⟨py.val, h⟩ else 0) +
               (if h : 0 < py.val then 2 * bVec N l ⟨py.val - 1, by omega⟩ else 0)| ≤
      3 * Real.sqrt (2 / (N : ℝ)) := by
    have h1 : |if h : py.val < N - 1 then bVec N l ⟨py.val, h⟩ else 0| ≤ Real.sqrt (2 / (N : ℝ)) := by
      split_ifs with h
      · exact hb ⟨py.val, h⟩
      · simp; positivity
    have h2 : |if h : 0 < py.val then 2 * bVec N l ⟨py.val - 1, by omega⟩ else 0| ≤ 2 * Real.sqrt (2 / (N : ℝ)) := by
      split_ifs with h
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hb ⟨py.val - 1, by omega⟩]
      · simp; positivity
    calc _ ≤ |if h : py.val < N - 1 then bVec N l ⟨py.val, h⟩ else 0| +
             |if h : 0 < py.val then 2 * bVec N l ⟨py.val - 1, by omega⟩ else 0| := abs_add_le _ _
      _ ≤ 3 * Real.sqrt (2 / (N : ℝ)) := by linarith
  have habs : |((if h : py.val < N - 1 then bVec N l ⟨py.val, h⟩ else 0) +
                (if h : 0 < py.val then 2 * bVec N l ⟨py.val - 1, by omega⟩ else 0)) / sVal N l| ≤
      3 * Real.sqrt (2 / (N : ℝ)) := by
    rw [abs_div, abs_of_pos hs0]
    exact (div_le_iff₀ hs0).mpr (by nlinarith [Real.sqrt_nonneg (2 / (N : ℝ))])
  calc _ = |((if h : py.val < N - 1 then bVec N l ⟨py.val, h⟩ else 0) +
              (if h : 0 < py.val then 2 * bVec N l ⟨py.val - 1, by omega⟩ else 0)) / sVal N l| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (3 * Real.sqrt (2 / (N : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = 9 * (2 / (N : ℝ)) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    _ = 18 / (N : ℝ) := by ring

-- Universal x-marginal bound for S0 reciprocal vector
lemma S0_reciprocal_xMarginal (N : ℕ) (hN : 2 ≤ N) (j : M0.Site N) (l : ℕ) :
    mass ((S0 N hN).reciprocalVector (1 / 2) 1 j) (fun p => x p = l) ≤
      32 / (N : ℝ) * totalMass ((S0 N hN).reciprocalVector (1 / 2) 1 j) := by
  rw [S0_reciprocal_totalMass N hN j, mul_one]
  unfold mass
  simp_rw [S0_reciprocal_eq N hN j]
  rw [Finset.sum_filter]
  rw [Fintype.sum_equiv (siteEquiv N) _ (fun q : Fin N × VSite N =>
    if q.1.val = l then Complex.normSq ((sineBasis N q.1 (toX j) : ℂ) * Ymat N q.2 (toV j)) else 0)]
  · rw [Fintype.sum_prod_type]
    by_cases hl : l < N
    · rw [Finset.sum_eq_single ⟨l, hl⟩]
      · simp only [↓reduceIte, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum,
                   Ymat_col_normSq_sum N hN (toV j), mul_one, ← sq]
        have h1 := sineBasis_sq_le N ⟨l, hl⟩ (toX j)
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have h2 : 2 / ((N + 1 : ℕ) : ℝ) ≤ 2 / (N : ℝ) := by
          gcongr; exact_mod_cast Nat.le_succ N
        have h32 : 2 / (N : ℝ) ≤ 32 / (N : ℝ) := by gcongr; norm_num
        linarith
      · intro b _ hb
        refine Finset.sum_eq_zero fun _ _ => ?_
        have : b.val ≠ l := fun h => hb (Fin.ext h)
        simp [this]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · have hz : ∀ qx : Fin N, ∑ qv : VSite N,
          (if qx.val = l then Complex.normSq ((sineBasis N qx (toX j) : ℂ) * Ymat N qv (toV j)) else 0) = 0 := by
        intro qx
        refine Finset.sum_eq_zero fun _ _ => ?_
        have : qx.val ≠ l := by omega
        simp [this]
      simp_rw [hz, Finset.sum_const_zero]
      positivity
  · intro p; simp [siteEquiv, toX_val]

lemma S0_boundaryBranch (N : ℕ) (hN : 2 ≤ N) :
    (S0 N hN).BoundaryBranch (1 / 2) 1 32 (1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- edge.card = N
    have hedge : (S0 N hN).edge = Finset.univ.image (fun ix : Fin N => siteA N ix ⟨0, by omega⟩) := by
      ext j
      rw [mem_S0_edge_iff N hN j, Finset.mem_image]
      constructor
      · intro hv
        refine ⟨toX j, Finset.mem_univ _, ?_⟩
        apply (siteEquiv N).injective
        change (toX (siteA N (toX j) ⟨0, by omega⟩), toV (siteA N (toX j) ⟨0, by omega⟩)) = (toX j, toV j)
        refine Prod.ext ?_ ?_
        · exact Fin.ext rfl
        · rw [hv]; simp [toV, siteA, y]
      · rintro ⟨ix, _, rfl⟩
        simp [toV, siteA, y]
    rw [hedge, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hx : x (siteA N a ⟨0, by omega⟩) = x (siteA N b ⟨0, by omega⟩) := congrArg x hab
      simp only [siteA, x] at hx
      exact Fin.ext hx
  · -- ∃ j, j ∉ edge
    refine ⟨siteB N ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
    simp [S0, siteB]
  · -- Edge modes
    intro j hj
    have hvj : toV j = Sum.inl ⟨0, by omega⟩ := (mem_S0_edge_iff N hN j).mp hj
    refine ⟨?_, S0_reciprocal_xMarginal N hN j, ?_⟩
    · -- y-tail of reciprocal vector w
      intro l
      rw [S0_reciprocal_totalMass N hN j, mul_one]
      unfold mass
      simp_rw [S0_reciprocal_eq N hN j, hvj]
      rw [Finset.sum_filter]
      rw [Fintype.sum_equiv (siteEquiv N) _ (fun q : Fin N × VSite N =>
        if l ≤ (match q.2 with | Sum.inl py => py.val | Sum.inr py => py.val) then
          Complex.normSq ((sineBasis N q.1 (toX j) : ℂ) * Ymat N q.2 (Sum.inl ⟨0, by omega⟩))
        else 0)]
      · rw [Fintype.sum_prod_type]
        have hinner : ∀ qx : Fin N, ∑ qv : VSite N,
            (if l ≤ (match qv with | Sum.inl py => py.val | Sum.inr py => py.val) then
              Complex.normSq ((sineBasis N qx (toX j) : ℂ) * Ymat N qv (Sum.inl ⟨0, by omega⟩))
            else 0) =
            (sineBasis N qx (toX j) * sineBasis N qx (toX j)) *
              ∑ py : Fin N, (if l ≤ py.val then (v0 N py) ^ 2 else 0) := by
          intro qx
          rw [Fintype.sum_sum_type]
          have hB : ∑ py : Fin (N - 1), (if l ≤ py.val then
              Complex.normSq ((sineBasis N qx (toX j) : ℂ) * Ymat N (Sum.inr py) (Sum.inl ⟨0, by omega⟩))
            else 0) = 0 := by
            refine Finset.sum_eq_zero fun py _ => ?_
            simp [Ymat]
          rw [hB, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun py _ => ?_
          split_ifs
          · simp [Ymat, map_mul, Complex.normSq_ofReal, sq]
          · simp
        simp_rw [hinner, ← Finset.sum_mul]
        have hx1 : ∑ qx : Fin N, sineBasis N qx (toX j) * sineBasis N qx (toX j) = 1 := by
          have h := sineBasis_ortho N (toX j) (toX j)
          simpa using h
        rw [hx1, one_mul]
        have hv0_le : ∑ py : Fin N, (if l ≤ py.val then (v0 N py) ^ 2 else 0) ≤
            ∑ k ∈ Finset.range N, (if l ≤ k then (1 / 2 : ℝ) ^ k else 0) := by
          rw [← Fin.sum_univ_eq_sum_range (fun k => if l ≤ k then (1 / 2 : ℝ) ^ k else 0) N]
          refine Finset.sum_le_sum fun py _ => ?_
          split_ifs
          · unfold v0
            rw [div_pow, Real.sq_sqrt (le_of_lt (ZN_pos N hN))]
            have h1 : ((-1 / 2 : ℝ) ^ py.val) ^ 2 = (1 / 4 : ℝ) ^ py.val := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h1]
            have hZ : (1 : ℝ) ≤ ZN N := one_le_ZN N hN
            calc (1 / 4 : ℝ) ^ py.val / ZN N
                ≤ (1 / 4 : ℝ) ^ py.val / 1 := by gcongr
              _ = (1 / 4 : ℝ) ^ py.val := div_one _
              _ ≤ (1 / 2 : ℝ) ^ py.val := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          · rfl
        have htail := sum_half_pow_tail_range_le N l
        linarith [show (0 : ℝ) ≤ 30 * (1 / 2 : ℝ) ^ l by positivity]
      · intro p
        have hy : y p = match toV p with | Sum.inl py => py.val | Sum.inr py => py.val := by
          unfold toV; split_ifs <;> rfl
        simp [siteEquiv, hy]
    · -- Corner tail of physical eigenvector v
      intro l
      set v : M0.Site N → ℂ := fun p => (S0 N hN).vectors p j
      have hv_tot : totalMass v = ∑ px : Fin N, (1 / 4 : ℝ) ^ px.val * (sineBasis N px (toX j)) ^ 2 := by
        unfold totalMass
        rw [Fintype.sum_equiv (siteEquiv N) _ (fun q : Fin N × VSite N =>
          Complex.normSq ((((1 / 2 : ℝ) ^ q.1.val : ℂ) * (sineBasis N q.1 (toX j) : ℂ)) * Ymat N q.2 (Sum.inl ⟨0, by omega⟩)))]
        · rw [Fintype.sum_prod_type]
          have hinner : ∀ px : Fin N, ∑ pv : VSite N,
              Complex.normSq ((((1 / 2 : ℝ) ^ px.val : ℂ) * (sineBasis N px (toX j) : ℂ)) * Ymat N pv (Sum.inl ⟨0, by omega⟩)) =
              (1 / 4 : ℝ) ^ px.val * (sineBasis N px (toX j)) ^ 2 := by
            intro px
            simp_rw [map_mul, map_pow, Complex.normSq_ofReal, ← Finset.mul_sum,
                     Ymat_col_normSq_sum N hN (Sum.inl ⟨0, by omega⟩), mul_one]
            have h14 : ((1 / 2 : ℝ) * (1 / 2 : ℝ)) ^ px.val = (1 / 4 : ℝ) ^ px.val := by norm_num
            rw [h14, ← sq]
          simp_rw [hinner]
        · intro p; simp [v, S0, siteEquiv, hvj]
      have htot_nonneg : 0 ≤ totalMass v := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      have hs0_le : (sineBasis N ⟨0, by omega⟩ (toX j)) ^ 2 ≤ totalMass v := by
        rw [hv_tot]
        have h0 : (1 / 4 : ℝ) ^ (⟨0, by omega⟩ : Fin N).val * (sineBasis N ⟨0, by omega⟩ (toX j)) ^ 2 ≤
            ∑ px : Fin N, (1 / 4 : ℝ) ^ px.val * (sineBasis N px (toX j)) ^ 2 :=
          Finset.single_le_sum (f := fun px : Fin N => (1 / 4 : ℝ) ^ px.val * (sineBasis N px (toX j)) ^ 2)
            (fun px _ => by positivity) (Finset.mem_univ (⟨0, by omega⟩ : Fin N))
        simpa using h0
      have hv_mass : mass v (fun p => l ≤ x p + y p) ≤
          (1 / 2 : ℝ) ^ l * totalMass v *
          ((∑ px : Fin N, ((px.val + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ px.val) *
           (∑ py : Fin N, (1 / 2 : ℝ) ^ py.val)) := by
        unfold mass
        rw [Finset.sum_filter]
        rw [Fintype.sum_equiv (siteEquiv N) _ (fun q : Fin N × VSite N =>
          if l ≤ q.1.val + (match q.2 with | Sum.inl py => py.val | Sum.inr py => py.val) then
            Complex.normSq ((((1 / 2 : ℝ) ^ q.1.val : ℂ) * (sineBasis N q.1 (toX j) : ℂ)) * Ymat N q.2 (Sum.inl ⟨0, by omega⟩))
          else 0)]
        · rw [Fintype.sum_prod_type]
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun px _ => ?_
          rw [Fintype.sum_sum_type]
          have hB : ∑ py : Fin (N - 1),
              (if l ≤ px.val + py.val then
                Complex.normSq ((((1 / 2 : ℝ) ^ px.val : ℂ) * (sineBasis N px (toX j) : ℂ)) * Ymat N (Sum.inr py) (Sum.inl ⟨0, by omega⟩))
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun py _ => ?_; simp [Ymat]
          rw [hB, add_zero, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun py _ => ?_
          by_cases hxy : l ≤ px.val + py.val
          · simp only [hxy, ↓reduceIte, Ymat, ↓reduceDIte, map_mul, map_pow, Complex.normSq_ofReal]
            have h14x : ((1 / 2 : ℝ) * (1 / 2 : ℝ)) ^ px.val = (1 / 4 : ℝ) ^ px.val := by norm_num
            have hsin : sineBasis N px (toX j) * sineBasis N px (toX j) ≤
                ((px.val + 1 : ℝ) ^ 2) * totalMass v := by
              rw [← sq]
              calc (sineBasis N px (toX j)) ^ 2
                  ≤ ((px.val + 1 : ℝ) ^ 2) * (sineBasis N ⟨0, by omega⟩ (toX j)) ^ 2 :=
                    sineBasis_sq_le_scale N (by omega) px (toX j)
                _ ≤ ((px.val + 1 : ℝ) ^ 2) * totalMass v :=
                    mul_le_mul_of_nonneg_left hs0_le (by positivity)
            have hv0y : v0 N py * v0 N py ≤ (1 / 4 : ℝ) ^ py.val := by
              rw [← sq]; unfold v0
              rw [div_pow, Real.sq_sqrt (le_of_lt (ZN_pos N hN))]
              have h1 : ((-1 / 2 : ℝ) ^ py.val) ^ 2 = (1 / 4 : ℝ) ^ py.val := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              rw [h1]
              have hZ : (1 : ℝ) ≤ ZN N := one_le_ZN N hN
              calc (1 / 4 : ℝ) ^ py.val / ZN N ≤ (1 / 4 : ℝ) ^ py.val / 1 := by gcongr
                _ = (1 / 4 : ℝ) ^ py.val := div_one _
            have h14_split : (1 / 4 : ℝ) ^ px.val * (1 / 4 : ℝ) ^ py.val ≤
                (1 / 2 : ℝ) ^ l * ((1 / 2 : ℝ) ^ px.val * (1 / 2 : ℝ) ^ py.val) := by
              have hl_le : (1 / 2 : ℝ) ^ (px.val + py.val) ≤ (1 / 2 : ℝ) ^ l :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hxy
              have h4 : (1 / 4 : ℝ) ^ px.val * (1 / 4 : ℝ) ^ py.val =
                  (1 / 2 : ℝ) ^ (px.val + py.val) * ((1 / 2 : ℝ) ^ px.val * (1 / 2 : ℝ) ^ py.val) := by
                rw [pow_add]
                have hx4 : (1 / 4 : ℝ) ^ px.val = (1 / 2 : ℝ) ^ px.val * (1 / 2 : ℝ) ^ px.val := by
                  rw [← mul_pow]; norm_num
                have hy4 : (1 / 4 : ℝ) ^ py.val = (1 / 2 : ℝ) ^ py.val * (1 / 2 : ℝ) ^ py.val := by
                  rw [← mul_pow]; norm_num
                rw [hx4, hy4]; ring
              rw [h4]
              exact mul_le_mul_of_nonneg_right hl_le (by positivity)
            rw [h14x]
            calc (1 / 4 : ℝ) ^ px.val * (sineBasis N px (toX j) * sineBasis N px (toX j)) * (v0 N py * v0 N py)
                ≤ (1 / 4 : ℝ) ^ px.val * (((px.val + 1 : ℝ) ^ 2) * totalMass v) * (1 / 4 : ℝ) ^ py.val := by
                  have h1 : (1 / 4 : ℝ) ^ px.val * (sineBasis N px (toX j) * sineBasis N px (toX j)) ≤
                      (1 / 4 : ℝ) ^ px.val * (((px.val + 1 : ℝ) ^ 2) * totalMass v) :=
                    mul_le_mul_of_nonneg_left hsin (by positivity)
                  exact mul_le_mul h1 hv0y (mul_self_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (by positivity) htot_nonneg))
              _ = ((1 / 4 : ℝ) ^ px.val * (1 / 4 : ℝ) ^ py.val) * (((px.val + 1 : ℝ) ^ 2) * totalMass v) := by ring
              _ ≤ ((1 / 2 : ℝ) ^ l * ((1 / 2 : ℝ) ^ px.val * (1 / 2 : ℝ) ^ py.val)) * (((px.val + 1 : ℝ) ^ 2) * totalMass v) := by
                  exact mul_le_mul_of_nonneg_right h14_split (mul_nonneg (by positivity) htot_nonneg)
              _ = (1 / 2 : ℝ) ^ l * totalMass v * (((px.val + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ px.val * (1 / 2 : ℝ) ^ py.val) := by ring
          · simp only [hxy, ↓reduceIte]; positivity
        · intro p
          have hy : y p = match toV p with | Sum.inl py => py.val | Sum.inr py => py.val := by
            unfold toV; split_ifs <;> rfl
          simp [v, S0, siteEquiv, hvj, toX_val, hy]
      have hsum1 : ∑ px : Fin N, ((px.val + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ px.val ≤ 12 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => ((k + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) N]
        exact sum_sq_half_pow_le N
      have hsum2 : ∑ py : Fin N, (1 / 2 : ℝ) ^ py.val ≤ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ k) N]
        exact sum_half_pow_le N
      have hprod : (∑ px : Fin N, ((px.val + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ px.val) *
          (∑ py : Fin N, (1 / 2 : ℝ) ^ py.val) ≤ 32 := by
        have h24 : (∑ px : Fin N, ((px.val + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ px.val) *
            (∑ py : Fin N, (1 / 2 : ℝ) ^ py.val) ≤ 12 * 2 :=
          mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
        linarith
      have htot_nonneg : 0 ≤ totalMass v := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      calc mass v (fun p => l ≤ x p + y p)
          ≤ (1 / 2 : ℝ) ^ l * totalMass v *
            ((∑ px : Fin N, ((px.val + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ px.val) *
             (∑ py : Fin N, (1 / 2 : ℝ) ^ py.val)) := hv_mass
        _ ≤ (1 / 2 : ℝ) ^ l * totalMass v * 32 :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 32 * (1 / 2 : ℝ) ^ l * totalMass v := by ring
  · -- Bulk modes
    intro j hj
    refine ⟨S0_reciprocal_xMarginal N hN j, ?_⟩
    intro m
    rw [S0_reciprocal_totalMass N hN j, mul_one]
    unfold mass
    simp_rw [S0_reciprocal_eq N hN j]
    rw [Finset.sum_filter]
    rw [Fintype.sum_equiv (siteEquiv N) _ (fun q : Fin N × VSite N =>
      if (match q.2 with | Sum.inl py => py.val | Sum.inr py => py.val) = m then
        Complex.normSq ((sineBasis N q.1 (toX j) : ℂ) * Ymat N q.2 (toV j))
      else 0)]
    · rw [Fintype.sum_prod_type]
      have hfactor : ∀ qx : Fin N, ∑ qv : VSite N,
          (if (match qv with | Sum.inl py => py.val | Sum.inr py => py.val) = m then
            Complex.normSq ((sineBasis N qx (toX j) : ℂ) * Ymat N qv (toV j))
          else 0) =
          (sineBasis N qx (toX j) * sineBasis N qx (toX j)) *
            ∑ qv : VSite N,
              (if (match qv with | Sum.inl py => py.val | Sum.inr py => py.val) = m then
                Complex.normSq (Ymat N qv (toV j))
              else 0) := by
        intro qx; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun qv _ => ?_
        split_ifs <;> simp [map_mul, Complex.normSq_ofReal]
      simp_rw [hfactor, ← Finset.sum_mul]
      have hx1 : ∑ qx : Fin N, sineBasis N qx (toX j) * sineBasis N qx (toX j) = 1 := by
        have h := sineBasis_ortho N (toX j) (toX j); simpa using h
      rw [hx1, one_mul, Fintype.sum_sum_type]
      -- Bound each sum using aVec_sq_le and bVec_sq_le
      have hnot0 : toV j ≠ Sum.inl ⟨0, by omega⟩ := fun h => hj ((mem_S0_edge_iff N hN j).mpr h)
      have hs2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hA_le : ∑ py : Fin N, (if py.val = m then Complex.normSq (Ymat N (Sum.inl py) (toV j)) else 0) ≤
          9 / (N : ℝ) := by
        by_cases hm : m < N
        · rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp only [↓reduceIte]
            cases hv : toV j with
            | inl jy =>
              have hj0 : jy.val ≠ 0 := fun h0 => hnot0 (by rw [hv]; exact congrArg Sum.inl (Fin.ext h0))
              simp only [Ymat, hj0, ↓reduceDIte, map_div₀, Complex.normSq_ofReal, ← sq, hs2]
              have ha := aVec_sq_le N hN ⟨jy.val - 1, by omega⟩ ⟨m, hm⟩
              calc aVec N ⟨jy.val - 1, by omega⟩ ⟨m, hm⟩ ^ 2 / 2
                  ≤ (18 / (N : ℝ)) / 2 := by linarith
                _ = 9 / (N : ℝ) := by ring
            | inr jy =>
              simp only [Ymat, map_div₀, Complex.normSq_ofReal, ← sq, hs2]
              have ha := aVec_sq_le N hN jy ⟨m, hm⟩
              calc aVec N jy ⟨m, hm⟩ ^ 2 / 2
                  ≤ (18 / (N : ℝ)) / 2 := by linarith
                _ = 9 / (N : ℝ) := by ring
          · intro b _ hb; simp [show b.val ≠ m from fun h => hb (Fin.ext h)]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · have hz : ∑ py : Fin N, (if py.val = m then Complex.normSq (Ymat N (Sum.inl py) (toV j)) else 0) = 0 :=
            Finset.sum_eq_zero fun py _ => by simp [show py.val ≠ m by omega]
          rw [hz]; positivity
      have hB_le : ∑ py : Fin (N - 1), (if py.val = m then Complex.normSq (Ymat N (Sum.inr py) (toV j)) else 0) ≤
          1 / (N : ℝ) := by
        by_cases hm : m < N - 1
        · rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp only [↓reduceIte]
            cases hv : toV j with
            | inl jy =>
              have hj0 : jy.val ≠ 0 := fun h0 => hnot0 (by rw [hv]; exact congrArg Sum.inl (Fin.ext h0))
              simp only [Ymat, hj0, ↓reduceDIte, map_div₀, map_mul, Complex.normSq_ofReal,
                         zPlus_normSq N hN ⟨jy.val - 1, by omega⟩, one_mul, ← sq, hs2]
              have hb := bVec_sq_le N hN ⟨jy.val - 1, by omega⟩ ⟨m, hm⟩
              calc bVec N ⟨jy.val - 1, by omega⟩ ⟨m, hm⟩ ^ 2 / 2
                  ≤ (2 / (N : ℝ)) / 2 := by linarith
                _ = 1 / (N : ℝ) := by ring
            | inr jy =>
              simp only [Ymat, map_div₀, map_mul, Complex.normSq_ofReal,
                         zMinus_normSq N hN jy, one_mul, ← sq, hs2]
              have hb := bVec_sq_le N hN jy ⟨m, hm⟩
              calc bVec N jy ⟨m, hm⟩ ^ 2 / 2
                  ≤ (2 / (N : ℝ)) / 2 := by linarith
                _ = 1 / (N : ℝ) := by ring
          · intro b _ hb; simp [show b.val ≠ m from fun h => hb (Fin.ext h)]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · have hz : ∑ py : Fin (N - 1), (if py.val = m then Complex.normSq (Ymat N (Sum.inr py) (toV j)) else 0) = 0 :=
            Finset.sum_eq_zero fun py _ => by simp [show py.val ≠ m by omega]
          rw [hz]; positivity
      simp only []
      have h10 : 9 / (N : ℝ) + 1 / (N : ℝ) ≤ 32 / (N : ℝ) := by
        have : 32 / (N : ℝ) - (9 / (N : ℝ) + 1 / (N : ℝ)) = 22 / (N : ℝ) := by ring
        linarith [show (0 : ℝ) ≤ 22 / (N : ℝ) by positivity]
      linarith
    · intro p
      have hy : y p = match toV p with | Sum.inl py => py.val | Sum.inr py => py.val := by
        unfold toV; split_ifs <;> rfl
      simp [siteEquiv, hy]

-- Population rate formulas and SeparatedRates
lemma lamX_re (N : ℕ) (jx : Fin N) :
    (lamX N jx).re = (1 / 20 : ℝ) * Real.cos (((jx.val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) := by
  unfold lamX
  have h : (1 / 20 : ℂ) * (Real.cos (((jx.val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) : ℂ) =
      (((1 / 20 : ℝ) * Real.cos (((jx.val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h, Complex.ofReal_re]

lemma S0_populationRate_edge (N : ℕ) (hN : 2 ≤ N) {j : M0.Site N} (hj : j ∈ (S0 N hN).edge) :
    (S0 N hN).populationRate j =
      9 / 8 - (1 / 10 : ℝ) * Real.cos (((toX j).val + 1 : ℕ) * Real.pi / ((N + 1 : ℕ) : ℝ)) := by
  have hv : toV j = Sum.inl ⟨0, by omega⟩ := (mem_S0_edge_iff N hN j).mp hj
  have heig : ((S0 N hN).eigenvalues j).re =
      (1 / 20 : ℝ) * Real.cos (((toX j).val + 1 : ℕ) * Real.pi / ((N + 1 : ℕ) : ℝ)) - 9 / 16 := by
    change (lamX N (toX j) + lamY N (toV j)).re = _
    rw [Complex.add_re, lamX_re, hv]
    simp only [lamY, ↓reduceDIte]
    have hc : ((-9 / 16 : ℂ)).re = (-9 / 16 : ℝ) := by norm_num
    rw [hc]; ring
  unfold Modes.populationRate Modes.covarianceRate
  rw [heig]; ring

lemma S0_populationRate_bulk (N : ℕ) (hN : 2 ≤ N) {j : M0.Site N} (hj : j ∉ (S0 N hN).edge) :
    (S0 N hN).populationRate j =
      7 / 4 - (1 / 10 : ℝ) * Real.cos (((toX j).val + 1 : ℕ) * Real.pi / ((N + 1 : ℕ) : ℝ)) := by
  have hnot0 : toV j ≠ Sum.inl ⟨0, by omega⟩ := fun h => hj ((mem_S0_edge_iff N hN j).mpr h)
  have heig : ((S0 N hN).eigenvalues j).re =
      (1 / 20 : ℝ) * Real.cos (((toX j).val + 1 : ℕ) * Real.pi / ((N + 1 : ℕ) : ℝ)) - 7 / 8 := by
    change (lamX N (toX j) + lamY N (toV j)).re = _
    rw [Complex.add_re, lamX_re]
    cases hv : toV j with
    | inl jy =>
      have hj0 : jy.val ≠ 0 := fun h0 => hnot0 (by rw [hv]; exact congrArg Sum.inl (Fin.ext h0))
      simp only [lamY, hj0, ↓reduceDIte, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
                 Complex.ofReal_re, Complex.ofReal_im]
      have hc : ((-7 / 8 : ℂ)).re = (-7 / 8 : ℝ) := by norm_num
      rw [hc]; ring
    | inr jy =>
      simp only [lamY, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
                 Complex.ofReal_re, Complex.ofReal_im]
      have hc : ((-7 / 8 : ℂ)).re = (-7 / 8 : ℝ) := by norm_num
      rw [hc]; ring
  unfold Modes.populationRate Modes.covarianceRate
  rw [heig]; ring

lemma S0_separatedRates (N : ℕ) (hN : 2 ≤ N) :
    (S0 N hN).SeparatedRates (1 / 5) := by
  have htarget_mem : (S0 N hN).target ∈ (S0 N hN).edge := by
    rw [mem_S0_edge_iff N hN]
    simp [S0, toV, siteA, y]
  have htarget_x : (toX (S0 N hN).target).val = 0 := by
    simp [S0, toX, siteA, x]
  have htarget_rate : (S0 N hN).populationRate (S0 N hN).target =
      9 / 8 - (1 / 10 : ℝ) * Real.cos (Real.pi / ((N + 1 : ℕ) : ℝ)) := by
    rw [S0_populationRate_edge N hN htarget_mem, htarget_x]
    simp
  refine ⟨htarget_mem, ?_, ?_, ?_⟩
  · -- 0 < populationRate target
    rw [htarget_rate]
    have hcos : Real.cos (Real.pi / ((N + 1 : ℕ) : ℝ)) ≤ 1 := Real.cos_le_one _
    linarith
  · -- Strict uniqueness: ∀ j ≠ target, populationRate target < populationRate j
    intro j hjne
    by_cases hj : j ∈ (S0 N hN).edge
    · rw [htarget_rate, S0_populationRate_edge N hN hj]
      have hxpos : 0 < (toX j).val := by
        by_contra h0
        have hx0 : (toX j).val = 0 := by omega
        apply hjne
        apply (siteEquiv N).injective
        have hvj : toV j = Sum.inl ⟨0, by omega⟩ := (mem_S0_edge_iff N hN j).mp hj
        have hvt : toV (S0 N hN).target = Sum.inl ⟨0, by omega⟩ := (mem_S0_edge_iff N hN _).mp htarget_mem
        change (toX j, toV j) = (toX (S0 N hN).target, toV (S0 N hN).target)
        exact Prod.ext (Fin.ext (by rw [hx0, htarget_x])) (by rw [hvj, hvt])
      have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hlt_ang : Real.pi / ((N + 1 : ℕ) : ℝ) < (((toX j).val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) := by
        have h1lt : (1 : ℝ) < (((toX j).val + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 < (toX j).val + 1 by omega)
        have : 1 * Real.pi / ((N + 1 : ℕ) : ℝ) < (((toX j).val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) := by
          gcongr
        simpa using this
      have hmem1 : Real.pi / ((N + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
        refine ⟨by positivity, ?_⟩
        exact div_le_self (le_of_lt hpi) (by exact_mod_cast (show 1 ≤ N + 1 by omega))
      have hmem2 : (((toX j).val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hN1pos]
        have hle : (((toX j).val + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (toX j).val + 1 ≤ N + 1 by have := (toX j).isLt; omega)
        nlinarith
      have hcos_lt : Real.cos ((((toX j).val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) <
          Real.cos (Real.pi / ((N + 1 : ℕ) : ℝ)) :=
        Real.strictAntiOn_cos hmem1 hmem2 hlt_ang
      linarith
    · rw [htarget_rate, S0_populationRate_bulk N hN hj]
      have h1 : -1 ≤ Real.cos (Real.pi / ((N + 1 : ℕ) : ℝ)) := Real.neg_one_le_cos _
      have h2 : Real.cos ((((toX j).val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ≤ 1 := Real.cos_le_one _
      linarith
  · -- Bulk gap
    intro j hj k hk
    rw [S0_populationRate_edge N hN hj, S0_populationRate_bulk N hN hk]
    have h1 : -1 ≤ Real.cos ((((toX j).val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) := Real.neg_one_le_cos _
    have h2 : Real.cos ((((toX k).val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ≤ 1 := Real.cos_le_one _
    linarith

end

end Proof
end PC002620

-- =========================================================================
-- Module: Part5.lean
-- =========================================================================

namespace PC002620
namespace Proof

open Filter Topology
open scoped BigOperators
open PC002620.Lattice

noncomputable section

-- 1. Initial condition at t = 0
lemma amplitude_zero {M : Lattice} {N : ℕ} {S : Modes M N} (hD : S.Diagonalizes)
    (s p : M.Site N) :
    S.amplitude s 0 p = if p = s then 1 else 0 := by
  unfold Modes.amplitude
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have h := congrFun (congrFun hD.1 p) s
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

lemma totalMass_amplitude_zero {M : Lattice} {N : ℕ} {S : Modes M N} (hD : S.Diagonalizes)
    (s : M.Site N) :
    totalMass (S.amplitude s 0) = 1 := by
  unfold totalMass
  simp_rw [amplitude_zero hD s]
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hb; simp [hb]
  · intro habs; exact absurd (Finset.mem_univ _) habs

lemma trajectory_zero {M : Lattice} {N : ℕ} {S : Modes M N} (hD : S.Diagonalizes)
    (s : M.Site N) :
    S.trajectory s 0 = M.siteProjector N (some s) := by
  ext a b
  unfold Modes.trajectory Lattice.siteProjector
  cases a with
  | none =>
    cases b with
    | none =>
      rw [totalMass_amplitude_zero hD s]
      simp
    | some q => simp
  | some p =>
    cases b with
    | none => simp
    | some q =>
      simp only [amplitude_zero hD s, Option.some.injEq]
      by_cases hp : p = s <;> by_cases hq : q = s <;> simp [hp, hq]

-- 2. Vacuum is a steady state of the Lindblad superoperator
lemma lindblad_vacuum (M : Lattice) (N : ℕ) :
    M.lindblad N (M.siteProjector N none) = 0 := by
  ext a b
  unfold Lattice.lindblad
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.zero_apply]
  have hH1 : (M.sectorHamiltonian N * M.siteProjector N none) a b = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    cases c with
    | none => cases a <;> simp [Lattice.sectorHamiltonian]
    | some p => simp [Lattice.siteProjector]
  have hH2 : (M.siteProjector N none * M.sectorHamiltonian N) a b = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    cases c with
    | none => cases b <;> simp [Lattice.sectorHamiltonian]
    | some p => simp [Lattice.siteProjector]
  have hJ : ∀ k : M.Jump N,
      (M.jumpMatrix N k * M.siteProjector N none * (M.jumpMatrix N k).conjTranspose -
        (1 / 2 : ℂ) • ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k * M.siteProjector N none +
          M.siteProjector N none * ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k))) a b = 0 := by
    intro k
    have hJV : ∀ x y, (M.jumpMatrix N k * M.siteProjector N none) x y = 0 := fun x y => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      cases c with
      | none => cases x <;> simp [Lattice.jumpMatrix]
      | some p => simp [Lattice.siteProjector]
    have h1 : (M.jumpMatrix N k * M.siteProjector N none * (M.jumpMatrix N k).conjTranspose) a b = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => by rw [hJV a c, zero_mul]
    have hGnoneL : ∀ y, ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k) none y = 0 := fun y => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [Matrix.conjTranspose_apply, Lattice.jumpMatrix]
    have hGnoneR : ∀ x, ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k) x none = 0 := fun x => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      cases c <;> simp [Lattice.jumpMatrix]
    have h2 : ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k * M.siteProjector N none) a b = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      cases c with
      | none => rw [hGnoneR a, zero_mul]
      | some p => simp [Lattice.siteProjector]
    have h3 : (M.siteProjector N none * ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k)) a b = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      cases c with
      | none => rw [hGnoneL b, mul_zero]
      | some p => simp [Lattice.siteProjector]
    simp [h1, h2, h3]
  rw [hH1, hH2, sub_self, smul_zero, zero_add]
  exact Finset.sum_eq_zero fun k _ => hJ k

-- 3. Derivative of single-excitation amplitude u(t)
lemma hasDerivAt_amplitude {M : Lattice} {N : ℕ} {S : Modes M N} (hD : S.Diagonalizes)
    (s : M.Site N) (t : ℝ) (p : M.Site N) :
    HasDerivAt (fun time : ℝ => S.amplitude s time p)
      (∑ q : M.Site N, M.drift N p q * S.amplitude s t q) t := by
  have hterm : ∀ j : M.Site N,
      HasDerivAt (fun time : ℝ => S.vectors p j * Complex.exp (S.eigenvalues j * (time : ℂ)) * S.inverse j s)
        (S.vectors p j * (Complex.exp (S.eigenvalues j * (t : ℂ)) * S.eigenvalues j) * S.inverse j s) t := by
    intro j
    have h1 : HasDerivAt (fun time : ℝ => S.eigenvalues j * (time : ℂ)) (S.eigenvalues j) t := by
      have hof : HasDerivAt (fun time : ℝ => (time : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa using hof.const_mul (S.eigenvalues j)
    have h2 : HasDerivAt (fun time : ℝ => Complex.exp (S.eigenvalues j * (time : ℂ)))
        (Complex.exp (S.eigenvalues j * (t : ℂ)) * S.eigenvalues j) t := h1.cexp
    exact (h2.const_mul (S.vectors p j)).mul_const (S.inverse j s)
  have hsum : HasDerivAt (fun time : ℝ => S.amplitude s time p)
      (∑ j : M.Site N, S.vectors p j * (Complex.exp (S.eigenvalues j * (t : ℂ)) * S.eigenvalues j) * S.inverse j s) t :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  have halg : (∑ j : M.Site N, S.vectors p j * (Complex.exp (S.eigenvalues j * (t : ℂ)) * S.eigenvalues j) * S.inverse j s) =
      ∑ q : M.Site N, M.drift N p q * S.amplitude s t q := by
    unfold Modes.amplitude
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heig := congrFun (congrFun hD.2.2 p) j
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at heig
    calc S.vectors p j * (Complex.exp (S.eigenvalues j * (t : ℂ)) * S.eigenvalues j) * S.inverse j s
        = (S.vectors p j * S.eigenvalues j) * Complex.exp (S.eigenvalues j * (t : ℂ)) * S.inverse j s := by ring
      _ = (∑ q : M.Site N, M.drift N p q * S.vectors q j) * Complex.exp (S.eigenvalues j * (t : ℂ)) * S.inverse j s := by
          rw [← heig]
      _ = ∑ q : M.Site N, M.drift N p q * (S.vectors q j * Complex.exp (S.eigenvalues j * (t : ℂ)) * S.inverse j s) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by ring
  rw [halg] at hsum
  exact hsum

-- 4. Hermiticity of H and K + K† = -lossGram
lemma oneParticleHamiltonian_hermitian {M : Lattice} (hH : M.LocalHermitian) (N : ℕ)
    (p q : M.Site N) :
    star (M.oneParticleHamiltonian N q p) = M.oneParticleHamiltonian N p q := by
  unfold Lattice.oneParticleHamiltonian
  have h := hH.1 ((x p : ℤ) - x q, (y p : ℤ) - y q) p.1 q.1
  have hneg : (-((x p : ℤ) - x q), -((y p : ℤ) - y q)) = ((x q : ℤ) - x p, (y q : ℤ) - y p) := by
    ext <;> ring
  rw [hneg] at h
  exact (congrArg star h).trans (star_star _)

lemma lossGram_hermitian (M : Lattice) (N : ℕ) (p q : M.Site N) :
    star (M.lossGram N q p) = M.lossGram N p q := by
  unfold Lattice.lossGram
  rw [star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul, star_star, mul_comm]

lemma drift_add_conjTranspose {M : Lattice} (hH : M.LocalHermitian) (N : ℕ)
    (p q : M.Site N) :
    M.drift N p q + star (M.drift N q p) = -M.lossGram N p q := by
  unfold Lattice.drift
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_sub, star_mul,
             oneParticleHamiltonian_hermitian hH N p q, lossGram_hermitian M N p q]
  have hI : star (-Complex.I) = Complex.I := by simp
  have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
  rw [hI, hhalf]
  ring

-- 5. Exact evaluation of M.lindblad N (S.trajectory s t) a b
lemma lindblad_trajectory_apply {M : Lattice} (hH : M.LocalHermitian) {N : ℕ}
    (S : Modes M N) (s : M.Site N) (t : ℝ) (a b : Option (M.Site N)) :
    M.lindblad N (S.trajectory s t) a b =
      match a, b with
      | none, none =>
        ((∑ k : M.Jump N, Complex.normSq (∑ p : M.Site N, M.lossAmplitude N k p * S.amplitude s t p) : ℝ) : ℂ)
      | some p, some q =>
        (∑ r : M.Site N, M.drift N p r * S.amplitude s t r) * star (S.amplitude s t q) +
        S.amplitude s t p * star (∑ r : M.Site N, M.drift N q r * S.amplitude s t r)
      | _, _ => 0 := by
  set u := S.amplitude s t
  set ρ := S.trajectory s t
  have hG_eq : ∀ k : M.Jump N, ∀ x y : Option (M.Site N),
      ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k) x y =
      match x, y with
      | some p, some q => star (M.lossAmplitude N k p) * M.lossAmplitude N k q
      | _, _ => 0 := by
    intro k x y
    rw [Matrix.mul_apply]
    cases x with
    | none =>
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [Matrix.conjTranspose_apply, Lattice.jumpMatrix]
    | some p =>
      cases y with
      | none =>
        refine Finset.sum_eq_zero fun c _ => ?_
        cases c <;> simp [Lattice.jumpMatrix]
      | some q =>
        rw [Finset.sum_eq_single none]
        · simp [Matrix.conjTranspose_apply, Lattice.jumpMatrix]
        · intro c _ hc; cases c with
          | none => exact absurd rfl hc
          | some r => simp [Matrix.conjTranspose_apply, Lattice.jumpMatrix]
        · intro habs; exact absurd (Finset.mem_univ _) habs
  have hsumG : ∀ p q : M.Site N,
      ∑ k : M.Jump N, ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k) (some p) (some q) =
      M.lossGram N p q := fun p q => by
    simp_rw [hG_eq]; rfl
  unfold Lattice.lindblad
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul]
  cases a with
  | none =>
    cases b with
    | none =>
      have hH1 : (M.sectorHamiltonian N * ρ) none none = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by cases c <;> simp [Lattice.sectorHamiltonian]
      have hH2 : (ρ * M.sectorHamiltonian N) none none = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by cases c <;> simp [Lattice.sectorHamiltonian]
      have hterm : ∀ k : M.Jump N,
          (M.jumpMatrix N k * ρ * (M.jumpMatrix N k).conjTranspose) none none -
            (1 / 2 : ℂ) * (((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k * ρ) none none +
              (ρ * ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k)) none none) =
          ((Complex.normSq (∑ p : M.Site N, M.lossAmplitude N k p * u p) : ℝ) : ℂ) := by
        intro k
        have hG1 : ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k * ρ) none none = 0 := by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by rw [hG_eq k none c]; simp
        have hG2 : (ρ * ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k)) none none = 0 := by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by rw [hG_eq k c none]; cases c <;> simp
        rw [hG1, hG2, add_zero, mul_zero, sub_zero]
        have hJρ : ∀ c : Option (M.Site N), (M.jumpMatrix N k * ρ) none c =
            match c with
            | none => 0
            | some q => (∑ p : M.Site N, M.lossAmplitude N k p * u p) * star (u q) := by
          intro c
          rw [Matrix.mul_apply, Fintype.sum_option]
          cases c with
          | none =>
            simp only [Lattice.jumpMatrix, zero_mul, zero_add]
            refine Finset.sum_eq_zero fun p _ => by simp [ρ, Modes.trajectory]
          | some q =>
            simp only [Lattice.jumpMatrix, zero_mul, zero_add]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by simp [ρ, Modes.trajectory, u]; ring
        rw [Matrix.mul_apply, Fintype.sum_option]
        simp only [hJρ, zero_mul, zero_add, Matrix.conjTranspose_apply, Lattice.jumpMatrix]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hstar : ∑ q : M.Site N, star (u q) * star (M.lossAmplitude N k q) =
            star (∑ p : M.Site N, M.lossAmplitude N k p * u p) := by
          rw [star_sum]; refine Finset.sum_congr rfl fun p _ => by rw [star_mul]
        rw [hstar, Complex.star_def, Complex.mul_conj]
      simp_rw [hH1, hH2, sub_self, mul_zero, zero_add, hterm]
      push_cast; rfl
    | some q =>
      have hH1 : (M.sectorHamiltonian N * ρ) none (some q) = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by cases c <;> simp [Lattice.sectorHamiltonian]
      have hH2 : (ρ * M.sectorHamiltonian N) none (some q) = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by
          cases c with
          | none => simp [Lattice.sectorHamiltonian]
          | some r => simp [ρ, Modes.trajectory]
      have hterm : ∀ k : M.Jump N,
          (M.jumpMatrix N k * ρ * (M.jumpMatrix N k).conjTranspose) none (some q) -
            (1 / 2 : ℂ) * (((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k * ρ) none (some q) +
              (ρ * ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k)) none (some q)) = 0 := by
        intro k
        have h1 : (M.jumpMatrix N k * ρ * (M.jumpMatrix N k).conjTranspose) none (some q) = 0 := by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by
            simp [Matrix.conjTranspose_apply, Lattice.jumpMatrix]
        have h2 : ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k * ρ) none (some q) = 0 := by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by rw [hG_eq k none c]; simp
        have h3 : (ρ * ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k)) none (some q) = 0 := by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by
            cases c with
            | none => rw [hG_eq k none (some q)]; simp
            | some r => simp [ρ, Modes.trajectory]
        simp [h1, h2, h3]
      rw [hH1, hH2, sub_self, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun k _ => hterm k
  | some p =>
    cases b with
    | none =>
      have hH1 : (M.sectorHamiltonian N * ρ) (some p) none = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by
          cases c with
          | none => simp [Lattice.sectorHamiltonian]
          | some r => simp [ρ, Modes.trajectory]
      have hH2 : (ρ * M.sectorHamiltonian N) (some p) none = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by cases c <;> simp [Lattice.sectorHamiltonian]
      have hterm : ∀ k : M.Jump N,
          (M.jumpMatrix N k * ρ * (M.jumpMatrix N k).conjTranspose) (some p) none -
            (1 / 2 : ℂ) * (((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k * ρ) (some p) none +
              (ρ * ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k)) (some p) none) = 0 := by
        intro k
        have h1 : (M.jumpMatrix N k * ρ * (M.jumpMatrix N k).conjTranspose) (some p) none = 0 := by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_
          have hJρ : (M.jumpMatrix N k * ρ) (some p) c = 0 := by
            rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun d _ => by simp [Lattice.jumpMatrix]
          rw [hJρ, zero_mul]
        have h2 : ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k * ρ) (some p) none = 0 := by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by
            cases c with
            | none => rw [hG_eq k (some p) none]; simp
            | some r => simp [ρ, Modes.trajectory]
        have h3 : (ρ * ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k)) (some p) none = 0 := by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by rw [hG_eq k c none]; cases c <;> simp
        simp [h1, h2, h3]
      rw [hH1, hH2, sub_self, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun k _ => hterm k
    | some q =>
      have hH1 : (M.sectorHamiltonian N * ρ) (some p) (some q) =
          (∑ r : M.Site N, M.oneParticleHamiltonian N p r * u r) * star (u q) := by
        rw [Matrix.mul_apply, Fintype.sum_option]
        simp only [Lattice.sectorHamiltonian, zero_mul, zero_add]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by simp [ρ, Modes.trajectory, u]; ring
      have hH2 : (ρ * M.sectorHamiltonian N) (some p) (some q) =
          u p * (∑ r : M.Site N, star (u r) * M.oneParticleHamiltonian N r q) := by
        rw [Matrix.mul_apply, Fintype.sum_option]
        simp only [Lattice.sectorHamiltonian, mul_zero, zero_add]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by simp [ρ, Modes.trajectory, u]; ring
      have hJterm : ∀ k : M.Jump N,
          (M.jumpMatrix N k * ρ * (M.jumpMatrix N k).conjTranspose) (some p) (some q) = 0 := by
        intro k
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => by
          simp [Matrix.conjTranspose_apply, Lattice.jumpMatrix]
      have hG1 : ∑ k : M.Jump N, ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k * ρ) (some p) (some q) =
          (∑ r : M.Site N, M.lossGram N p r * u r) * star (u q) := by
        have hstep : ∀ k : M.Jump N, ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k * ρ) (some p) (some q) =
            ∑ r : M.Site N, ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k) (some p) (some r) * (u r * star (u q)) := by
          intro k
          rw [Matrix.mul_apply, Fintype.sum_option, hG_eq k (some p) none]
          simp [ρ, Modes.trajectory, u]
        simp_rw [hstep]
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_mul, hsumG p r]; ring
      have hG2 : ∑ k : M.Jump N, (ρ * ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k)) (some p) (some q) =
          u p * (∑ r : M.Site N, star (u r) * M.lossGram N r q) := by
        have hstep : ∀ k : M.Jump N, (ρ * ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k)) (some p) (some q) =
            ∑ r : M.Site N, (u p * star (u r)) * ((M.jumpMatrix N k).conjTranspose * M.jumpMatrix N k) (some r) (some q) := by
          intro k
          rw [Matrix.mul_apply, Fintype.sum_option, hG_eq k none (some q)]
          simp [ρ, Modes.trajectory, u]
        simp_rw [hstep]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum, hsumG r q]; ring
      simp_rw [hJterm, zero_sub, mul_add, neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib,
               ← Finset.mul_sum, hG1, hG2]
      have hK1 : ∑ r : M.Site N, M.drift N p r * u r =
          (-Complex.I) * (∑ r : M.Site N, M.oneParticleHamiltonian N p r * u r) -
          (1 / 2 : ℂ) * (∑ r : M.Site N, M.lossGram N p r * u r) := by
        simp_rw [Lattice.drift, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
                 Finset.sum_sub_distrib]
        refine congrArg₂ (· - ·) ?_ ?_ <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring)
      have hK2 : star (∑ r : M.Site N, M.drift N q r * u r) =
          Complex.I * (∑ r : M.Site N, star (u r) * M.oneParticleHamiltonian N r q) -
          (1 / 2 : ℂ) * (∑ r : M.Site N, star (u r) * M.lossGram N r q) := by
        rw [star_sum]
        simp_rw [star_mul, Lattice.drift, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
                 star_sub, star_mul, oneParticleHamiltonian_hermitian hH N _ q,
                 lossGram_hermitian M N _ q]
        have hI : star (-Complex.I) = Complex.I := by simp
        have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
        simp_rw [hI, hhalf, mul_sub, Finset.sum_sub_distrib]
        refine congrArg₂ (· - ·) ?_ ?_ <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring)
      rw [hH1, hH2, hK1, hK2]
      ring

-- 6. Derivative of normSq and totalMass, monotonicity totalMass(u(t)) ≤ 1
lemma hasDerivAt_normSq_comp {f : ℝ → ℂ} {df : ℂ} {t : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun x : ℝ => Complex.normSq (f x)) (2 * (df * star (f t)).re) t := by
  have hre : HasDerivAt (fun x => (f x).re) df.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun x => (f x).im) df.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have h := (hre.fun_mul hre).fun_add (him.fun_mul him)
  have heq : (fun x => (f x).re * (f x).re + (f x).im * (f x).im) = fun x => Complex.normSq (f x) := by
    ext x; simp [Complex.normSq_apply]
  rw [heq] at h
  convert h using 1
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma hasDerivAt_totalMass_amplitude {M : Lattice} (hH : M.LocalHermitian) {N : ℕ}
    {S : Modes M N} (hD : S.Diagonalizes) (s : M.Site N) (t : ℝ) :
    HasDerivAt (fun time : ℝ => totalMass (S.amplitude s time))
      (-(∑ k : M.Jump N, Complex.normSq (∑ p : M.Site N, M.lossAmplitude N k p * S.amplitude s t p))) t := by
  set u := S.amplitude s t
  have h1 : HasDerivAt (fun time : ℝ => totalMass (S.amplitude s time))
      (∑ p : M.Site N, 2 * ((∑ q : M.Site N, M.drift N p q * u q) * star (u p)).re) t :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun p _ => hasDerivAt_normSq_comp (hasDerivAt_amplitude hD s t p))
  have halg : (∑ p : M.Site N, 2 * ((∑ q : M.Site N, M.drift N p q * u q) * star (u p)).re) =
      -(∑ k : M.Jump N, Complex.normSq (∑ p : M.Site N, M.lossAmplitude N k p * u p)) := by
    have hre : ∀ z : ℂ, 2 * z.re = (z + star z).re := fun z => by
      simp [Complex.add_re, Complex.conj_re]; ring
    simp_rw [hre, ← Complex.re_sum]
    have hcsum : ∑ p : M.Site N,
        ((∑ q : M.Site N, M.drift N p q * u q) * star (u p) +
         star ((∑ q : M.Site N, M.drift N p q * u q) * star (u p))) =
        -((∑ k : M.Jump N, Complex.normSq (∑ p : M.Site N, M.lossAmplitude N k p * u p) : ℝ) : ℂ) := by
      have hsplit : ∑ p : M.Site N,
          ((∑ q : M.Site N, M.drift N p q * u q) * star (u p) +
           star ((∑ q : M.Site N, M.drift N p q * u q) * star (u p))) =
          ∑ p : M.Site N, ∑ q : M.Site N, (M.drift N p q + star (M.drift N q p)) * u q * star (u p) := by
        rw [Finset.sum_add_distrib]
        have s1 : ∑ p : M.Site N, (∑ q : M.Site N, M.drift N p q * u q) * star (u p) =
            ∑ p : M.Site N, ∑ q : M.Site N, M.drift N p q * u q * star (u p) := by
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_mul]
        have s2 : ∑ p : M.Site N, star ((∑ q : M.Site N, M.drift N p q * u q) * star (u p)) =
            ∑ p : M.Site N, ∑ q : M.Site N, star (M.drift N q p) * u q * star (u p) := by
          have s2a : ∑ p : M.Site N, star ((∑ q : M.Site N, M.drift N p q * u q) * star (u p)) =
              ∑ p : M.Site N, ∑ q : M.Site N, star (M.drift N p q) * star (u q) * u p := by
            refine Finset.sum_congr rfl fun p _ => by
              rw [star_mul, star_star, star_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by rw [star_mul]; ring
          rw [s2a, Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        rw [s1, s2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by ring
      rw [hsplit]
      simp_rw [drift_add_conjTranspose hH N, Lattice.lossGram, neg_mul, Finset.sum_neg_distrib]
      have hnorm : ∑ p : M.Site N, ∑ q : M.Site N,
          (∑ k : M.Jump N, star (M.lossAmplitude N k p) * M.lossAmplitude N k q) * u q * star (u p) =
          ∑ k : M.Jump N, ((Complex.normSq (∑ p : M.Site N, M.lossAmplitude N k p * u p) : ℝ) : ℂ) := by
        simp_rw [Finset.sum_mul]
        have hswap : ∀ p : M.Site N, ∑ q : M.Site N, ∑ k : M.Jump N,
            star (M.lossAmplitude N k p) * M.lossAmplitude N k q * u q * star (u p) =
            ∑ k : M.Jump N, ∑ q : M.Site N,
            star (M.lossAmplitude N k p) * M.lossAmplitude N k q * u q * star (u p) :=
          fun p => Finset.sum_comm
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by rw [star_mul]; ring
      rw [hnorm]; push_cast; rfl
    rw [hcsum, Complex.neg_re, Complex.ofReal_re]
  rw [halg] at h1
  exact h1

lemma totalMass_amplitude_le_one {M : Lattice} (hH : M.LocalHermitian) {N : ℕ}
    {S : Modes M N} (hD : S.Diagonalizes) (s : M.Site N) (t : ℝ) (ht : 0 ≤ t) :
    totalMass (S.amplitude s t) ≤ 1 := by
  have hanti : AntitoneOn (fun time : ℝ => totalMass (S.amplitude s time)) (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    · exact fun x _ => (hasDerivAt_totalMass_amplitude hH hD s x).continuousAt.continuousWithinAt
    · exact fun x _ => (hasDerivAt_totalMass_amplitude hH hD s x).hasDerivWithinAt
    · intro x _
      have hnn : 0 ≤ ∑ k : M.Jump N, Complex.normSq (∑ p : M.Site N, M.lossAmplitude N k p * S.amplitude s x p) :=
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      linarith
  have hle := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp only at hle
  rw [totalMass_amplitude_zero hD s] at hle
  exact hle

lemma hasDerivAt_trajectory {M : Lattice} (hH : M.LocalHermitian) {N : ℕ}
    {S : Modes M N} (hD : S.Diagonalizes) (s : M.Site N) (t : ℝ) (a b : Option (M.Site N)) :
    HasDerivAt (fun time : ℝ => S.trajectory s time a b) (M.lindblad N (S.trajectory s t) a b) t := by
  rw [lindblad_trajectory_apply hH S s t a b]
  unfold Modes.trajectory
  cases a with
  | none =>
    cases b with
    | none =>
      have h1 : HasDerivAt (fun time : ℝ => 1 - totalMass (S.amplitude s time))
          (∑ k : M.Jump N, Complex.normSq (∑ p : M.Site N, M.lossAmplitude N k p * S.amplitude s t p)) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_totalMass_amplitude hH hD s t)
        simpa using h
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
      convert h2 using 1
      · ext time; simp
      · simp
    | some q => exact hasDerivAt_const t 0
  | some p =>
    cases b with
    | none => exact hasDerivAt_const t 0
    | some q =>
      have hp := hasDerivAt_amplitude hD s t p
      have hq : HasDerivAt (fun time : ℝ => star (S.amplitude s time q))
          (star (∑ r : M.Site N, M.drift N q r * S.amplitude s t r)) t :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_amplitude hD s t q)
      exact hp.mul hq

-- 7. Asymptotic limit Tendsto for any SeparatedRates
lemma tendsto_occupation_rescaled {M : Lattice} {N : ℕ} {S : Modes M N} {gap : ℝ}
    (hR : S.SeparatedRates gap) (s : M.Site N) :
    Tendsto (fun t : ℝ =>
      Real.exp (S.populationRate S.target * t) *
        (occupation (S.trajectory s t) s - occupation (M.siteProjector N none) s))
      atTop (𝓝 (Complex.normSq (S.vectors s S.target * S.inverse S.target s))) := by
  have hrew : (fun t : ℝ =>
      Real.exp (S.populationRate S.target * t) *
        (occupation (S.trajectory s t) s - occupation (M.siteProjector N none) s)) =
      fun t : ℝ => Complex.normSq
        (∑ j : M.Site N, S.vectors s j *
          Complex.exp ((S.eigenvalues j - S.eigenvalues S.target) * (t : ℂ)) * S.inverse j s) := by
    ext t
    have hvac : occupation (M.siteProjector N none) s = 0 := by
      simp [Lattice.occupation, Lattice.siteProjector]
    have hocc : occupation (S.trajectory s t) s = Complex.normSq (S.amplitude s t s) := by
      simp only [Lattice.occupation, Modes.trajectory]
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hvac, sub_zero, hocc]
    have hexp : Real.exp (S.populationRate S.target * t) =
        Complex.normSq (Complex.exp (-(S.eigenvalues S.target) * (t : ℂ))) := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul]
      congr 1
      unfold Modes.populationRate Modes.covarianceRate
      simp [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hexp, ← map_mul]
    congr 1
    unfold Modes.amplitude
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcexp : Complex.exp (-(S.eigenvalues S.target) * (t : ℂ)) * Complex.exp (S.eigenvalues j * (t : ℂ)) =
        Complex.exp ((S.eigenvalues j - S.eigenvalues S.target) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; ring
    calc Complex.exp (-(S.eigenvalues S.target) * (t : ℂ)) *
          (S.vectors s j * Complex.exp (S.eigenvalues j * (t : ℂ)) * S.inverse j s)
        = S.vectors s j *
          (Complex.exp (-(S.eigenvalues S.target) * (t : ℂ)) * Complex.exp (S.eigenvalues j * (t : ℂ))) *
          S.inverse j s := by ring
      _ = _ := by rw [hcexp]
  rw [hrew]
  have hsum_lim : Tendsto (fun t : ℝ =>
      ∑ j : M.Site N, S.vectors s j *
        Complex.exp ((S.eigenvalues j - S.eigenvalues S.target) * (t : ℂ)) * S.inverse j s)
      atTop (𝓝 (S.vectors s S.target * S.inverse S.target s)) := by
    have htarget : S.vectors s S.target * S.inverse S.target s =
        ∑ j : M.Site N, if j = S.target then S.vectors s S.target * S.inverse S.target s else 0 := by
      simp
    rw [htarget]
    refine tendsto_finset_sum Finset.univ fun j _ => ?_
    by_cases hj : j = S.target
    · subst hj
      simp only [sub_self, zero_mul, Complex.exp_zero, mul_one, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hj, ↓reduceIte]
      have hrate : S.populationRate S.target < S.populationRate j := hR.2.2.1 j hj
      have hre_neg : (S.eigenvalues j - S.eigenvalues S.target).re < 0 := by
        unfold Modes.populationRate Modes.covarianceRate at hrate
        rw [Complex.sub_re]; linarith
      have hexp0 : Tendsto (fun t : ℝ => Complex.exp ((S.eigenvalues j - S.eigenvalues S.target) * (t : ℂ)))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun t : ℝ => ‖Complex.exp ((S.eigenvalues j - S.eigenvalues S.target) * (t : ℂ))‖) =
            fun t : ℝ => Real.exp ((S.eigenvalues j - S.eigenvalues S.target).re * t) := by
          ext t
          rw [Complex.norm_exp]
          simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [hnorm]
        exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hre_neg tendsto_id)
      have hmul := (hexp0.const_mul (S.vectors s j)).mul_const (S.inverse j s)
      simpa using hmul
  exact (Complex.continuous_normSq.tendsto _).comp hsum_lim

-- 8. Positive target weight at corner site s = siteA N 0 0 for S0
lemma S0_visibleInDensity (N : ℕ) (hN : 2 ≤ N) :
    (S0 N hN).VisibleInDensity (siteA N ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  set s := siteA N ⟨0, by omega⟩ ⟨0, by omega⟩
  have hD := S0_diagonalizes N hN
  have hR := S0_separatedRates N hN
  refine ⟨trajectory_zero hD s, lindblad_vacuum M0 N,
          totalMass_amplitude_le_one M0_localHermitian hD s,
          fun t _ a b => hasDerivAt_trajectory M0_localHermitian hD s t a b,
          ?_, tendsto_occupation_rescaled hR s⟩
  -- 0 < weight
  have hst : (S0 N hN).target = s := rfl
  rw [hst]
  have hxs : toX s = ⟨0, by omega⟩ := Fin.ext rfl
  have hvs : toV s = Sum.inl ⟨0, by omega⟩ := by simp [s, toV, siteA, y]
  have hvec : (S0 N hN).vectors s s = (sineBasis N ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ) * (v0 N ⟨0, by omega⟩ : ℂ) := by
    simp [S0, hxs, hvs, Ymat]
  have hinv : (S0 N hN).inverse s s = (sineBasis N ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ) * (v0 N ⟨0, by omega⟩ : ℂ) := by
    simp [S0, hxs, hvs, Yimat]
  rw [hvec, hinv]
  have hsin_pos : 0 < sineBasis N ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    unfold sineBasis
    have hc : 0 < Real.sqrt (2 / ((N + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hθ_pos : 0 < Real.pi / ((N + 1 : ℕ) : ℝ) := div_pos Real.pi_pos (by positivity)
    have hθ_lt : Real.pi / ((N + 1 : ℕ) : ℝ) < Real.pi := by
      exact div_lt_self Real.pi_pos (by exact_mod_cast (show 1 < N + 1 by omega))
    have hsin : 0 < Real.sin (Real.pi / ((N + 1 : ℕ) : ℝ)) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have h1 : (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) =
        Real.pi / ((N + 1 : ℕ) : ℝ) := by simp
    simpa [h1] using mul_pos hc hsin
  have hv0_pos : 0 < v0 N ⟨0, by omega⟩ := by
    unfold v0
    simp only [pow_zero]
    exact div_pos one_pos (Real.sqrt_pos.mpr (ZN_pos N hN))
  have hprod_ne : ((sineBasis N ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ) * (v0 N ⟨0, by omega⟩ : ℂ)) *
      ((sineBasis N ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ) * (v0 N ⟨0, by omega⟩ : ℂ)) ≠ 0 := by
    have h1 : (sineBasis N ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hsin_pos
    have h2 : (v0 N ⟨0, by omega⟩ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hv0_pos
    exact mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h1 h2)
  exact Complex.normSq_pos.mpr hprod_ne

end

end Proof
end PC002620

open PC002620 in
theorem higherOrderSkinDistillation :
    ∃ (M : Lattice) (observedOrbital : Fin M.orbitals) (rx ry C q gap : ℝ),
      M.DistillsCorner observedOrbital rx ry C q gap := by
  refine ⟨Proof.M0, ⟨0, by decide⟩, 1 / 2, 1, 32, 1 / 2, 1 / 5, ?_⟩
  refine ⟨Proof.M0_localHermitian, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro N hN
  refine ⟨Proof.S0 N hN, Proof.siteA N ⟨0, by omega⟩ ⟨0, by omega⟩,
          rfl, rfl, rfl,
          Proof.M0_connectedNonreciprocal N hN,
          Proof.M0_reciprocalDrift_isSymm N,
          Proof.S0_diagonalizes N hN,
          Proof.S0_boundaryBranch N hN,
          Proof.S0_separatedRates N hN,
          Proof.S0_visibleInDensity N hN⟩

