import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Diederich–Fornæss index one and Sobolev regularity of the ∂̄-Neumann operator

Source: Emil J. Straube, https://arxiv.org/abs/2504.03562, §§1, 2.3, 5.
Credit: @gearashi

The conjecture in §5 asks for Sobolev estimates of every real order on smooth
bounded pseudoconvex domains in all dimensions. We use the variational graph of
the usual ∂̄-Neumann inverse. Its form domain uses the maximal distributional ∂̄
and its Hilbert adjoint, including the Neumann boundary condition.

On a smooth bounded domain the restriction space from the ambient L² Bessel
potential space is the usual Sobolev space. Its quotient norm is the infimum
of the norms of all extensions. A uniform bound on extensions, with a free
multiplicative constant, is equivalent to the operator norm estimate.
-/

namespace OMA.S_arxiv_2504_03562

open Set MeasureTheory
open scoped ContDiff SchwartzMap ComplexConjugate

abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev Form (n : ℕ) := Finset (Fin n) → E n → ℂ
noncomputable abbrev AmbientL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (E n))

variable {n : ℕ}

/-- Four times the Levi form on a complex vector, computed along its complex line. -/
noncomputable def levi (r : E n → ℝ) (z v : E n) : ℝ :=
  fderiv ℝ (fun w => fderiv ℝ r w v) z v +
    fderiv ℝ (fun w => fderiv ℝ r w (Complex.I • v)) z (Complex.I • v)

def definingFunction (Ω : Set (E n)) (r : E n → ℝ) : Prop :=
  ∃ U : Set (E n), IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ ∞ r U ∧
    Ω = {z ∈ U | r z < 0} ∧
    ∀ z ∈ frontier Ω, r z = 0 ∧ fderiv ℝ r z ≠ 0

def pseudoconvex (Ω : Set (E n)) : Prop :=
  ∃ r, definingFunction Ω r ∧ ∀ z ∈ frontier Ω, ∀ v : E n,
    fderiv ℝ r z v = 0 → fderiv ℝ r z (Complex.I • v) = 0 → 0 ≤ levi r z v

/-- Admissible exponents below 1 approach 1; attainment at 1 is not required. -/
def dfIndexOne (Ω : Set (E n)) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ η : ℝ, a < η ∧ η < 1 ∧
    ∃ r, definingFunction Ω r ∧
      ∀ z ∈ Ω, ∀ v : E n, 0 ≤ levi (fun w => -((-r w) ^ η)) z v

/-- Coefficients on increasing index sets, extended by zero in all other degrees. -/
def squareIntegrableForm (Ω : Set (E n)) (q : ℕ) (u : Form n) : Prop :=
  (∀ J, MemLp (u J) 2 (volume.restrict Ω)) ∧
    ∀ J, J.card ≠ q → ∀ᵐ z ∂volume.restrict Ω, u J z = 0

noncomputable def dbarCoeff (j : Fin n) (φ : E n → ℂ) (z : E n) : ℂ :=
  (fderiv ℝ φ z (EuclideanSpace.single j 1) +
    Complex.I * fderiv ℝ φ z (EuclideanSpace.single j Complex.I)) / 2

/-- The maximal ∂̄ in L², expressed by testing each coefficient against
smooth functions compactly supported in Ω. The sign places j in increasing order. -/
def dbarGraph (Ω : Set (E n)) (q : ℕ) (u w : Form n) : Prop :=
  squareIntegrableForm Ω q u ∧ squareIntegrableForm Ω (q + 1) w ∧
    ∀ J : Finset (Fin n), J.card = q + 1 → ∀ φ : E n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ z in Ω, w J z * φ z) =
        -(∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun k => k < j)).card) *
          ∫ z in Ω, u (J.erase j) z * dbarCoeff j φ z)

noncomputable def pairing (Ω : Set (E n)) (u v : Form n) : ℂ :=
  ∑ J : Finset (Fin n), ∫ z in Ω, u J z * conj (v J z)

/-- The adjoint is tested on the full maximal domain, allowing boundary values. -/
def adjointGraph (Ω : Set (E n)) (q : ℕ) (u a : Form n) : Prop :=
  squareIntegrableForm Ω q u ∧ squareIntegrableForm Ω (q - 1) a ∧
    ∀ v w : Form n, dbarGraph Ω (q - 1) v w → pairing Ω w u = pairing Ω v a

/-- The weak equation Q(u,v) = (f,v) for every v in the joint form domain. -/
def neumannSolution (Ω : Set (E n)) (q : ℕ) (f u : Form n) : Prop :=
  ∃ du au : Form n, dbarGraph Ω q u du ∧ adjointGraph Ω q u au ∧
    ∀ v dv av : Form n, dbarGraph Ω q v dv → adjointGraph Ω q v av →
      pairing Ω du dv + pairing Ω au av = pairing Ω f v

/-- The form has a whole-space Hˢ extension of norm at most B. -/
def sobolevBound (Ω : Set (E n)) (s : ℝ) (u : Form n) (B : ℝ) : Prop :=
  ∃ g h : Finset (Fin n) → AmbientL2 n,
    (∀ J, (∀ᵐ z ∂volume.restrict Ω, g J z = u J z) ∧
      TemperedDistribution.besselPotential (E n) ℂ s (g J : 𝓢'(E n, ℂ)) =
        (h J : 𝓢'(E n, ℂ))) ∧ (∑ J, ‖h J‖ ^ 2) ≤ B ^ 2

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω →
    IsConnected Ω → Bornology.IsBounded Ω → pseudoconvex Ω → dfIndexOne Ω →
    ∀ q : ℕ, 1 ≤ q → q ≤ n → ∀ s : ℝ, 0 ≤ s →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Form n) (B : ℝ), squareIntegrableForm Ω q f →
      0 < B → sobolevBound Ω s f B →
      ∃ u : Form n, neumannSolution Ω q f u ∧ sobolevBound Ω s u (C * B) := by
  sorry

end OMA.S_arxiv_2504_03562
