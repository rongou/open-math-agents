import Mathlib

/-!
# Open problems in Sobolev spaces

Source: https://mathoverflow.net/questions/324214/open-problems-in-sobolev-spaces
Credit: @Eloitor

The parent requests a list of yes/no problems. We record both questions posted on
the page, in order, and package their conjectured answers in one statement.
-/

namespace OMA.S_mo_324214

open MeasureTheory FourierTransform
open scoped ENNReal NNReal SchwartzMap

universe u

/-! ## Half-line multiplication (phantomias, https://mathoverflow.net/a/325217)

We use the complex Banach space convention of the Fourier formulation in the post.
The two Lp representatives below give the Bessel potential norms of the original
Schwartz function and its cut-off, respectively. Only the input must be Schwartz.
-/

def HalfLineBound (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(ℝ, X),
    ∃ cut g h : Lp X p (volume : Measure ℝ),
      (cut : ℝ → X) =ᵐ[volume] (Set.Ici (0 : ℝ)).indicator (⇑f) ∧
      TemperedDistribution.besselPotential ℝ X s (f : 𝓢'(ℝ, X)) = g ∧
      TemperedDistribution.besselPotential ℝ X s (cut : 𝓢'(ℝ, X)) = h ∧
      ‖h‖ ≤ C * ‖g‖

/-- The equivalent UMD criterion from the post, boundedness of the Fourier sign
multiplier on L². Schwartz functions are a dense test class. -/
def HasUMD (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∀ f : 𝓢(ℝ, X),
    eLpNorm (𝓕⁻ (fun ξ : ℝ => (Real.sign ξ : ℂ) • (𝓕 f) ξ)) 2 volume ≤
      (C : ℝ≥0∞) * eLpNorm (⇑f) 2 volume

def MultiplierForcesUMD : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
    (∃ (s : ℝ) (p : ℝ≥0∞) (hp : 1 < p), s ≠ 0 ∧ p < ∞ ∧
      letI : Fact (1 ≤ p) := ⟨hp.le⟩
      HalfLineBound X s p) → HasUMD X

/-! ## Homogeneous Sobolev extension (Justthisguy, https://mathoverflow.net/a/364073)

Use continuous representatives for point evaluation when mp > n. The coordinate
lists enumerate all order-m multi-indices, with repetitions immaterial to the max.
No integrability at infinity is imposed on the lower derivatives or on F itself.
-/

abbrev Space (n : ℕ) := Fin n → ℝ

def HasTopDerivatives {n m : ℕ} (p : ℝ≥0∞) (F : Space n → ℝ)
    (D : (Fin m → Fin n) → Space n → ℝ) : Prop :=
  Continuous F ∧ ∀ i : Fin m → Fin n, MemLp (D i) p volume ∧
    ∀ φ : Space n → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
      (∫ x, F x * iteratedFDeriv ℝ m φ x (fun j => Pi.single (i j) 1)) =
        (-1 : ℝ) ^ m * ∫ x, D i x * φ x

/-- Weak derivatives are unique almost everywhere. The infimum over an empty
family is infinity, so finiteness also tests membership in the homogeneous space. -/
noncomputable def homogeneousSeminorm {n : ℕ} (m : ℕ) (p : ℝ≥0∞)
    (F : Space n → ℝ) : ℝ≥0∞ :=
  ⨅ (D : (Fin m → Fin n) → Space n → ℝ) (_ : HasTopDerivatives p F D),
    ⨆ i, eLpNorm (D i) p volume

noncomputable def traceSeminorm {n : ℕ} (m : ℕ) (p : ℝ≥0∞)
    (E : Set (Space n)) (f : E → ℝ) : ℝ≥0∞ :=
  ⨅ (F : Space n → ℝ) (_ : ∀ x : E, F x = f x), homogeneousSeminorm m p F

/-- V is exactly the trace space. The same constant must work for every E.
We use the normed Lp range and the strict lower threshold n/m in the post. -/
def UniformExtension : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ p : ℝ, 1 ≤ p → (n : ℝ) / m < p → p ≤ n →
    ∃ C : ℝ≥0, 0 < C ∧ ∀ E : Set (Space n),
      ∃ V : Submodule ℝ (E → ℝ),
        (∀ f, f ∈ V ↔ traceSeminorm m (ENNReal.ofReal p) E f < ∞) ∧
        ∃ T : V →ₗ[ℝ] (Space n → ℝ), ∀ f : V,
          (∀ x : E, T f x = f.val x) ∧
          homogeneousSeminorm m (ENNReal.ofReal p) (T f) ≤
            (C : ℝ≥0∞) * traceSeminorm m (ENNReal.ofReal p) E f.val

/-- The negative direction for the first question is suggested by the kernel
argument in Left to Solve note 2396651. The second asks for the extension
principle in the remaining range, with arbitrary E. -/
theorem main : (¬ MultiplierForcesUMD.{u}) ∧ UniformExtension := by
  sorry

end OMA.S_mo_324214
