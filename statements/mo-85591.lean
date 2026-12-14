import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Algebraic and order properties of a lifting on bounded measurable functions

Source: https://mathoverflow.net/questions/85591 (question body).

The question defines a lifting `ρ` on the space `M^∞(X, μ)` of bounded `μ`-measurable real-valued
functions on a measure space `(X, μ)` as a unital `ℝ`-algebra endomorphism `ρ : M^∞ → M^∞`
satisfying `ρ(f) = f` `μ`-a.e. and `f = g` `μ`-a.e. `→ ρ(f) = ρ(g)`. We model `M^∞(X, μ)` as the
`ℝ`-subalgebra `BoundedMeasurable X` of `X → ℝ` consisting of measurable bounded functions, and
state the fundamental algebraic and order consequences of these axioms: `ρ` is idempotent,
positivity-preserving (`0 ≤ᵐ[μ] f → 0 ≤ ρ f`), monotone (`f ≤ᵐ[μ] g → ρ f ≤ ρ g`), and preserves
constant upper bounds (`f ≤ᵐ[μ] const c → ρ f ≤ const c`).

Credit: @yhay81

Not stated here: the open/ZFC-independent question of whether a strong lifting on `[0, 1]` can
be chosen so that every `ρ(f)` is Borel measurable, or the continuous-function condition for
strong liftings on locally compact Hausdorff spaces.
-/

namespace OMA.S_mo_85591

open MeasureTheory

/-- The `ℝ`-subalgebra of bounded measurable real-valued functions on a measurable space `X`. -/
def BoundedMeasurable (X : Type) [MeasurableSpace X] : Subalgebra ℝ (X → ℝ) where
  carrier := {f : X → ℝ | Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C}
  mul_mem' := by
    rintro f g ⟨hf, Cf, hCf⟩ ⟨hg, Cg, hCg⟩
    refine ⟨hf.mul hg, max Cf 0 * max Cg 0, fun x => ?_⟩
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul ((hCf x).trans (le_max_left _ _)) ((hCg x).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  one_mem' := ⟨measurable_const, 1, fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, Cf, hCf⟩ ⟨hg, Cg, hCg⟩
    refine ⟨hf.add hg, Cf + Cg, fun x => ?_⟩
    exact (abs_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))
  zero_mem' := ⟨measurable_const, 0, fun _ => by simp⟩
  algebraMap_mem' c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem main :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X)
      (ρ : BoundedMeasurable X →ₐ[ℝ] BoundedMeasurable X),
      (∀ f : BoundedMeasurable X, (ρ f : X → ℝ) =ᵐ[μ] (f : X → ℝ)) →
      (∀ f g : BoundedMeasurable X, (f : X → ℝ) =ᵐ[μ] (g : X → ℝ) → ρ f = ρ g) →
      (∀ f : BoundedMeasurable X, ρ (ρ f) = ρ f) ∧
      (∀ f : BoundedMeasurable X, (∀ᵐ x ∂μ, 0 ≤ (f : X → ℝ) x) →
        ∀ x, 0 ≤ (ρ f : X → ℝ) x) ∧
      (∀ f g : BoundedMeasurable X, (∀ᵐ x ∂μ, (f : X → ℝ) x ≤ (g : X → ℝ) x) →
        ∀ x, (ρ f : X → ℝ) x ≤ (ρ g : X → ℝ) x) ∧
      (∀ (f : BoundedMeasurable X) (c : ℝ), (∀ᵐ x ∂μ, (f : X → ℝ) x ≤ c) →
        ∀ x, (ρ f : X → ℝ) x ≤ c) := by
  sorry

end OMA.S_mo_85591
