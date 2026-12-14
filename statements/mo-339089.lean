import Mathlib.Analysis.Normed.Group.SeparationQuotient
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Quotient of a seminormed space by its zero-seminorm subspace is a normed space

Source: https://mathoverflow.net/questions/339089 (question body).

The question notes that the homogeneous Sobolev space is a seminormed space and can be made into
a normed space by passing to the quotient by its zero-seminorm subspace. Here we formalize this
general functional-analytic construction for any real seminormed space `E` (`SeminormedAddCommGroup E`,
`NormedSpace ℝ E`) via `SeparationQuotient E`:
1. The quotient norm satisfies `‖SeparationQuotient.mk x‖ = ‖x‖`, `‖q‖ = 0 ↔ q = 0`, and
   `SeparationQuotient.mk x = SeparationQuotient.mk y ↔ ‖x - y‖ = 0`.
2. The zero-seminorm set `{x : E | ‖x‖ = 0}` is closed in `E`.
3. Universal property: every `ℝ`-linear map `f : E →ₗ[ℝ] F` into a normed space `F` satisfying
   `∀ x, ‖f x‖ ≤ C * ‖x‖` (`0 ≤ C`) factors uniquely through `SeparationQuotient.mk` as a linear
   map `g : SeparationQuotient E →ₗ[ℝ] F` with `∀ x, g (SeparationQuotient.mk x) = f x` and
   `∀ q, ‖g q‖ ≤ C * ‖q‖`.

Credit: @yhay81

Not stated here: the specific homogeneous Sobolev space `Ẇ^{1,p}(ℝ^N)`, the Ladyzhenskaya-Solonnikov
subspace `Ḣ^{1,p}(ℝ^N)`, and Hardy-type inequalities.
-/

namespace OMA.S_mo_339089

/-- The separation quotient of a real seminormed space `E` is a normed space with
`‖mk x‖ = ‖x‖`, kernel `{x | ‖x‖ = 0}` (closed), and the universal property for bounded linear
maps into any normed space `F`. -/
theorem main :
    ∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E],
      (∀ x : E, ‖SeparationQuotient.mk x‖ = ‖x‖) ∧
      (∀ q : SeparationQuotient E, ‖q‖ = 0 ↔ q = 0) ∧
      (∀ x y : E, SeparationQuotient.mk x = SeparationQuotient.mk y ↔ ‖x - y‖ = 0) ∧
      IsClosed {x : E | ‖x‖ = 0} ∧
      (∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F) (C : ℝ),
        0 ≤ C → (∀ x : E, ‖f x‖ ≤ C * ‖x‖) →
        ∃! g : SeparationQuotient E →ₗ[ℝ] F,
          (∀ x : E, g (SeparationQuotient.mk x) = f x) ∧
          (∀ q : SeparationQuotient E, ‖g q‖ ≤ C * ‖q‖)) := by
  sorry

end OMA.S_mo_339089
