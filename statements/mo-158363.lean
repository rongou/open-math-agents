import Mathlib.Algebra.Module.Projective

/-!
# Modules with no nonzero linear functional have no nonzero projective direct summands

Source: https://mathoverflow.net/questions/158363 (question body, condition (2')).
Credit: @yhay81

The question notes in condition (2') that if a module $M$ over a ring $R$ admits no nonzero
linear functional $M \to R$, then no nonzero projective submodule $P \le M$ can be a direct
summand of $M$. Here a direct summand is expressed via a complementary submodule
`IsCompl P Q` in `Submodule R M`, and projectivity via `Module.Projective R P`.

Not stated here: the existence of Mittag-Leffler non-strictly Mittag-Leffler modules over
von Neumann regular rings and the choiceless ZF vector space examples mentioned in the
question.
-/

namespace OMA.S_mo_158363

theorem main :
    ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M],
      (∀ f : M →ₗ[R] R, f = 0) →
      ∀ (P Q : Submodule R M), P ≠ ⊥ → Module.Projective R P → ¬ IsCompl P Q := by
  sorry

end OMA.S_mo_158363
