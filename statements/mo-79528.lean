import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Embedding of relatively free groups of bigger rank into ones of smaller rank (abelian case)

Source: https://mathoverflow.net/questions/79528 (question body).

The question asks in which varieties of groups a relatively free group of larger (finite or
countable) rank embeds into one of smaller rank, and notes: "On the other hand, this is not so
for solvable or nilpotent varieties."

Conventions: For the variety of abelian groups (which is both nilpotent of class 1 and solvable of
derived length 1), the relatively free group of finite rank `n` is `ℤ^n`, modeled here as the
additive group `Fin n → ℤ` with group homomorphisms as `AddMonoidHom` (`→+`).

Credit: @yhay81

Not stated here: higher-class nilpotent or higher-derived-length solvable varieties, countable
ranks, the positive examples mentioned in the question (the variety of all groups and Burnside
varieties), and the open classification question.
-/

namespace OMA.S_mo_79528

/-- For natural numbers `m > n`, there is no injective additive group homomorphism from
`Fin m → ℤ` to `Fin n → ℤ`. -/
theorem main :
    ∀ m n : ℕ, n < m → ¬ ∃ f : (Fin m → ℤ) →+ (Fin n → ℤ), Function.Injective f := by
  sorry

end OMA.S_mo_79528
