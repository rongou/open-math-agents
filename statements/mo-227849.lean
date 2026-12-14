import Mathlib.Data.Countable.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Hom.Basic

/-!
# Cantor's theorem: every countable linear order embeds into `ℚ`

Source: https://mathoverflow.net/questions/227849 (question body of unanswered question).

The question introduces the universality of the surreal number line for class-sized linear
orders as the class-analogue of Cantor's theorem for countable linear orders: every countable
linear order embeds into the rational line $(\mathbb{Q}, \le)$ via the "forth" part of Cantor's
back-and-forth construction.

Here a countable linear order is a type `α` equipped with `[LinearOrder α] [Countable α]`, and
an order-embedding into `ℚ` is an element of `α ↪o ℚ` (`OrderEmbedding α ℚ`).

Credit: @yhay81

Not stated here: the surreal number line $\mathbf{No}$, its class-sized universality principle
`UNo`, and the open question of whether `UNo` is a weak global choice principle.
-/

namespace OMA.S_mo_227849

/-- Every countable linear order admits an order-embedding into `(ℚ, ≤)`. -/
theorem main :
    ∀ (α : Type*) [LinearOrder α] [Countable α], Nonempty (α ↪o ℚ) := by
  sorry

end OMA.S_mo_227849
