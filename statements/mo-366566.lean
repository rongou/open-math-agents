import Mathlib.Init

/-!
# The Return of Graham Arithmetics: adding induction up to g_64

Source: https://mathoverflow.net/questions/366566
Credit: @yhay81

The question asks about extending Robinson arithmetic `Q` (plus tetration) with
bounded induction up to a fixed numeral `N` (such as Graham's number `g_64`):
`P(0) ∧ (∀ x, P(x) → P(S x)) → ∀ x, x < N̄ → P(x)`.
Emil Jeřábek's Comment [2] observes that for every fixed concrete numeral `N`,
bounded induction up to `N̄` is already provable directly from the basic order
axioms of Robinson arithmetic (without any induction schema).

We formalize this directly: for any structure `(M, zero, succ, lt)` satisfying
only Robinson's two order axioms `∀ x, ¬ lt x zero` and
`∀ x y, lt x (succ y) ↔ lt x y ∨ x = y`, bounded induction up to the `N`-th
numeral `numeral zero succ N` holds for every `N : Nat` and every predicate
`P : M → Prop`.
-/

namespace OMA.S_mo_366566

/-- The `n`-th numeral `S^n(0)` in a structure `(M, zero, succ)`. -/
def numeral {M : Type} (zero : M) (succ : M → M) : Nat → M
  | 0 => zero
  | n + 1 => succ (numeral zero succ n)

theorem main :
    ∀ (M : Type) (zero : M) (succ : M → M) (lt : M → M → Prop),
      (∀ x : M, ¬ lt x zero) →
      (∀ x y : M, lt x (succ y) ↔ lt x y ∨ x = y) →
      ∀ (N : Nat) (P : M → Prop),
        P zero →
        (∀ x : M, P x → P (succ x)) →
        ∀ x : M, lt x (numeral zero succ N) → P x := by
  sorry

end OMA.S_mo_366566
