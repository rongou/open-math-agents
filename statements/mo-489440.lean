import Mathlib.Computability.Primrec.Basic

/-!
# Are there natural statements in primitive recursive arithmetic with only bounded quantifiers that are true but not provable?

Source: https://mathoverflow.net/questions/489440
Credit: @yhay81

The question discusses Goodstein's "logic-free" Primitive Recursive Arithmetic (PRA),
where statements are equations `f(n) = 0` of primitive recursive functions (`0` = true,
nonzero = false) and bounded quantifiers are expressed via primitive recursion, and
Comment [4] notes that bounded-quantifier / `Π⁰₁` statements are uniformly representable
as universal equations `∀ n, f n = 0` for a single primitive recursive function `f`.

We formalize Goodstein's primitive recursive bounded quantifiers (`bAll` via iterated
sum and `bEx` via iterated product) and prove:
1. For any binary primitive recursive function `g : ℕ → ℕ → ℕ`, both `bAll g` and `bEx g`
   are binary primitive recursive (`Primrec₂`), and for all `x, n : ℕ`:
   `bAll g x n = 0 ↔ ∀ i < n, g x i = 0` and `bEx g x n = 0 ↔ ∃ i < n, g x i = 0`.
2. Any `Π⁰₁` statement `∀ x y, g x y = 0` (with `Primrec₂ g`) is equivalent to a
   single unary PRA equation `∀ n, f n = 0` for a primitive recursive `f : ℕ → ℕ`.
-/

namespace OMA.S_mo_489440

/-- Bounded universal quantifier in Goodstein's PRA (`0` = true): `∑_{i < n} g x i`. -/
def bAll (g : ℕ → ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bAll g x n + g x n

/-- Bounded existential quantifier in Goodstein's PRA (`0` = true): `∏_{i < n} g x i`. -/
def bEx (g : ℕ → ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => bEx g x n * g x n

theorem main :
    (∀ g : ℕ → ℕ → ℕ, Primrec₂ g →
        Primrec₂ (bAll g) ∧
        Primrec₂ (bEx g) ∧
        (∀ x n : ℕ, bAll g x n = 0 ↔ ∀ i < n, g x i = 0) ∧
        (∀ x n : ℕ, bEx g x n = 0 ↔ ∃ i < n, g x i = 0)) ∧
    (∀ g : ℕ → ℕ → ℕ, Primrec₂ g →
        ∃ f : ℕ → ℕ, Primrec f ∧ ((∀ x y : ℕ, g x y = 0) ↔ ∀ n : ℕ, f n = 0)) := by
  sorry

end OMA.S_mo_489440
