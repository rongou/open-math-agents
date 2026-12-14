import FormalConjectures.OEIS.«251758»

/-!
# Reduction of the A251758 conjecture

`OeisA251758.conjecture` says that the least `x ≥ 2` with `a x = 8` is
`Nat.kthPrimorial 12 / Nat.kthPrimorial (Nat.primeCounting' 8)`. The `IsLeast` statement has two
halves: the value itself satisfies `2 ≤ x` and `a x = 8`, and no smaller `x` does. The first is a
computation at one value, the second is the search obligation over all smaller `x`, and neither
implies the other.
-/

namespace OMA.R_OeisA251758_conjecture_R1

open OeisA251758

/-- Attainment: the recorded value is at least two and has invariant eight. -/
def H1 : Prop :=
  2 ≤ Nat.kthPrimorial 12 / Nat.kthPrimorial (Nat.primeCounting' 8) ∧
    a (Nat.kthPrimorial 12 / Nat.kthPrimorial (Nat.primeCounting' 8)) = 8

/-- Minimality: no smaller `x ≥ 2` has invariant eight. -/
def H2 : Prop :=
  ∀ x : ℕ, 2 ≤ x → a x = 8 → Nat.kthPrimorial 12 / Nat.kthPrimorial (Nat.primeCounting' 8) ≤ x

theorem main : H1 → H2 → type_of% @OeisA251758.conjecture := by
  intro h1 h2
  exact ⟨h1, fun x hx => h2 x hx.1 hx.2⟩

end OMA.R_OeisA251758_conjecture_R1
