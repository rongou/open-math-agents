import FormalConjectures.OEIS.«157237»

/-!
# Reduction of the A157237 conjecture

`OeisA157237.conjecture` says that `a n = 0` exactly for `n` up to 15 and the eight listed larger
values. The equivalence splits into two independent halves: no other index has value zero, which
is a search over infinitely many `n`, and each of the listed indices really has value zero, which
is a finite computation. Neither half implies the other.
-/

namespace OMA.R_OeisA157237_conjecture_R1

open OeisA157237

/-- The search half: no index outside the list has value zero. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → a n = 0 →
  (n ≤ 15 ∨ n = 18 ∨ n = 21 ∨ n = 24 ∨ n = 51 ∨ n = 84 ∨ n = 1011 ∨ n = 59586)

/-- The computation half: the listed indices have value zero. -/
def H2 : Prop := ∀ n : ℕ, 0 < n →
  (n ≤ 15 ∨ n = 18 ∨ n = 21 ∨ n = 24 ∨ n = 51 ∨ n = 84 ∨ n = 1011 ∨ n = 59586) → a n = 0

theorem main : H1 → H2 → type_of% @OeisA157237.conjecture := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_OeisA157237_conjecture_R1
