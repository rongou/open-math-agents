import FormalConjectures.OEIS.«60841»

/-!
# Reduction of the A60841 conjecture

`OeisA60841.conjecture1` says that the inverse determinant of the lcm matrix is an integer exactly
for the indices in `integerDetN`. The equivalence splits into two independent halves: no index
outside `integerDetN` can have integer inverse determinant, which is an exclusion over all `n`, and
each listed index really has one, which is a finite check. Neither half implies the other.
-/

namespace OMA.R_OeisA60841_conjecture1_R1

open OeisA60841

/-- The exclusion half: integer inverse determinant forces membership in `integerDetN`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ((lcmMatrix n).det)⁻¹.den = 1 → n ∈ integerDetN

/-- The check half: the listed indices have integer inverse determinant. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ∈ integerDetN → ((lcmMatrix n).det)⁻¹.den = 1

theorem main : H1 → H2 → type_of% @OeisA60841.conjecture1 := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_OeisA60841_conjecture1_R1
