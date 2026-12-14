import OMAStatements.S_oeis_a302334

/-!
Split the lower and upper second-difference bounds in OEIS A302334 into H1 and H2.
-/

namespace OMA.R_oeis_a302334_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    -2 ≤ (OMA.S_oeis_a302334.a (n + 2) : ℤ) - 2 * (OMA.S_oeis_a302334.a (n + 1) : ℤ) + (OMA.S_oeis_a302334.a n : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (OMA.S_oeis_a302334.a (n + 2) : ℤ) - 2 * (OMA.S_oeis_a302334.a (n + 1) : ℤ) + (OMA.S_oeis_a302334.a n : ℤ) ≤ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302334.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a302334_R1
