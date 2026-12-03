import OMAStatements.S_oeis_a087583

/-!
# oeis-a087583: finite prefix plus the tail

The greedy sequence of A087583 is forced: its first 16 terms are
`2, 3, 5, 11, 7, 29, 37, 103, 59, 271, 19, 107, 349, 127, 359, 157`,
with differences `1, 2, 6, 4, 22, 8, 66, 44, 212, 252, 88, 242, 222, 232, 202`.
Thus every positive even palindrome `r ≤ 252` already occurs, and this is
checked inside this file (`Finset.Icc 1 252`).

`H1` is the existence of a greedy listing whose first 16 terms are that forced prefix
(the infinite part of the conjecture). `H2` is the remaining coverage claim for
even palindromes `r > 252` for any greedy listing with that prefix.

-- Credit: @hafidh561
-/

namespace OMA.R_oeis_a087583_R1

open OMA.S_oeis_a087583

private lemma small (i : ℕ) (h0 : 0 < i) (hle : i ≤ 252) (he : Even i)
    (hp : (Nat.digits 10 i).reverse = Nat.digits 10 i) :
    i ∈ ({2, 4, 6, 8, 22, 44, 66, 88, 202, 212, 222, 232, 242, 252} : Finset ℕ) := by
  interval_cases i <;> first
    | decide
    | (exfalso; exact absurd he (by decide))
    | (exfalso; exact absurd hp (by decide))


def H1 : Prop :=
  ∃ a : ℕ → ℕ, IsGreedy a ∧ a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 11 ∧ a 4 = 7 ∧
    a 5 = 29 ∧ a 6 = 37 ∧ a 7 = 103 ∧ a 8 = 59 ∧ a 9 = 271 ∧ a 10 = 19 ∧
    a 11 = 107 ∧ a 12 = 349 ∧ a 13 = 127 ∧ a 14 = 359 ∧ a 15 = 157

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → a 0 = 2 → a 1 = 3 → a 2 = 5 → a 3 = 11 → a 4 = 7 →
    a 5 = 29 → a 6 = 37 → a 7 = 103 → a 8 = 59 → a 9 = 271 → a 10 = 19 →
    a 11 = 107 → a 12 = 349 → a 13 = 127 → a 14 = 359 → a 15 = 157 →
    ∀ r : ℕ, Even r → 0 < r → IsPalindrome r → 252 < r →
      ∃ k : ℕ, absDiff (a (k + 1)) (a k) = r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087583.main := by
  intro hH1 hH2
  obtain ⟨a, hg, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hH1
  have hd0 : absDiff (a 1) (a 0) = 1 := by simp [absDiff, h0, h1]
  have hd1 : absDiff (a 2) (a 1) = 2 := by simp [absDiff, h1, h2]
  have hd2 : absDiff (a 3) (a 2) = 6 := by simp [absDiff, h2, h3]
  have hd3 : absDiff (a 4) (a 3) = 4 := by simp [absDiff, h3, h4]
  have hd4 : absDiff (a 5) (a 4) = 22 := by simp [absDiff, h4, h5]
  have hd5 : absDiff (a 6) (a 5) = 8 := by simp [absDiff, h5, h6]
  have hd6 : absDiff (a 7) (a 6) = 66 := by simp [absDiff, h6, h7]
  have hd7 : absDiff (a 8) (a 7) = 44 := by simp [absDiff, h7, h8]
  have hd8 : absDiff (a 9) (a 8) = 212 := by simp [absDiff, h8, h9]
  have hd9 : absDiff (a 10) (a 9) = 252 := by simp [absDiff, h9, h10]
  have hd10 : absDiff (a 11) (a 10) = 88 := by simp [absDiff, h10, h11]
  have hd11 : absDiff (a 12) (a 11) = 242 := by simp [absDiff, h11, h12]
  have hd12 : absDiff (a 13) (a 12) = 222 := by simp [absDiff, h12, h13]
  have hd13 : absDiff (a 14) (a 13) = 232 := by simp [absDiff, h13, h14]
  have hd14 : absDiff (a 15) (a 14) = 202 := by simp [absDiff, h14, h15]
  refine ⟨a, hg, ?_⟩
  intro r he hr hp
  by_cases hle : r ≤ 252
  · have hmem : r ∈ ({2, 4, 6, 8, 22, 44, 66, 88, 202, 212, 222, 232, 242, 252} : Finset ℕ) :=
      small r hr hle he hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, hd1⟩
    · exact ⟨3, hd3⟩
    · exact ⟨2, hd2⟩
    · exact ⟨5, hd5⟩
    · exact ⟨4, hd4⟩
    · exact ⟨7, hd7⟩
    · exact ⟨6, hd6⟩
    · exact ⟨10, hd10⟩
    · exact ⟨14, hd14⟩
    · exact ⟨8, hd8⟩
    · exact ⟨12, hd12⟩
    · exact ⟨13, hd13⟩
    · exact ⟨11, hd11⟩
    · exact ⟨9, hd9⟩
  · exact hH2 a hg h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      r he hr hp (by omega)

end OMA.R_oeis_a087583_R1
