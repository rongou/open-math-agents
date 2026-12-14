import OMAReductions.R_Green95_green_95_variants_three_palindromes_R1_H2_R2

/-!
Every `n < g (g + 1)` is a sum of three base-`g` palindromes: write
`n = a (g + 1) + m` with `a = n / (g + 1) < g` and `m ≤ g`. Then `a (g + 1)` has base-`g`
digits `[a, a]` (or is `0`), and `m = min m (g - 1) + (m - min m (g - 1))` is a sum of two
digits, each a one-digit palindrome. For `g ≥ 5` the range `2 g ≤ n < 4 g` lies below `g (g + 1)`.
-/

namespace OMA.P_Green95_three_palindromes_R1_H2_R2_H2

theorem pal_lt (g d : ℕ) (hd : d < g) : Green95.IsPalindrome g d := by
  unfold Green95.IsPalindrome
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · simp
  · rw [Nat.digits_of_lt g d hpos.ne' hd]; rfl

theorem pal_rep (g a : ℕ) (hg : 2 ≤ g) (ha : a < g) : Green95.IsPalindrome g (a * (g + 1)) := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · simp [Green95.IsPalindrome]
  unfold Green95.IsPalindrome
  have h1 : a * (g + 1) = a + g * a := by ring
  rw [h1, Nat.digits_add g (by omega) a a ha (Or.inr hpos.ne'), Nat.digits_of_lt g a hpos.ne' ha]
  rfl

theorem three_pal (g n : ℕ) (hg : 2 ≤ g) (hn : n < g * (g + 1)) :
    ∃ p q r, Green95.IsPalindrome g p ∧ Green95.IsPalindrome g q ∧ Green95.IsPalindrome g r ∧
      p + q + r = n := by
  have ha : n / (g + 1) < g := (Nat.div_lt_iff_lt_mul (by omega)).mpr hn
  obtain ⟨q, m, hq, hm, hsum⟩ : ∃ q m, q < g ∧ m < g + 1 ∧ q * (g + 1) + m = n :=
    ⟨n / (g + 1), n % (g + 1), ha, Nat.mod_lt _ (by omega), Nat.div_add_mod' n (g + 1)⟩
  have hmin : min m (g - 1) + (m - min m (g - 1)) = m := by omega
  refine ⟨q * (g + 1), min m (g - 1), m - min m (g - 1), pal_rep g q hg hq,
    pal_lt g _ (by omega), pal_lt g _ (by omega), ?_⟩
  rw [add_assoc, hmin, hsum]

end OMA.P_Green95_three_palindromes_R1_H2_R2_H2

open OMA.P_Green95_three_palindromes_R1_H2_R2_H2 in
theorem OMA.solution : OMA.R_Green95_green_95_variants_three_palindromes_R1_H2_R2.H2 := by
  intro g hg n hgn hn
  exact three_pal g n (by omega) (by nlinarith)
