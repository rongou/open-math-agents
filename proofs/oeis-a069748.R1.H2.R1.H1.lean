import OMAReductions.R_oeis_a069748_R1_H2_R1

/-! Step `oeis-a069748.R1.H2.R1.H1`: no decimal palindrome `k` with `10 ≤ k < 1000` and
last digit 9 has a palindromic cube.  Write `k = 10 * q + 9` with `1 ≤ q ≤ 99` and check
the 99 cases by kernel evaluation, split into two chunks. -/

namespace OMAW_a069748_h2h1

set_option maxRecDepth 100000 in
theorem chunk_lo : ∀ q : ℕ, 1 ≤ q → q < 50 →
    OMA.S_oeis_a069748.IsPalindrome10 (10 * q + 9) →
      ¬ OMA.S_oeis_a069748.IsPalindrome10 ((10 * q + 9) ^ 3) := by
  intro q h1 h2
  interval_cases q <;> (unfold OMA.S_oeis_a069748.IsPalindrome10; decide)

set_option maxRecDepth 100000 in
theorem chunk_hi : ∀ q : ℕ, 50 ≤ q → q < 100 →
    OMA.S_oeis_a069748.IsPalindrome10 (10 * q + 9) →
      ¬ OMA.S_oeis_a069748.IsPalindrome10 ((10 * q + 9) ^ 3) := by
  intro q h1 h2
  interval_cases q <;> (unfold OMA.S_oeis_a069748.IsPalindrome10; decide)

end OMAW_a069748_h2h1

theorem OMA.solution : OMA.R_oeis_a069748_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a069748_R1_H2_R1.H1
  intro k d hk10 hk1000 hend _hlen _hcube hpal
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, k = 10 * q + 9 := ⟨k / 10, by omega⟩
  rcases lt_or_ge q 50 with hq | hq
  · exact OMAW_a069748_h2h1.chunk_lo q (by omega) hq hpal
  · exact OMAW_a069748_h2h1.chunk_hi q hq (by omega) hpal
