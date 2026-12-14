import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R4.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R4.H2.R2.H2.R1
-- H1 := for L >= 19 the admissible exponents s have a largest element.
-- Proof: every good t has t <= v + 1, so the set is bounded; s = log2 (L+1) is good by Legendre's
-- formula v = L - (binary digit sum of L) >= L - log2 L - 1, and 3 log2 L + 2 <= L for L >= 19.

namespace OMA.ST0E396

lemma three_mul_add_two_le (l : ℕ) (hl : 4 ≤ l) : 3 * l + 2 ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have h3 : 3 ≤ 2 ^ l := by
      have : 2 ^ 4 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
      omega
    rw [pow_succ]
    omega

lemma digit_sum_two_le (L : ℕ) (hL : L ≠ 0) : (Nat.digits 2 L).sum ≤ Nat.log 2 L + 1 := by
  rw [← Nat.length_digits 2 L (by norm_num) hL]
  have : ∀ d ∈ Nat.digits 2 L, d ≤ 1 := by
    intro d hd
    have := Nat.digits_lt_base (by norm_num : 1 < 2) hd
    omega
  simpa using List.sum_le_card_nsmul (Nat.digits 2 L) 1 this

lemma legendre_two (L : ℕ) : L.factorial.factorization 2 + (Nat.digits 2 L).sum = L := by
  have h := @sub_one_mul_padicValNat_factorial 2 ⟨Nat.prime_two⟩ L
  rw [Nat.factorization_def _ Nat.prime_two]
  have hle := Nat.digit_sum_le 2 L
  simp only [show (2 : ℕ) - 1 = 1 from rfl, one_mul] at h
  omega

end OMA.ST0E396

open OMA.ST0E396 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2_H2_R1.H1 := by
  intro L hL
  classical
  intro v good
  have hL0 : L ≠ 0 := by omega
  -- every good exponent is bounded by v + 1
  have hbound : ∀ t, good t → t ≤ v + 1 := by
    intro t ht
    have := ht.2.1
    omega
  -- the smallest candidate is good
  set l := Nat.log 2 L with hl
  have hl1 : 2 ^ l ≤ L := Nat.pow_log_le_self 2 hL0
  have hl2 : L < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
  set s := Nat.log 2 (L + 1) with hs
  have hs1 : 2 ^ s ≤ L + 1 := Nat.pow_log_le_self 2 (by omega)
  have hs2 : s ≤ l + 1 := by
    have : 2 ^ s ≤ 2 ^ (l + 1) := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hv : v + (Nat.digits 2 L).sum = L := legendre_two L
  have hS := digit_sum_two_le L hL0
  have h3l : 3 * l + 2 ≤ L := by
    by_cases h : l ≤ 5
    · omega
    · have := three_mul_add_two_le l (by omega)
      omega
  have hgood : good s := by
    refine ⟨le_refl _, by omega, ?_, ?_⟩
    · have hle : l + 1 ≤ v - (s - 1) := by omega
      calc L < 2 ^ (l + 1) := hl2
        _ ≤ 2 ^ (v - (s - 1)) := Nat.pow_le_pow_right (by norm_num) hle
    · apply Nat.dvd_factorial
      · have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        have : 2 ≤ 2 ^ s := by
          have hs0 : 1 ≤ s := by
            have : 2 ^ 1 ≤ L + 1 := by omega
            exact Nat.le_log_of_pow_le (by norm_num) this
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs0
        omega
      · omega
  have hex : ∃ t, good t := ⟨s, hgood⟩
  refine ⟨Nat.findGreatest good (v + 1), ?_, ?_⟩
  · exact Nat.findGreatest_spec (hbound s hgood) hgood
  · intro t ht
    exact Nat.le_findGreatest (hbound t ht) ht
