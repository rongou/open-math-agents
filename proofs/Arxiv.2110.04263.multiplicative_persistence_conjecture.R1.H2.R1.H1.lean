import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1

-- Step Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H2.R1
-- Credit: @ryanchard

open Arxiv.«2110.04263»

lemma dp_pos_eq (n : ℕ) (hn : 0 < n) : digitProduct n = (Nat.digits 10 n).prod := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

lemma dp_ten_mul (j : ℕ) : digitProduct (10 * j) = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  · rw [dp_pos_eq _ (by omega), Nat.digits_def' (by norm_num) (by omega)]
    simp

lemma iter_zero (n : ℕ) : digitProduct^[n] 0 = 0 := Function.iterate_fixed rfl n

theorem OMA.solution : OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1.H1 := by
  intro h b c d
  set x := 3 ^ b * 5 ^ (c + 1) * 7 ^ d with hx
  have hodd : Odd x := by
    rw [hx]; exact ((Odd.pow (by decide)).mul (Odd.pow (by decide))).mul (Odd.pow (by decide))
  have h5 : 5 ∣ x := by
    rw [hx]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 5 (by omega)) _) _
  have hmod : x % 10 = 5 := by
    obtain ⟨t, ht⟩ := hodd; omega
  by_cases hq : x / 10 = 0
  · have : x = 5 := by omega
    rw [this]
    have : digitProduct 5 = 5 := rfl
    rw [Function.iterate_fixed this]; norm_num
  · have hx10 : 10 ≤ x := by omega
    have hdx : digitProduct x = 5 * digitProduct (x / 10) := by
      rw [dp_pos_eq _ (by omega), Nat.digits_def' (by norm_num) (by omega), List.prod_cons, hmod,
        dp_pos_eq _ (by omega)]
    rw [Function.iterate_succ_apply, hdx]
    have hne : 1 ≤ b ∨ 1 ≤ c ∨ 1 ≤ d := by
      by_contra hc
      have hb : b = 0 := by omega
      have hc' : c = 0 := by omega
      have hd : d = 0 := by omega
      subst hb hc' hd
      simp [hx] at hq
    rcases Nat.even_or_odd (digitProduct (x / 10)) with ⟨e, he⟩ | ho
    · rw [he, show 5 * (e + e) = 10 * e by ring, Function.iterate_succ_apply, dp_ten_mul, iter_zero]
      norm_num
    · exact h b c d hne ho
