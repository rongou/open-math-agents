import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R5

theorem Q1 (e : ℕ → ℕ) (k : ℕ) : ∀ R : Finset ℕ, (∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q ∧ q < 2*k+4) →
    ∏ q ∈ R, (1 + 1/((q ^ e q : ℕ) : ℚ)) ≤ (8*k+14)/(7*k+14) := by
  induction k with
  | zero =>
    intro R h
    rw [Finset.prod_eq_one fun q hq => by obtain ⟨-, a, -, b⟩ := h q hq; omega]
    norm_num
  | succ k ih =>
    intro R h
    have H : ∀ q ∈ R, q ≠ 2*k+5 → q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q ∧ q < 2*k+4 := fun q hq hn => by
      obtain ⟨a, b, c, d⟩ := h q hq
      exact ⟨a, b, c, by have := a.eq_two_or_odd; omega⟩
    refine le_trans ?_ (le_of_eq (by push_cast; field_simp; ring :
      (1 + 1/(((k:ℚ)+3)*(4*k+7))) * ((8*k+14)/(7*k+14)) = (8*((k+1:ℕ):ℚ)+14)/(7*((k+1:ℕ):ℚ)+14)))
    by_cases hm : 2*k+5 ∈ R
    · rw [← Finset.mul_prod_erase R _ hm]
      gcongr
      · exact_mod_cast (by nlinarith : (k+3)*(4*k+7) ≤ (2*k+5)^2).trans
          (Nat.pow_le_pow_right (by omega) (h _ hm).2.2.1)
      · exact ih _ fun q hq => H q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
    · exact (ih R fun q hq => H q hq (by rintro rfl; exact hm hq)).trans
        (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))

theorem Q2 (p v : ℕ) (h : p.Prime ∧ 7 ≤ p ∧ p % 6 = 1) (hv : ∀ k, 2^k ∣ 1+p → k ≤ v) :
    1 + 1/(p:ℚ) ≤ (14/13)^v ∧
    1 + 1/(p:ℚ) ≤ (38/37)^v * (if p ∈ ({7,13}:Finset ℕ) then 37/35 else 1) := by
  obtain ⟨hp, h7, h6⟩ := h
  have h1 := hv 1 (by norm_num; omega)
  have h2 := fun h : p % 4 = 3 => hv 2 (by norm_num; omega)
  have h3 := fun h : p = 7 => hv 3 (by subst h; norm_num)
  have B1 := one_add_mul_le_pow (show (-2:ℚ) ≤ 1/13 by norm_num) v
  have B2 := one_add_mul_le_pow (show (-2:ℚ) ≤ 1/37 by norm_num) v
  norm_num at B1 B2
  rcases (by omega : p = 7 ∨ p = 13 ∨ p = 25 ∨ 37 ≤ p ∨ 19 ≤ p ∧ p % 4 = 3) with rfl|rfl|rfl|h|⟨h, h'⟩
  · have : (3:ℚ) ≤ v := by exact_mod_cast h3 rfl
    norm_num; constructor <;> linarith
  · have : (1:ℚ) ≤ v := by exact_mod_cast h1
    norm_num; constructor <;> linarith
  · norm_num at hp
  · have : (1:ℚ) ≤ v := by exact_mod_cast h1
    have := one_div_le_one_div_of_le (by norm_num) (show (37:ℚ) ≤ p by exact_mod_cast h)
    rw [if_neg (by simp; omega)]; constructor <;> linarith
  · have : (2:ℚ) ≤ v := by exact_mod_cast h2 h'
    have := one_div_le_one_div_of_le (by norm_num) (show (19:ℚ) ≤ p by exact_mod_cast h)
    rw [if_neg (by simp; omega)]; constructor <;> linarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R5.H1 := by
  refine ⟨fun R e h => ?_, fun S hS => ?_⟩
  · obtain ⟨n, hn⟩ := R.exists_nat_subset_range
    refine (Q1 e n R fun q hq => ⟨(h q hq).1, (h q hq).2.1, (h q hq).2.2, by have := Finset.mem_range.1 (hn hq); omega⟩).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℚ) n]
  · have K := fun p hp => Q2 p _ (hS p hp) fun k => (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1
    refine ⟨?_, fun hB => ?_⟩
    · rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod (fun p _ => by positivity) fun p hp => (K p hp).1
    · calc _ ≤ ∏ p ∈ S, ((38/37:ℚ)^(1+p).factorization 2 * (if p ∈ ({7,13}:Finset ℕ) then 37/35 else 1)) :=
            Finset.prod_le_prod (fun p _ => by positivity) fun p hp => (K p hp).2
        _ = (38/37)^(∑ p ∈ S, (1+p).factorization 2) * (37/35)^(S ∩ {7,13}).card := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_ite_mem, Finset.prod_const]
        _ ≤ (38/37)^15 * (37/35)^2 := mul_le_mul (pow_le_pow_right₀ (by norm_num) hB)
            (pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two))
            (by positivity) (by positivity)
        _ < 7056/4225 := by norm_num

