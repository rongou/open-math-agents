import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H3_R1

/-! A telescoping reciprocal bound forces a small base of exponent one. -/
open scoped BigOperators

private lemma loss_bound (s : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ t, 0 ≤ x t) :
    1 - ∏ t ∈ s, (x t / (1 + x t)) ≤ ∑ t ∈ s, 1 / (1 + x t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    have hp : ∏ j ∈ s, (x j / (1 + x j)) ≤ 1 :=
      Finset.prod_le_one (fun j _ => by positivity [hx j])
        (fun j _ => (div_le_one (by linarith [hx j])).2 (by linarith))
    have hd : 0 < 1 + x t := by linarith [hx t]
    have he : x t / (1 + x t) = 1 - 1 / (1 + x t) := by field_simp; ring
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 1 / (1 + x t) by positivity)]

private lemma tail_bound (s : Finset ℕ) :
    (∑ t ∈ s, (if 7 ≤ t then 1 / ((t : ℚ) * (t - 1)) else 0)) ≤ 1 / 6 := by
  let w (t : ℕ) : ℚ := if 7 ≤ t then 1 / ((t : ℚ) * (t - 1)) else 0
  have h (n : ℕ) : (∑ t ∈ Finset.range (7 + n), w t) = 1 / 6 - 1 / (6 + n) := by
    induction n with
    | zero =>
      have hz : ∀ t ∈ Finset.range 7, w t = 0 := by
        intro t ht
        simp [w, Nat.not_le.mpr (Finset.mem_range.mp ht)]
      simp [Finset.sum_eq_zero hz]
    | succ n ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, ih]
      simp only [w, Nat.le_add_right, if_true, Nat.cast_add, Nat.cast_ofNat, Nat.cast_succ]
      have h₁ : (7 : ℚ) + n - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℚ) n]
      field_simp
      <;> ring
  let n := s.sup id
  have hs : s ⊆ Finset.range (7 + n) := by
    intro t ht
    have hl : t ≤ n := Finset.le_sup (f := id) ht
    exact Finset.mem_range.mpr (by omega)
  change (∑ t ∈ s, w t) ≤ _
  calc
    _ ≤ ∑ t ∈ Finset.range (7 + n), w t := Finset.sum_le_sum_of_subset_of_nonneg hs (by
      intro t ht _
      dsimp [w]
      split_ifs with ha
      · have : (7 : ℚ) ≤ t := by exact_mod_cast ha
        exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith))
      · rfl)
    _ ≤ _ := by rw [h]; linarith [show 0 ≤ (1 : ℚ) / (6 + n) by positivity]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H3_R1.H1 := by
  intro s e he2 hbase hpos heq
  by_contra hno
  let k := (s.filter (fun t => e t = 1)).card
  let x (t : ℕ) : ℚ := (t : ℚ) ^ e t
  have hx (t : ℕ) : 0 ≤ x t := by dsimp [x]; positivity
  have he : (∏ t ∈ s, (1 + x t)) = 2 * ∏ t ∈ s, x t := by dsimp [x]; exact_mod_cast heq
  have hp : 0 < ∏ t ∈ s, x t := Finset.prod_pos (by
    intro t ht
    have ht0 : 0 < t := by by_cases ha : t = 2 <;> first | omega | exact lt_of_lt_of_le (by decide : 0 < 7) (hbase t ht ha)
    dsimp [x]
    positivity)
  have hl := loss_bound s x hx
  rw [Finset.prod_div_distrib, he] at hl
  have hr : (∏ t ∈ s, x t) / (2 * ∏ t ∈ s, x t) = 1 / 2 := by field_simp
  rw [hr] at hl
  have hub := Finset.sum_le_sum (s := s) (f := fun t => 1 / (1 + x t))
    (g := fun t => (if t = 2 then (1 : ℚ) / 16 else 0) +
      (if e t = 1 then 1 / (4 * (k : ℚ) + 1) else 0) +
      (if 7 ≤ t then 1 / ((t : ℚ) * (t - 1)) else 0)) (by
      intro t ht
      have hd : 0 < 1 + x t := by linarith [hx t]
      by_cases h2 : t = 2
      · subst t
        have hh : (16 : ℚ) ≤ x 2 := by
          change (2 : ℚ)^4 ≤ 2 ^ e 2
          exact pow_le_pow_right₀ (by norm_num) he2
        simp [show e 2 ≠ 1 by omega]
        apply inv_anti₀ (by norm_num : (0 : ℚ) < 16)
        linarith
      have hb := hbase t ht h2
      have hb' : (7 : ℚ) ≤ t := by exact_mod_cast hb
      have hden : 0 < (t : ℚ) * (t - 1) := mul_pos (by linarith) (by linarith)
      simp only [h2, if_false, hb, if_true, zero_add]
      by_cases h1 : e t = 1
      · have hk : 4 * k < t := Nat.lt_of_not_ge (fun hle => hno ⟨t, ht, h1, hle⟩)
        have hk' : (4 : ℚ) * k < t := by exact_mod_cast hk
        simp only [h1, if_true, x, pow_one]
        apply le_add_of_le_of_nonneg _ (by positivity)
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      · simp only [h1, if_false, zero_add]
        have hh : (t : ℚ)^2 ≤ x t := pow_le_pow_right₀ (by linarith) (by have := hpos t ht; omega)
        apply one_div_le_one_div_of_le hden
        nlinarith)
  simp only [Finset.sum_add_distrib] at hub
  have htwo : (∑ t ∈ s, (if t = 2 then (1 : ℚ) / 16 else 0)) ≤ 1 / 16 := by
    simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have hone : (∑ t ∈ s, (if e t = 1 then (1 : ℚ) / (4 * k + 1) else 0)) ≤ 1 / 4 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    change (k : ℚ) * (1 / (4 * k + 1)) ≤ _
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith [tail_bound s]
