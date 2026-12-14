import OMAReductions.R_OeisA259667_conjecture_2_R1_H1_R2
import Mathlib
/-! `4^81 ≡ 1 (mod 3^5)`, so the last 5 ternary digits of `4^j` depend only on `j mod 81`; for each
listed residue one of them is `2` (one kernel computation). -/
lemma OMA.P89A259667.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 3 ^ i → x / 3 ^ i % 3 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 3 ^ (i + 1) = x / 3 / 3 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 3) hx)

lemma OMA.P89A259667.period (P M q r : ℕ) (h : 4 ^ P % M = 1) : 4 ^ (P * q + r) % M = 4 ^ r % M := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show P * (q + 1) + r = (P * q + r) + P by ring, pow_add, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]

theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R1_H1_R2.H1 := by
  intro j hj _ hr
  have ht : 4 ^ j % 243 = 4 ^ (j % 81) % 243 := by
    conv_lhs => rw [← Nat.div_add_mod j 81]
    exact OMA.P89A259667.period 81 243 _ _ (by decide +kernel)
  have hbig : 243 ≤ 4 ^ j :=
    le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  obtain ⟨i, hi, hd⟩ := (by decide +kernel : ∀ r ∈ ([2, 3, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 34, 35, 38, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80] : List ℕ),
    ∃ i < 5, 4 ^ r % 243 / 3 ^ i % 3 = 2) _ hr
  generalize 4 ^ j = x at ht hbig
  generalize 4 ^ (j % 81) = y at ht hd
  have h3 : 3 ^ i ≤ x := le_trans (Nat.pow_le_pow_right (by norm_num) hi.le) (by norm_num; omega)
  have key : x / 3 ^ i % 3 = 2 := by interval_cases i <;> norm_num at hd ⊢ <;> omega
  have := OMA.P89A259667.digit i x (Nat.div_pos h3 (by positivity))
  rwa [key] at this
