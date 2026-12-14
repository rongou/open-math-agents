import OMAReductions.R_oeis_a394431_R1

open OMA.S_oeis_a394431

/- Writing n = c*q+r gives digit sum at most r+q. Since q ≥ 1,
(c-2)*q ≥ c-2, so 2*(r+q) ≤ n+1. The proposed base attains this bound. -/
theorem OMA.solution : OMA.R_oeis_a394431_R1.H1 := by
  intro n hn
  refine ⟨by omega, by omega, fun c hc hcn => ?_⟩
  have hb : 1 < n / 2 + 1 := by omega
  have hq : n / (n / 2 + 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hm := Nat.div_add_mod n (n / 2 + 1)
  rw [hq, mul_one] at hm
  unfold ds
  rw [Nat.digits_eq_cons_digits_div hc (by omega), Nat.digits_eq_cons_digits_div hb (by omega),
    hq, Nat.digits_of_lt _ _ one_ne_zero hb]
  simp only [List.sum_cons, List.sum_nil]
  have hs := Nat.digit_sum_le c (n / c)
  have hr := Nat.mod_lt n (by omega : 0 < c)
  have hd := Nat.div_add_mod n c
  have hq' : 1 ≤ n / c := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h := Nat.mul_le_mul_left (c - 2) hq'
  rw [mul_one, Nat.sub_mul] at h
  have hle := Nat.mul_le_mul_right (n / c) (show 2 ≤ c by omega)
  omega
