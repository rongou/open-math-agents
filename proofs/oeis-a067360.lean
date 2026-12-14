import OMAStatements.S_oeis_a067360

open Real OMA.S_oeis_a067360 in
theorem OMA.solution : type_of% @OMA.S_oeis_a067360.main := by
  set t := arctan (1 / 4)
  have q : cos t ^ 2 = 16 / 17 := by rw [cos_sq_arctan]; norm_num
  have hs : sin t = 1 / 4 * cos t := by rw [sin_arctan, cos_arctan]; ring
  let c (n : ℕ) : ℝ := 17 ^ n * cos (2 * n * t)
  have s (n : ℕ) : a (n + 1) = 15 * a n + 8 * c n ∧ c (n + 1) = 15 * c n - 8 * a n := by
    simp only [a, c]
    push_cast
    rw [show 2 * (n + 1 : ℝ) * t = 2 * n * t + 2 * t by ring, sin_add, cos_add,
      sin_two_mul, cos_two_mul, hs]
    generalize 2 * (n : ℝ) * t = x
    exact ⟨by linear_combination 17 ^ n * (34 * sin x + 17 / 2 * cos x) * q,
      by linear_combination 17 ^ n * (34 * cos x - 17 / 2 * sin x) * q⟩
  have P (e : ℂ) (he : e ^ 2 = -1) (n : ℕ) : (15 + 8 * e) ^ n = c n + a n * e := by
    induction n with
    | zero => simp [a, c]
    | succ n ih =>
      rw [pow_succ, ih, (s n).1, (s n).2]; push_cast; linear_combination 8 * (a n) * he
  constructor
  · rintro (_ | _ | n) hn <;> try omega
    show a (n + 2) = 30 * a (n + 1) - 289 * a n
    linarith [(s n).1, (s n).2, (s (n + 1)).1]
  · intro n _
    rw [sub_eq_add_neg (15 : ℂ), ← mul_neg, P _ (by simp), P _ Complex.I_sq]
    linear_combination (a n) * Complex.I_sq
