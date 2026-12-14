import OMAStatements.S_mo_478518

-- Zeros: rewrite lam as exp (log lam) and use Complex.exp_eq_one_iff; step: c d = k and 1/c = j d force j k = 1, and k = -1 is ruled out by the sign of d.im.
theorem OMA.solution : type_of% @OMA.S_mo_478518.main := by
  refine ⟨fun q hq lam hlam => ?_, fun n => by cases n <;> simp [Polynomial.smul_eq_C_mul]; ring⟩
  intro a c
  have hL : (Real.log q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
  have hc : c ≠ 0 := by simp [c, hL]
  refine Iff.mpr (and_iff_left_of_imp fun hf d hdi hd => ?_) fun s => ?_
  · obtain ⟨k, hk⟩ := (hf _).1 ((hd (a + d)).2 ⟨1, by simp⟩)
    obtain ⟨j, hj⟩ := (hd _).1 ((hf (a + c⁻¹)).2 ⟨1, by simp [hc]⟩)
    simp at hk hj
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' (by exact_mod_cast (by linear_combination -j * hk - c * hj + mul_inv_cancel₀ hc : (j * k : ℂ) = 1))
    · exact inv_eq_of_mul_eq_one_left (by simpa using hk)
    simp only [c] at hk
    field_simp at hk
    simp [Complex.ext_iff] at hk
    nlinarith [mul_pos (Real.log_pos hq) hdi, Real.pi_pos]
  rw [← Complex.exp_log hlam, ← Complex.exp_add, sub_eq_zero, eq_comm, ← inv_eq_one, ← Complex.exp_neg, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  simp only [c, a]
  field_simp
  ring_nf
