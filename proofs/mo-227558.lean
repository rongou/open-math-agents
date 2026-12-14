import OMAStatements.S_mo_227558

open OMA.S_mo_227558 Real Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227558.main) := fun h => by
  set a := arccos (1 / √3)
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3p : 0 < √3 := sqrt_pos.2 (by norm_num)
  have hx1 : 1 / √3 < 1 := (div_lt_one h3p).2 (by nlinarith)
  have hx0 : (0 : ℝ) < 1 / √3 := by positivity
  have hc : cos a = 1 / √3 := cos_arccos (by linarith) hx1.le
  have hc2 : cos a ^ 2 = 1 / 3 := by rw [hc, div_pow, h3]; norm_num
  have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi (arccos_pos.2 hx1) (arccos_lt_pi.2 (by linarith))
  have e : 2 * π / 3 = π - π / 3 := by ring
  have t1 : cos (2 * π / 3) = -1 / 2 := by rw [e, cos_pi_sub, cos_pi_div_three]; norm_num
  have t2 : sin (2 * π / 3) = √3 / 2 := by rw [e, sin_pi_sub, sin_pi_div_three]
  let θ := ![0, 2 * π / 3, -(2 * π / 3), 0, 2 * π / 3, -(2 * π / 3)]
  let φ := ![a, a, a, π - a, π - a, π - a]
  obtain ⟨u, -, hu⟩ := (h θ φ).1 (by
    simp only [Fin.sum_univ_six, θ, φ]
    simp [cos_two_mul, sin_two_mul, t1, t2, cos_pi_sub, sin_pi_sub]
    constructorm* _ ∧ _; all_goals nlinarith [hc2])
  have h0 : sphPoint (θ 0) (φ 0) ∈ ({u 0, -u 0, u 1, -u 1, u 2, -u 2} : Set _) := hu ▸ ⟨0, rfl⟩
  have ⟨k, hk⟩ : -sphPoint (θ 0) (φ 0) ∈ range fun k => sphPoint (θ k) (φ k) := by
    rw [hu]; simp only [mem_insert_iff, mem_singleton_iff] at h0 ⊢
    rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 <;> simp [h0]
  have hx := congrArg (fun w => w 0) hk
  have hz := congrArg (fun w => w 2) hk
  fin_cases k <;> simp [sphPoint, θ, φ, t1, cos_pi_sub, sin_pi_sub] at hx hz <;> nlinarith

