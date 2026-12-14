import OMAStatements.S_mo_349002

-- Robert Israel's triangle-inequality argument: https://mathoverflow.net/a/349004
-- At equality, z^m and 1 are on the same ray, which fixes z^m itself.
theorem OMA.solution : type_of% @OMA.S_mo_349002.main := by
  intro q hodd hq
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = m + 2 := ⟨q - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  let F (x : ℝ) := x ^ m * (x ^ 2 - 1)
  have hb : 1 ≤ F 2 := by
    dsimp [F]
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := m)]
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    (show ContinuousOn F _ by fun_prop) (show (1 : ℝ) ∈ Set.Icc (F 1) (F 2) from
      ⟨by norm_num [F], hb⟩)
  have hr1 : 1 < r := lt_of_le_of_ne hr.1 (by rintro rfl; norm_num [F] at he)
  change r ^ m * (r ^ 2 - 1) = 1 at he
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by linarith)
  have hc : (r : ℂ) ^ (m + 2) = (r : ℂ) ^ m + 1 := by
    exact_mod_cast (show r ^ (m + 2) = r ^ m + 1 by rw [pow_add]; linarith [he])
  refine ⟨r, hr1, by rw [hc]; ring, ?_⟩
  intro z hz hne
  by_contra! hrz
  have hroot : z ^ (m + 2) = z ^ m + 1 := by linear_combination hz
  have ht := norm_add_le (z ^ m) (1 : ℂ)
  rw [← hroot, norm_pow, norm_pow, norm_one, pow_add] at ht
  have hz_nonneg : 0 ≤ ‖z‖ ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ (hr1.le.trans hrz))
  have hle : ‖z‖ ^ 2 - 1 ≤ r ^ 2 - 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < r ^ m by positivity)
    calc
      r ^ m * (‖z‖ ^ 2 - 1) ≤ ‖z‖ ^ m * (‖z‖ ^ 2 - 1) := by gcongr
      _ ≤ r ^ m * (r ^ 2 - 1) := by rw [he]; linarith
  have hn : ‖z‖ = r := by nlinarith
  have hsame : SameRay ℝ (z ^ m) (1 : ℂ) := sameRay_iff_norm_add.mpr (by
    rw [← hroot, norm_pow, norm_pow, hn, norm_one, pow_add]
    linarith)
  have hp : z ^ m = (r : ℂ) ^ m := by
    simpa [norm_pow, hn, Complex.real_smul] using hsame.norm_smul_eq.symm
  have hbig : z ^ (m + 2) = (r : ℂ) ^ (m + 2) := by rw [hroot, hc, hp]
  have hsq : z ^ 2 = (r : ℂ) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero m hr0)
    rw [← hp, ← pow_add, hbig, pow_add, hp]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact hne h
  · rw [h, hodd.neg_pow] at hbig
    exact pow_ne_zero (m + 2) hr0 (by linear_combination -(1 / 2 : ℂ) * hbig)
