import OMAStatements.S_mo_209414

open OMA.S_mo_209414

theorem OMA.solution : type_of% @OMA.S_mo_209414.main := by
  constructor
  · intro g hg
    have hgreen : ∀ b : ℝ × ℝ, GreenIdentity g b := by
      intro b f hf
      rcases hf with ⟨hf, _, _, hdf0, hdf1⟩
      have hdf_cont : ContDiff ℝ 1 (deriv f) := by
        have hf' : ContDiff ℝ ((1 : ℕ) + 1) f := by
          norm_num
          exact hf
        exact (contDiff_succ_iff_deriv.mp hf').2.2
      have hdf2_cont : Continuous (deriv (deriv f)) :=
        hdf_cont.continuous_deriv (by norm_num)
      have hdg_cont : Continuous (deriv g) :=
        hg.continuous_deriv (by norm_num)
      have hprod : ∀ x : ℝ, HasDerivAt (fun y => deriv f y * g y)
          (deriv (deriv f) x * g x + deriv f x * deriv g x) x := by
        intro x
        exact ((hdf_cont.differentiable (by norm_num) x).hasDerivAt).mul
          ((hg.differentiable (by norm_num) x).hasDerivAt)
      have hcont : Continuous (fun x =>
          deriv (deriv f) x * g x + deriv f x * deriv g x) :=
        (hdf2_cont.mul hg.continuous).add (hdf_cont.continuous.mul hdg_cont)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := 1)
        (f := fun y => deriv f y * g y)
        (f' := fun x => deriv (deriv f) x * g x + deriv f x * deriv g x)
        (fun x _ => hprod x) (hcont.intervalIntegrable 0 1)
      have hzero : (∫ x in (0 : ℝ)..1,
          deriv f x * deriv g x + deriv (deriv f) x * g x) = 0 := by
        simpa [hdf0, hdf1, add_comm] using h
      simp [hdf0, hdf1, hzero]
    exact ⟨hgreen, (0, 0), (1, 0), by norm_num, hgreen _, hgreen _⟩
  · intro N hN
    rintro ⟨C, hC, hbound⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
    let u : ℝ → ℝ := fun x => x ^ n
    have hu : ContDiff ℝ ⊤ u := by
      simpa [u] using
        (contDiff_id.pow n : ContDiff ℝ ⊤ (fun x : ℝ => x ^ n))
    have hInt : (∫ x in (0 : ℝ)..1, (u x) ^ 2) =
        (2 * (n : ℝ) + 1)⁻¹ := by
      have hfun : (fun x : ℝ => (u x) ^ 2) = fun x : ℝ => x ^ (2 * n) := by
        funext x
        simp only [u]
        rw [← pow_mul, Nat.mul_comm]
      rw [hfun, integral_pow]
      norm_num [Nat.cast_add, Nat.cast_mul]
    have hI_nonneg : 0 ≤ (∫ x in (0 : ℝ)..1, (u x) ^ 2) := by
      rw [hInt]
      positivity
    have hb := hbound u hu
    have hNu := hN u hu
    have hNu' : C * N u ≤ C * Real.sqrt (∫ x in (0 : ℝ)..1, (u x) ^ 2) :=
      mul_le_mul_of_nonneg_left hNu hC
    have hu1 : |u 1| = 1 := by
      simp [u]
    have h_one : 1 ≤ C * Real.sqrt (∫ x in (0 : ℝ)..1, (u x) ^ 2) := by
      rw [hu1] at hb
      exact hb.trans hNu'
    have hCS0 : 0 ≤ C * Real.sqrt (∫ x in (0 : ℝ)..1, (u x) ^ 2) :=
      mul_nonneg hC (Real.sqrt_nonneg _)
    have hprod : 0 ≤
        (C * Real.sqrt (∫ x in (0 : ℝ)..1, (u x) ^ 2) - 1) *
          (C * Real.sqrt (∫ x in (0 : ℝ)..1, (u x) ^ 2) + 1) :=
      mul_nonneg (sub_nonneg.mpr h_one) (add_nonneg hCS0 zero_le_one)
    have h_one_sq : (1 : ℝ) ≤
        (C * Real.sqrt (∫ x in (0 : ℝ)..1, (u x) ^ 2)) ^ 2 := by
      nlinarith [hprod]
    have hSsq : (Real.sqrt (∫ x in (0 : ℝ)..1, (u x) ^ 2)) ^ 2 =
        (∫ x in (0 : ℝ)..1, (u x) ^ 2) :=
      Real.sq_sqrt hI_nonneg
    have hCsquare :
        (C * Real.sqrt (∫ x in (0 : ℝ)..1, (u x) ^ 2)) ^ 2 =
          C ^ 2 / (2 * (n : ℝ) + 1) := by
      rw [mul_pow, hSsq, hInt]
      ring
    have hApos : 0 < 2 * (n : ℝ) + 1 := by
      positivity
    have hnA : C ^ 2 < 2 * (n : ℝ) + 1 := by
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith
    rw [hCsquare] at h_one_sq
    have hAC : 2 * (n : ℝ) + 1 ≤ C ^ 2 := by
      have h := (le_div_iff₀ hApos).mp h_one_sq
      nlinarith
    exact (not_le_of_gt hnA) hAC
