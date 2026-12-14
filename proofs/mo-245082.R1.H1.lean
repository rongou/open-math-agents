import OMAReductions.R_mo_245082_R1

-- Credit: @bigdegenenergy
open scoped lp
open OMA.S_mo_245082 (coefficient)

private lemma translated_mem {G : Type*} [Group G] (x : ℓ²(G, ℂ)) (s : G) :
    Memℓp (fun t => x (s⁻¹ * t)) 2 := by
  apply memℓp_gen
  exact (Equiv.mulLeft s⁻¹).summable_iff.mpr ((lp.memℓp x).summable (by norm_num))

private lemma coeff_as_inner {G : Type*} [Group G] (x y : ℓ²(G, ℂ)) (s : G) :
    coefficient x y s = inner ℂ y
      (⟨fun t => x (s⁻¹ * t), translated_mem x s⟩ : ℓ²(G, ℂ)) := by
  rw [lp.inner_eq_tsum]
  unfold coefficient
  congr 1
  funext t
  rw [RCLike.inner_apply, mul_comm]
  rfl

private lemma coeff_scale_left {G : Type*} [Group G]
    (c : ℂ) (x y : ℓ²(G, ℂ)) (s : G) :
    coefficient (c • x) y s = c * coefficient x y s := by
  unfold coefficient
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  congr 1
  funext t
  ring

private lemma coeff_scale_right {G : Type*} [Group G]
    (c : ℂ) (x y : ℓ²(G, ℂ)) (s : G) :
    coefficient x (c • y) s = star c * coefficient x y s := by
  simp only [coeff_as_inner, inner_smul_left]
  rfl

private lemma coeff_sub_right {G : Type*} [Group G]
    (x y z : ℓ²(G, ℂ)) (s : G) :
    coefficient x (y - z) s = coefficient x y s - coefficient x z s := by
  simp only [coeff_as_inner, inner_sub_left]

private lemma norm_compression {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (y z : E) (c : ℂ) :
    ‖((Real.sqrt (1 + ‖c‖ ^ 2) : ℝ) : ℂ)⁻¹ • (y - star c • z)‖ ^ 2 ≤
      ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  let a : ℝ := Real.sqrt (1 + ‖c‖ ^ 2)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = 1 + ‖c‖ ^ 2 := Real.sq_sqrt (by positivity)
  change ‖(a : ℂ)⁻¹ • (y - star c • z)‖ ^ 2 ≤ _
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    ← div_eq_inv_mul, div_pow, div_le_iff₀ (sq_pos_of_pos ha), ha2]
  have ht : ‖y - star c • z‖ ≤ ‖y‖ + ‖c‖ * ‖z‖ := by
    simpa [norm_smul] using norm_sub_le y (star c • z)
  calc
    ‖y - star c • z‖ ^ 2 ≤ (‖y‖ + ‖c‖ * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ht _
    _ ≤ (‖y‖ ^ 2 + ‖z‖ ^ 2) * (1 + ‖c‖ ^ 2) := by
      nlinarith [sq_nonneg (‖c‖ * ‖y‖ - ‖z‖)]

/-- Compress the two coefficients using the same positive normalization for all right vectors. -/
theorem OMA.solution : OMA.R_mo_245082_R1.H1 := by
  intro G _ x w h
  rcases h with rfl | ⟨c, rfl⟩
  · refine ⟨w, ?_, ?_⟩
    · intro s
      simp [coefficient]
    · intro y z
      refine ⟨-z, by simpa using le_add_of_nonneg_left (sq_nonneg ‖y‖), ?_⟩
      intro s
      rw [show coefficient (0 : ℓ²(G, ℂ)) y s = 0 by simp [coefficient]]
      simp [coeff_as_inner, inner_neg_left]
  · let a : ℂ := (Real.sqrt (1 + ‖c‖ ^ 2) : ℝ)
    have ha : a ≠ 0 := by
      dsimp [a]
      exact_mod_cast (Real.sqrt_pos.2 (show 0 < 1 + ‖c‖ ^ 2 by positivity)).ne'
    have hs : star a = a := by simp [a]
    have ha2 : a ^ 2 = 1 + (‖c‖ : ℂ) ^ 2 := by
      dsimp [a]
      exact_mod_cast Real.sq_sqrt (show 0 ≤ 1 + ‖c‖ ^ 2 by positivity)
    have hc : c * star c = (‖c‖ : ℂ) ^ 2 := Complex.mul_conj' c
    refine ⟨a • x, ?_, ?_⟩
    · intro s
      simp only [coeff_scale_left, coeff_scale_right]
      rw [hs]
      calc
        a * (a * coefficient x x s) = a ^ 2 * coefficient x x s := by ring
        _ = _ := by rw [ha2, ← hc]; ring
    · intro y z
      refine ⟨a⁻¹ • (y - star c • z), norm_compression y z c, ?_⟩
      intro s
      simp only [coeff_scale_left, coeff_scale_right, coeff_sub_right,
        star_inv₀, hs, star_star]
      field_simp [ha]
