import OMAStatements.S_mo_393815

section

theorem OMA.solution : type_of% @OMA.S_mo_393815.main := by
  intro n d hn X y r ε hr hε0 hε1 hy hX
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hs_sq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  constructor
  · -- Lower bound
    intro w hw
    by_cases hneg : 1 - (1 + ε) * r / Real.sqrt n ≤ 0
    · rw [max_eq_left hneg]
      norm_num
      positivity
    · push Not at hneg
      rw [max_eq_right (le_of_lt hneg)]
      have hinner1 : inner ℝ (y - X w) y ≤ ‖y - X w‖ * ‖y‖ := real_inner_le_norm (y - X w) y
      have hinner2 : inner ℝ (X w) y = inner ℝ w (ContinuousLinearMap.adjoint X y) :=
        (ContinuousLinearMap.adjoint_inner_right X w y).symm
      have hinner3 : inner ℝ w (ContinuousLinearMap.adjoint X y) ≤
          ‖w‖ * ‖ContinuousLinearMap.adjoint X y‖ :=
        real_inner_le_norm w (ContinuousLinearMap.adjoint X y)
      have hXub : ‖ContinuousLinearMap.adjoint X y‖ ≤ (1 + ε) * ‖y‖ := (hX y).2
      have h1 : inner ℝ (y - X w) y = ‖y‖ ^ 2 - inner ℝ (X w) y := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]
      have hbound : Real.sqrt n * (Real.sqrt n - (1 + ε) * r) ≤ ‖X w - y‖ * Real.sqrt n := by
        have hmul : ‖w‖ * ‖ContinuousLinearMap.adjoint X y‖ ≤ r * ((1 + ε) * Real.sqrt n) := by
          rw [← hy]
          exact mul_le_mul hw hXub (norm_nonneg _) hr
        have hsym : ‖y - X w‖ = ‖X w - y‖ := norm_sub_rev y (X w)
        rw [hy] at hinner1
        rw [h1, hy, hinner2] at hinner1
        rw [hsym] at hinner1
        nlinarith
      have hdiff : Real.sqrt n - (1 + ε) * r ≤ ‖X w - y‖ := by
        nlinarith
      have hdiff_nn : 0 ≤ Real.sqrt n - (1 + ε) * r := by
        have h := mul_pos hs_pos hneg
        have h' : Real.sqrt n * (1 - (1 + ε) * r / Real.sqrt n) = Real.sqrt n - (1 + ε) * r := by
          field_simp [ne_of_gt hs_pos]
        linarith
      have hsq : (Real.sqrt n - (1 + ε) * r) ^ 2 ≤ ‖X w - y‖ ^ 2 :=
        pow_le_pow_left₀ hdiff_nn hdiff 2
      have heq : (1 - (1 + ε) * r / Real.sqrt n) ^ 2 =
          (1 / (n : ℝ)) * (Real.sqrt n - (1 + ε) * r) ^ 2 := by
        have h1' : 1 - (1 + ε) * r / Real.sqrt n = (Real.sqrt n - (1 + ε) * r) / Real.sqrt n := by
          field_simp [ne_of_gt hs_pos]
        rw [h1', div_pow, hs_sq]
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
  · -- Upper bound
    let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (X.comp (ContinuousLinearMap.adjoint X)).toLinearMap
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h0 : inner ℝ (ContinuousLinearMap.adjoint X u) (ContinuousLinearMap.adjoint X u) = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_right]
        change inner ℝ (T u) u = 0
        rw [hu, inner_zero_left]
      rw [real_inner_self_eq_norm_sq] at h0
      have hnorm0 : ‖ContinuousLinearMap.adjoint X u‖ = 0 := sq_eq_zero_iff.mp h0
      have hlb : (1 - ε) * ‖u‖ ≤ 0 := by
        linarith [(hX u).1]
      have hu0 : ‖u‖ = 0 := by
        have h1m : 0 < 1 - ε := by linarith
        have hnn : 0 ≤ ‖u‖ := norm_nonneg u
        nlinarith
      exact norm_eq_zero.mp hu0
    have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
    obtain ⟨v, hv⟩ := hT_surj y
    let w₀ : EuclideanSpace ℝ (Fin d) := ContinuousLinearMap.adjoint X v
    have hXw₀ : X w₀ = y := hv
    have hw₀_bound : (1 - ε) * ‖w₀‖ ≤ Real.sqrt n := by
      have hsq_eq : ‖w₀‖ ^ 2 = inner ℝ v y := by
        rw [← real_inner_self_eq_norm_sq]
        change inner ℝ (ContinuousLinearMap.adjoint X v) (ContinuousLinearMap.adjoint X v) = inner ℝ v y
        rw [ContinuousLinearMap.adjoint_inner_right, hXw₀]
        exact real_inner_comm v y
      have hcs : inner ℝ v y ≤ ‖v‖ * ‖y‖ := real_inner_le_norm v y
      have hlb : (1 - ε) * ‖v‖ ≤ ‖w₀‖ := (hX v).1
      rw [hy] at hcs
      have hprod : (1 - ε) * ‖w₀‖ ^ 2 ≤ ‖w₀‖ * Real.sqrt n := by
        have h1 : (1 - ε) * ‖w₀‖ ^ 2 ≤ (1 - ε) * (‖v‖ * Real.sqrt n) := by
          rw [hsq_eq]
          exact mul_le_mul_of_nonneg_left hcs (by linarith)
        have h2 : (1 - ε) * (‖v‖ * Real.sqrt n) = ((1 - ε) * ‖v‖) * Real.sqrt n := by ring
        have h3 : ((1 - ε) * ‖v‖) * Real.sqrt n ≤ ‖w₀‖ * Real.sqrt n :=
          mul_le_mul_of_nonneg_right hlb (le_of_lt hs_pos)
        linarith
      by_cases hw0 : ‖w₀‖ = 0
      · rw [hw0, mul_zero]; exact le_of_lt hs_pos
      · have hw0_pos : 0 < ‖w₀‖ := lt_of_le_of_ne (norm_nonneg w₀) (Ne.symm hw0)
        nlinarith
    by_cases hle : ‖w₀‖ ≤ r
    · refine ⟨w₀, hle, ?_⟩
      rw [hXw₀, sub_self, norm_zero]
      norm_num
    · push Not at hle
      have hw₀_pos : 0 < ‖w₀‖ := lt_of_le_of_lt hr hle
      let c : ℝ := r / ‖w₀‖
      have hc_nn : 0 ≤ c := div_nonneg hr (le_of_lt hw₀_pos)
      have hc_lt1 : c < 1 := (div_lt_one hw₀_pos).mpr hle
      refine ⟨c • w₀, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hc_nn]
        simp only [c]
        rw [div_mul_cancel₀ _ (ne_of_gt hw₀_pos)]
      · have hdiff : X (c • w₀) - y = (c - 1) • y := by
          rw [map_smul, hXw₀, sub_smul, one_smul]
        rw [hdiff, norm_smul, Real.norm_of_nonpos (by linarith), hy]
        have h1 : (1 / (n : ℝ)) * (-(c - 1) * Real.sqrt n) ^ 2 = (1 - c) ^ 2 := by
          rw [mul_pow, hs_sq]
          field_simp [ne_of_gt hn_pos]
          ring
        rw [h1]
        have h2 : 1 - c ≤ 1 - (1 - ε) * r / Real.sqrt n := by
          have h3 : (1 - ε) * r / Real.sqrt n ≤ r / ‖w₀‖ := by
            rw [div_le_div_iff₀ hs_pos hw₀_pos]
            nlinarith
          simp only [c]
          linarith
        have h3 : 1 - c ≤ max 0 (1 - (1 - ε) * r / Real.sqrt n) :=
          le_trans h2 (le_max_right _ _)
        exact pow_le_pow_left₀ (by linarith) h3 2

end
