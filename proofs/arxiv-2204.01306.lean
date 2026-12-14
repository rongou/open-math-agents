import OMAStatements.S_arxiv_2204_01306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_01306.main := by
  refine ⟨fun m hm hm1 => ⟨?_, by simp, ?_⟩, ?_⟩
  · refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    rcases lt_or_gt_of_ne hm1 with h | h
    · have hc := (Real.strictConcaveOn_rpow hm h).2 hx hy hxy ha hb hab
      simp only [smul_eq_mul] at hc
      have hd : m * (m - 1) < 0 := mul_neg_of_pos_of_neg hm (by linarith)
      rw [div_lt_iff_of_neg hd]
      have : (a * ((x ^ m - 1 - m * (x - 1)) / (m * (m - 1))) +
          (1 - a) * ((y ^ m - 1 - m * (y - 1)) / (m * (m - 1)))) * (m * (m - 1)) =
          a * (x ^ m - 1 - m * (x - 1)) + (1 - a) * (y ^ m - 1 - m * (y - 1)) := by
        field_simp
      rw [this]
      nlinarith
    · have hc := (strictConvexOn_rpow h).2 hx hy hxy ha hb hab
      simp only [smul_eq_mul] at hc
      have hd : 0 < m * (m - 1) := mul_pos hm (by linarith)
      rw [div_lt_iff₀ hd]
      have : (a * ((x ^ m - 1 - m * (x - 1)) / (m * (m - 1))) +
          (1 - a) * ((y ^ m - 1 - m * (y - 1)) / (m * (m - 1)))) * (m * (m - 1)) =
          a * (x ^ m - 1 - m * (x - 1)) + (1 - a) * (y ^ m - 1 - m * (y - 1)) := by
        field_simp
      rw [this]
      nlinarith
  · intro r hr hr1
    have hs : -1 ≤ r - 1 := by linarith
    have hs' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    rcases lt_or_gt_of_ne hm1 with h | h
    · have hb := rpow_one_add_lt_one_add_mul_self hs hs' hm h
      rw [add_sub_cancel] at hb
      apply div_pos_of_neg_of_neg
      · linarith
      · exact mul_neg_of_pos_of_neg hm (by linarith)
    · have hb := one_add_mul_self_lt_rpow_one_add hs hs' h
      rw [add_sub_cancel] at hb
      apply div_pos
      · linarith
      · exact mul_pos hm (by linarith)
  · intro r hr
    have hd : HasDerivAt (fun m : ℝ => r ^ m - 1 - m * (r - 1))
        (r ^ (1 : ℝ) * Real.log r - (r - 1)) 1 := by
      have := ((Real.hasStrictDerivAt_const_rpow hr 1).hasDerivAt.sub_const 1).sub
        ((hasDerivAt_id (1 : ℝ)).mul_const (r - 1))
      rw [show r ^ (1 : ℝ) * Real.log r - (r - 1) = r ^ (1 : ℝ) * Real.log r - 1 * (r - 1) by ring]
      exact this
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd
    have hinv : Filter.Tendsto (fun m : ℝ => m⁻¹) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
      have : Filter.Tendsto (fun m : ℝ => m⁻¹) (nhds 1) (nhds ((1 : ℝ)⁻¹)) :=
        (continuousAt_inv₀ one_ne_zero).tendsto
      rw [inv_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := hsl.mul hinv
    rw [Real.rpow_one, mul_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m hm
    simp only [slope_def_field, Real.rpow_one, Set.mem_compl_iff, Set.mem_singleton_iff] at hm ⊢
    have hm1 : m - 1 ≠ 0 := sub_ne_zero.mpr hm
    by_cases h0 : m = 0
    · subst h0; simp
    · field_simp
      ring
