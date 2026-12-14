import OMAStatements.S_arxiv_2101_08249

open OMA.S_arxiv_2101_08249
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08249.main := by
  intro f hc hd h
  have tangent (x z : ℝ) : z * deriv f x - f z ≤ x * deriv f x - f x := by
    rcases lt_trichotomy x z with hz | rfl | hz
    · have hs := hc.deriv_le_slope (Set.mem_univ x) (Set.mem_univ z) hz (hd x)
      rw [slope_def_field] at hs
      have hh := (le_div_iff₀ (sub_pos.mpr hz)).mp hs
      linarith [show deriv f x * (z - x) = z * deriv f x - x * deriv f x by ring]
    · exact le_rfl
    · have hs := hc.slope_le_deriv (Set.mem_univ z) (Set.mem_univ x) hz (hd x)
      rw [slope_def_field] at hs
      have hh := (div_le_iff₀ (sub_pos.mpr hz)).mp hs
      linarith [show deriv f x * (x - z) = x * deriv f x - z * deriv f x by ring]
  have eqleg (x : ℝ) : legendre f (deriv f x) = ((x * deriv f x - f x : ℝ) : EReal) := by
    unfold legendre
    apply le_antisymm
    · exact iSup_le (fun z => EReal.coe_le_coe (tangent x z))
    · exact le_iSup (fun z : ℝ => ((z * deriv f x - f z : ℝ) : EReal)) x
  have hlo : Tendsto (fun x : ℝ => -f 0 / x ^ 2) atTop (𝓝 0) := by
    have hp : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hp).const_mul (-f 0)
  have ht : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_id
  have h2 : Tendsto (fun x : ℝ => f (2*x) / x^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => 4 * (f (2*x) / (2*x)^2)) atTop (𝓝 0) := by
      simpa using (h.comp ht).const_mul (4 : ℝ)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
    <;> ring
  have hup : Tendsto (fun x : ℝ => f (2*x) / x^2 - 2 * (f x / x^2)) atTop (𝓝 0) := by
    simpa using h2.sub (h.const_mul (2 : ℝ))
  have hm : Tendsto (fun x : ℝ => (x * deriv f x - f x) / x^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      apply div_le_div_of_nonneg_right _ (sq_nonneg x)
      simpa using tangent x 0
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hh := tangent x (2*x)
      have hle : x * deriv f x - f x ≤ f (2*x) - 2*f x := by
        nlinarith
      calc
        _ ≤ (f (2*x) - 2*f x) / x^2 := div_le_div_of_nonneg_right hle (sq_nonneg x)
        _ = _ := by ring
  simpa only [eqleg, ← EReal.coe_div, EReal.coe_zero] using EReal.tendsto_coe.mpr hm
