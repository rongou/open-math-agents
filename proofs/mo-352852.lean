import OMAStatements.S_mo_352852

namespace OMA.P_mo_352852

open OMA.S_mo_352852

section VertexAndModes

private lemma vertex_critical (θ₀ v₁ v₂ : ℝ) (h0 : 0 < θ₀) (hpi : θ₀ < Real.pi)
    (hv2 : v₂ = 0) (horth : -Real.sin θ₀ * v₁ + Real.cos θ₀ * v₂ = 0) :
    v₁ = 0 ∧ v₂ = 0 := by
  refine ⟨?_, hv2⟩
  rw [hv2, mul_zero, add_zero] at horth
  have hsin : Real.sin θ₀ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h0 hpi)
  have hmul : Real.sin θ₀ * v₁ = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hsin

private lemma angular_mode_deriv (θ₀ : ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt (angularMode θ₀ k)
      (-neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * θ)) θ := by
  unfold angularMode
  have hlin : HasDerivAt (fun t : ℝ => neumannIndex θ₀ k * t) (neumannIndex θ₀ k) θ := by
    simpa using (hasDerivAt_id θ).const_mul (neumannIndex θ₀ k)
  have hcomp := (Real.hasDerivAt_cos (neumannIndex θ₀ k * θ)).comp θ hlin
  have heq : -Real.sin (neumannIndex θ₀ k * θ) * neumannIndex θ₀ k =
      -neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * θ) := by ring
  rwa [heq] at hcomp

private lemma angular_mode_bc_zero (θ₀ : ℝ) (k : ℕ) :
    -neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * 0) = 0 := by
  rw [mul_zero, Real.sin_zero, mul_zero]

private lemma angular_mode_bc_angle (θ₀ : ℝ) (k : ℕ) (hθ : 0 < θ₀) :
    -neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * θ₀) = 0 := by
  unfold neumannIndex
  rw [div_mul_cancel₀ _ (ne_of_gt hθ), Real.sin_nat_mul_pi, mul_zero]

private lemma angular_mode_deriv2 (θ₀ : ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun t => -neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * t))
      (-(neumannIndex θ₀ k) ^ 2 * angularMode θ₀ k θ) θ := by
  unfold angularMode
  have hlin : HasDerivAt (fun t : ℝ => neumannIndex θ₀ k * t) (neumannIndex θ₀ k) θ := by
    simpa using (hasDerivAt_id θ).const_mul (neumannIndex θ₀ k)
  have hcomp := ((Real.hasDerivAt_sin (neumannIndex θ₀ k * θ)).comp θ hlin).const_mul
    (-neumannIndex θ₀ k)
  have heq : -neumannIndex θ₀ k * (Real.cos (neumannIndex θ₀ k * θ) * neumannIndex θ₀ k) =
      -(neumannIndex θ₀ k) ^ 2 * Real.cos (neumannIndex θ₀ k * θ) := by ring
  rwa [heq] at hcomp

private lemma polar_laplace_props (θ₀ lam r : ℝ) (k : ℕ) (hr : 0 < r) :
    HasDerivAt (fun s => s ^ neumannIndex θ₀ k)
      (neumannIndex θ₀ k * r ^ (neumannIndex θ₀ k - 1)) r ∧
    HasDerivAt (fun s => neumannIndex θ₀ k * s ^ (neumannIndex θ₀ k - 1))
      (neumannIndex θ₀ k * (neumannIndex θ₀ k - 1) * r ^ (neumannIndex θ₀ k - 2)) r ∧
    neumannIndex θ₀ k * (neumannIndex θ₀ k - 1) * r ^ (neumannIndex θ₀ k - 2) +
      r⁻¹ * (neumannIndex θ₀ k * r ^ (neumannIndex θ₀ k - 1)) -
      r⁻¹ ^ 2 * ((neumannIndex θ₀ k) ^ 2 * r ^ neumannIndex θ₀ k) = 0 ∧
    HasDerivAt (radialHelmholtzQuad lam) (-(lam / 2) * r) r ∧
    HasDerivAt (fun s => -(lam / 2) * s) (-(lam / 2)) r ∧
    -(lam / 2) + r⁻¹ * (-(lam / 2) * r) = -lam := by
  set ν := neumannIndex θ₀ k
  have hrne : r ≠ 0 := ne_of_gt hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.hasDerivAt_rpow_const (Or.inl hrne)
  · have h := (Real.hasDerivAt_rpow_const (x := r) (p := ν - 1) (Or.inl hrne)).const_mul ν
    have hsub : ν - 1 - 1 = ν - 2 := by ring
    have heq : ν * ((ν - 1) * r ^ (ν - 1 - 1)) = ν * (ν - 1) * r ^ (ν - 2) := by
      rw [hsub]; ring
    rwa [heq] at h
  · have h1 : r⁻¹ * r ^ (ν - 1) = r ^ (ν - 2) := by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]
      congr 1
      ring
    have h2 : r⁻¹ ^ 2 * r ^ ν = r ^ (ν - 2) := by
      have hsq : r⁻¹ ^ 2 = r ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (le_of_lt hr), Real.rpow_two, inv_pow]
      rw [hsq, ← Real.rpow_add hr]
      congr 1
      ring
    calc
      ν * (ν - 1) * r ^ (ν - 2) + r⁻¹ * (ν * r ^ (ν - 1)) - r⁻¹ ^ 2 * (ν ^ 2 * r ^ ν)
          = ν * (ν - 1) * r ^ (ν - 2) + ν * (r⁻¹ * r ^ (ν - 1)) - ν ^ 2 * (r⁻¹ ^ 2 * r ^ ν) := by
            ring
      _ = ν * (ν - 1) * r ^ (ν - 2) + ν * r ^ (ν - 2) - ν ^ 2 * r ^ (ν - 2) := by
            rw [h1, h2]
      _ = 0 := by ring
  · unfold radialHelmholtzQuad
    have h := ((hasDerivAt_pow 2 r).const_mul (lam / 4)).const_sub 1
    have heq : -(lam / 4 * (↑(2 : ℕ) * r ^ (2 - 1))) = -(lam / 2) * r := by
      norm_num
      ring
    rwa [heq] at h
  · simpa using (hasDerivAt_id r).const_mul (-(lam / 2))
  · field_simp [hrne]
    ring

end VertexAndModes

section OptimalExponentRegimes

private lemma opt_equilateral : optimalExponent (Real.pi / 3) = 2 := by
  unfold optimalExponent
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hdiv : Real.pi / (Real.pi / 3) = 3 := by field_simp [hpi]
  rw [hdiv]
  norm_num

private lemma opt_acute_right (θ₀ : ℝ) (h0 : 0 < θ₀) (hle : θ₀ ≤ Real.pi / 2) :
    optimalExponent θ₀ = 2 := by
  unfold optimalExponent
  apply min_eq_left
  rw [le_div_iff₀ h0]
  linarith

private lemma opt_obtuse (θ₀ : ℝ) (h1 : Real.pi / 2 < θ₀) (h2 : θ₀ < Real.pi) :
    optimalExponent θ₀ = Real.pi / θ₀ ∧ 1 < optimalExponent θ₀ ∧ optimalExponent θ₀ < 2 := by
  have h0 : 0 < θ₀ := lt_trans (by positivity) h1
  have hlt2 : Real.pi / θ₀ < 2 := by
    rw [div_lt_iff₀ h0]
    linarith
  have hgt1 : 1 < Real.pi / θ₀ := by
    rw [lt_div_iff₀ h0]
    linarith
  have heq : optimalExponent θ₀ = Real.pi / θ₀ := min_eq_right (le_of_lt hlt2)
  exact ⟨heq, heq ▸ hgt1, heq ▸ hlt2⟩

private lemma opt_reentrant (θ₀ : ℝ) (h1 : Real.pi < θ₀) (h2 : θ₀ < 2 * Real.pi) :
    optimalExponent θ₀ = Real.pi / θ₀ ∧ 1 / 2 < optimalExponent θ₀ ∧ optimalExponent θ₀ < 1 := by
  have h0 : 0 < θ₀ := lt_trans Real.pi_pos h1
  have hlt1 : Real.pi / θ₀ < 1 := by
    rw [div_lt_iff₀ h0]
    linarith
  have hgt : 1 / 2 < Real.pi / θ₀ := by
    rw [lt_div_iff₀ h0]
    linarith
  have heq : optimalExponent θ₀ = Real.pi / θ₀ := min_eq_right (by linarith)
  exact ⟨heq, heq ▸ hgt, heq ▸ hlt1⟩

end OptimalExponentRegimes

section SharpAsymptotics

private lemma tendsto_rpow_pos {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun r : ℝ => r ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : Filter.Tendsto (fun r : ℝ => r ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ p)) :=
    (Real.continuous_rpow_const (le_of_lt hp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rwa [Real.zero_rpow (ne_of_gt hp)] at hc

private lemma corner_diff_eq (θ₀ lam c₀ c₁ r : ℝ) (hθ : 0 < θ₀) :
    cornerLeadingModel θ₀ lam c₀ c₁ r 0 - cornerLeadingModel θ₀ lam c₀ c₁ 0 0 =
      -(c₀ * lam / 4) * r ^ (2 : ℝ) + c₁ * r ^ (Real.pi / θ₀) := by
  unfold cornerLeadingModel radialHelmholtzQuad angularMode neumannIndex
  have hν : (1 : ℕ) * Real.pi / θ₀ = Real.pi / θ₀ := by simp
  have hν_pos : 0 < Real.pi / θ₀ := div_pos Real.pi_pos hθ
  rw [hν, mul_zero, Real.cos_zero, mul_one, mul_one, Real.zero_rpow (ne_of_gt hν_pos),
    Real.rpow_two]
  ring

private lemma asymptotics_upper (θ₀ lam c₀ c₁ α : ℝ) (hθ : 0 < θ₀)
    (hα : α < optimalExponent θ₀) :
    Filter.Tendsto
      (fun r => |cornerLeadingModel θ₀ lam c₀ c₁ r 0 - cornerLeadingModel θ₀ lam c₀ c₁ 0 0| /
        r ^ α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hα2 : 0 < 2 - α := by
    have : α < 2 := lt_of_lt_of_le hα (min_le_left _ _)
    linarith
  have hαν : 0 < Real.pi / θ₀ - α := by
    have : α < Real.pi / θ₀ := lt_of_lt_of_le hα (min_le_right _ _)
    linarith
  let bound : ℝ → ℝ := fun r =>
    |c₀ * lam / 4| * r ^ (2 - α) + |c₁| * r ^ (Real.pi / θ₀ - α)
  have hbound : Filter.Tendsto bound (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 := (tendsto_rpow_pos hα2).const_mul |c₀ * lam / 4|
    have h2 := (tendsto_rpow_pos hαν).const_mul |c₁|
    simpa [bound] using h1.add h2
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg (abs_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hr α))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
    rw [corner_diff_eq θ₀ lam c₀ c₁ r hθ]
    have htri : |-(c₀ * lam / 4) * r ^ (2 : ℝ) + c₁ * r ^ (Real.pi / θ₀)| ≤
        |c₀ * lam / 4| * r ^ (2 : ℝ) + |c₁| * r ^ (Real.pi / θ₀) := by
      calc
        |-(c₀ * lam / 4) * r ^ (2 : ℝ) + c₁ * r ^ (Real.pi / θ₀)|
            ≤ |-(c₀ * lam / 4) * r ^ (2 : ℝ)| + |c₁ * r ^ (Real.pi / θ₀)| := abs_add_le _ _
        _ = |c₀ * lam / 4| * r ^ (2 : ℝ) + |c₁| * r ^ (Real.pi / θ₀) := by
            rw [abs_mul, abs_neg, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos hr (2 : ℝ)),
              abs_of_pos (Real.rpow_pos_of_pos hr (Real.pi / θ₀))]
    calc
      |-(c₀ * lam / 4) * r ^ (2 : ℝ) + c₁ * r ^ (Real.pi / θ₀)| / r ^ α
          ≤ (|c₀ * lam / 4| * r ^ (2 : ℝ) + |c₁| * r ^ (Real.pi / θ₀)) / r ^ α :=
            div_le_div_of_nonneg_right htri (le_of_lt hrα)
      _ = |c₀ * lam / 4| * (r ^ (2 : ℝ) / r ^ α) + |c₁| * (r ^ (Real.pi / θ₀) / r ^ α) := by
            ring
      _ = bound r := by
            simp only [bound, ← Real.rpow_sub hr]

private lemma asymptotics_equilateral_sharp (lam c₀ c₁ : ℝ) (hlam : 0 < lam) (hc₀ : c₀ ≠ 0) :
    Filter.Tendsto
      (fun r => |cornerLeadingModel (Real.pi / 3) lam c₀ c₁ r 0 -
        cornerLeadingModel (Real.pi / 3) lam c₀ c₁ 0 0| / r ^ (2 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (|c₀| * lam / 4)) ∧
    0 < |c₀| * lam / 4 := by
  have hθ : 0 < Real.pi / 3 := by positivity
  have hdiv : Real.pi / (Real.pi / 3) = 3 := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
  have hpos : 0 < |c₀| * lam / 4 := by
    have : 0 < |c₀| := abs_pos.mpr hc₀
    positivity
  refine ⟨?_, hpos⟩
  have hinner :
      Filter.Tendsto (fun r : ℝ => -(c₀ * lam / 4) + c₁ * r ^ (1 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(c₀ * lam / 4))) := by
    have h1 := (tendsto_rpow_pos (p := 1) zero_lt_one).const_mul c₁
    simpa using tendsto_const_nhds.add h1
  have habs :
      Filter.Tendsto (fun r : ℝ => |-(c₀ * lam / 4) + c₁ * r ^ (1 : ℝ)|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds |-(c₀ * lam / 4)|) :=
    (continuous_abs.tendsto _).comp hinner
  have hlim_eq : |-(c₀ * lam / 4)| = |c₀| * lam / 4 := by
    rw [abs_neg, abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [hlim_eq] at habs
  refine habs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr2 : 0 < r ^ (2 : ℝ) := Real.rpow_pos_of_pos hr 2
  have hne : r ^ (2 : ℝ) ≠ 0 := ne_of_gt hr2
  have hr32 : r ^ (3 : ℝ) / r ^ (2 : ℝ) = r ^ (1 : ℝ) := by
    rw [← Real.rpow_sub hr]
    norm_num
  have hquot :
      -(c₀ * lam / 4) + c₁ * r ^ (1 : ℝ) =
        (-(c₀ * lam / 4) * r ^ (2 : ℝ) + c₁ * r ^ (3 : ℝ)) / r ^ (2 : ℝ) := by
    calc
      -(c₀ * lam / 4) + c₁ * r ^ (1 : ℝ)
          = -(c₀ * lam / 4) * (r ^ (2 : ℝ) / r ^ (2 : ℝ)) + c₁ * (r ^ (3 : ℝ) / r ^ (2 : ℝ)) := by
            rw [div_self hne, mul_one, hr32]
      _ = (-(c₀ * lam / 4) * r ^ (2 : ℝ) + c₁ * r ^ (3 : ℝ)) / r ^ (2 : ℝ) := by ring
  rw [corner_diff_eq (Real.pi / 3) lam c₀ c₁ r hθ, hdiv, hquot, abs_div, abs_of_pos hr2]

private lemma asymptotics_obtuse_sharp (θ₀ lam c₀ c₁ : ℝ) (hθ : Real.pi / 2 < θ₀) (hc₁ : c₁ ≠ 0) :
    Filter.Tendsto
      (fun r => |cornerLeadingModel θ₀ lam c₀ c₁ r 0 -
        cornerLeadingModel θ₀ lam c₀ c₁ 0 0| / r ^ (Real.pi / θ₀))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds |c₁|) ∧
    0 < |c₁| := by
  have h0 : 0 < θ₀ := lt_trans (by positivity) hθ
  have hgap : 0 < 2 - Real.pi / θ₀ := by
    have : Real.pi / θ₀ < 2 := by
      rw [div_lt_iff₀ h0]
      linarith
    linarith
  refine ⟨?_, abs_pos.mpr hc₁⟩
  have hinner :
      Filter.Tendsto (fun r : ℝ => -(c₀ * lam / 4) * r ^ (2 - Real.pi / θ₀) + c₁)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds c₁) := by
    have h1 := (tendsto_rpow_pos hgap).const_mul (-(c₀ * lam / 4))
    simpa using h1.add tendsto_const_nhds
  have habs :
      Filter.Tendsto (fun r : ℝ => |-(c₀ * lam / 4) * r ^ (2 - Real.pi / θ₀) + c₁|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds |c₁|) :=
    (continuous_abs.tendsto _).comp hinner
  refine habs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrν : 0 < r ^ (Real.pi / θ₀) := Real.rpow_pos_of_pos hr (Real.pi / θ₀)
  have hne : r ^ (Real.pi / θ₀) ≠ 0 := ne_of_gt hrν
  have hquot :
      -(c₀ * lam / 4) * r ^ (2 - Real.pi / θ₀) + c₁ =
        (-(c₀ * lam / 4) * r ^ (2 : ℝ) + c₁ * r ^ (Real.pi / θ₀)) / r ^ (Real.pi / θ₀) := by
    calc
      -(c₀ * lam / 4) * r ^ (2 - Real.pi / θ₀) + c₁
          = -(c₀ * lam / 4) * (r ^ (2 : ℝ) / r ^ (Real.pi / θ₀)) +
              c₁ * (r ^ (Real.pi / θ₀) / r ^ (Real.pi / θ₀)) := by
            rw [← Real.rpow_sub hr, div_self hne, mul_one]
      _ = (-(c₀ * lam / 4) * r ^ (2 : ℝ) + c₁ * r ^ (Real.pi / θ₀)) / r ^ (Real.pi / θ₀) := by ring
  rw [corner_diff_eq θ₀ lam c₀ c₁ r h0, hquot, abs_div, abs_of_pos hrν]

end SharpAsymptotics

end OMA.P_mo_352852

theorem OMA.solution : type_of% @OMA.S_mo_352852.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_352852.vertex_critical
  · intro θ₀ k hθ
    exact ⟨OMA.P_mo_352852.angular_mode_deriv θ₀ k,
           OMA.P_mo_352852.angular_mode_bc_zero θ₀ k,
           OMA.P_mo_352852.angular_mode_bc_angle θ₀ k hθ,
           OMA.P_mo_352852.angular_mode_deriv2 θ₀ k⟩
  · intro θ₀ lam r k _ hr
    exact OMA.P_mo_352852.polar_laplace_props θ₀ lam r k hr
  · exact ⟨OMA.P_mo_352852.opt_equilateral,
           OMA.P_mo_352852.opt_acute_right,
           OMA.P_mo_352852.opt_obtuse,
           OMA.P_mo_352852.opt_reentrant⟩
  · exact ⟨OMA.P_mo_352852.asymptotics_upper,
           OMA.P_mo_352852.asymptotics_equilateral_sharp,
           OMA.P_mo_352852.asymptotics_obtuse_sharp⟩
