import OMAStatements.S_mo_282821

namespace OMA_mo_282821_aux

lemma half_ineq (τ R : ℝ) (hτ : (1 / 2 : ℝ) ≤ τ) (hR : 0 < R)
    (Z : ℝ → ℝ) (hZ : ContDiff ℝ 1 Z) (hZR : Z R = 0) :
    (∫ x in (0 : ℝ)..R, (Z x) ^ 2 * |x| ^ (2 * τ - 1)) ≤
      (1 / (4 * τ ^ 2)) * (∫ x in (0 : ℝ)..R, (2 * deriv Z x) ^ 2 * |x| ^ (2 * τ + 1)) := by
  have hτ_pos : 0 < τ := by linarith
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
  have hZ_cont : Continuous Z := hZ.continuous
  have hZ'_cont : Continuous (deriv Z) := hZ.continuous_deriv le_rfl
  have hZ_diff : Differentiable ℝ Z := hZ.differentiable one_ne_zero
  have hpow1_cont : Continuous (fun x : ℝ => |x| ^ (2 * τ - 1)) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
  have hpow2_cont : Continuous (fun x : ℝ => |x| ^ (2 * τ + 1)) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
  have hpow0_cont : Continuous (fun x : ℝ => |x| ^ (2 * τ)) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
  have hF_cont : Continuous (fun x : ℝ => (Z x) ^ 2 * x ^ (2 * τ) / τ) := by
    have hpow : Continuous (fun x : ℝ => x ^ (2 * τ)) :=
      continuous_id.rpow_const (fun _ => Or.inr (by linarith))
    exact ((hZ_cont.pow 2).mul hpow).div_const τ
  have hf_cont : Continuous (fun x : ℝ => (Z x) ^ 2 * |x| ^ (2 * τ - 1)) :=
    (hZ_cont.pow 2).mul hpow1_cont
  have hg_cont : Continuous (fun x : ℝ => (2 * deriv Z x) ^ 2 * |x| ^ (2 * τ + 1)) :=
    ((continuous_const.mul hZ'_cont).pow 2).mul hpow2_cont
  have hderiv_cont : Continuous (fun x : ℝ =>
      2 * (Z x) ^ 2 * |x| ^ (2 * τ - 1) + (2 / τ) * Z x * deriv Z x * |x| ^ (2 * τ)) := by
    have h1 : Continuous (fun x : ℝ => 2 * (Z x) ^ 2 * |x| ^ (2 * τ - 1)) :=
      (continuous_const.mul (hZ_cont.pow 2)).mul hpow1_cont
    have h2 : Continuous (fun x : ℝ => (2 / τ) * Z x * deriv Z x * |x| ^ (2 * τ)) :=
      (((continuous_const.mul hZ_cont).mul hZ'_cont).mul hpow0_cont)
    exact h1.add h2
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt (fun x : ℝ => (Z x) ^ 2 * x ^ (2 * τ) / τ)
        (2 * (Z x) ^ 2 * |x| ^ (2 * τ - 1) + (2 / τ) * Z x * deriv Z x * |x| ^ (2 * τ)) x := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have h1 : HasDerivAt (fun y => (Z y) ^ 2) (2 * Z x * deriv Z x) x := by
      refine (hZ_diff.differentiableAt.hasDerivAt.pow 2).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun y : ℝ => y ^ (2 * τ)) (2 * τ * x ^ (2 * τ - 1)) x := by
      simpa [mul_one] using (hasDerivAt_id x).rpow_const (p := 2 * τ) (Or.inl hx_ne)
    refine ((h1.mul h2).div_const τ).congr_deriv ?_
    rw [abs_of_pos hx_pos]
    field_simp [hτ_ne]
    ring
  have hFTC :
      (∫ x in (0 : ℝ)..R,
        (2 * (Z x) ^ 2 * |x| ^ (2 * τ - 1) + (2 / τ) * Z x * deriv Z x * |x| ^ (2 * τ))) =
      ((Z R) ^ 2 * R ^ (2 * τ) / τ) - ((Z 0) ^ 2 * (0 : ℝ) ^ (2 * τ) / τ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF_cont.continuousOn
      hF_deriv (hderiv_cont.intervalIntegrable 0 R)
  have hFTC_zero :
      (∫ x in (0 : ℝ)..R,
        (2 * (Z x) ^ 2 * |x| ^ (2 * τ - 1) + (2 / τ) * Z x * deriv Z x * |x| ^ (2 * τ))) = 0 := by
    rw [hFTC, hZR, Real.zero_rpow (by linarith)]
    simp
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) R,
      0 ≤ (1 / (4 * τ ^ 2)) * ((2 * deriv Z x) ^ 2 * |x| ^ (2 * τ + 1)) -
          ((Z x) ^ 2 * |x| ^ (2 * τ - 1)) +
          (2 * (Z x) ^ 2 * |x| ^ (2 * τ - 1) + (2 / τ) * Z x * deriv Z x * |x| ^ (2 * τ)) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp only [abs_zero]
      have h1 : (0 : ℝ) ^ (2 * τ) = 0 := Real.zero_rpow (by linarith)
      have h2 : (0 : ℝ) ^ (2 * τ + 1) = 0 := Real.zero_rpow (by linarith)
      rw [h1, h2]
      have h3 : 0 ≤ (0 : ℝ) ^ (2 * τ - 1) := Real.rpow_nonneg le_rfl _
      nlinarith [sq_nonneg (Z 0)]
    · rw [abs_of_pos hx_pos]
      have hx1 : x ^ (2 * τ - 1) = x ^ (τ - 1 / 2) * x ^ (τ - 1 / 2) := by
        rw [← Real.rpow_add hx_pos]; ring_nf
      have hx2 : x ^ (2 * τ + 1) = x ^ (τ + 1 / 2) * x ^ (τ + 1 / 2) := by
        rw [← Real.rpow_add hx_pos]; ring_nf
      have hx0 : x ^ (2 * τ) = x ^ (τ - 1 / 2) * x ^ (τ + 1 / 2) := by
        rw [← Real.rpow_add hx_pos]; ring_nf
      have hsq : 0 ≤ (Z x * x ^ (τ - 1 / 2) + (1 / τ) * deriv Z x * x ^ (τ + 1 / 2)) ^ 2 :=
        sq_nonneg _
      have heq :
          (1 / (4 * τ ^ 2)) * ((2 * deriv Z x) ^ 2 * x ^ (2 * τ + 1)) -
          ((Z x) ^ 2 * x ^ (2 * τ - 1)) +
          (2 * (Z x) ^ 2 * x ^ (2 * τ - 1) + (2 / τ) * Z x * deriv Z x * x ^ (2 * τ)) =
          (Z x * x ^ (τ - 1 / 2) + (1 / τ) * deriv Z x * x ^ (τ + 1 / 2)) ^ 2 := by
        rw [hx1, hx2, hx0]
        field_simp [hτ_ne]
        ring
      linarith
  have hint_nonneg :
      0 ≤ ∫ x in (0 : ℝ)..R,
        ((1 / (4 * τ ^ 2)) * ((2 * deriv Z x) ^ 2 * |x| ^ (2 * τ + 1)) -
          ((Z x) ^ 2 * |x| ^ (2 * τ - 1)) +
          (2 * (Z x) ^ 2 * |x| ^ (2 * τ - 1) + (2 / τ) * Z x * deriv Z x * |x| ^ (2 * τ))) :=
    intervalIntegral.integral_nonneg hR.le hpt
  have hg_int : IntervalIntegrable (fun x => (1 / (4 * τ ^ 2)) * ((2 * deriv Z x) ^ 2 * |x| ^ (2 * τ + 1))) MeasureTheory.volume 0 R :=
    (continuous_const.mul hg_cont).intervalIntegrable 0 R
  have hf_int : IntervalIntegrable (fun x => (Z x) ^ 2 * |x| ^ (2 * τ - 1)) MeasureTheory.volume 0 R :=
    hf_cont.intervalIntegrable 0 R
  have hd_int : IntervalIntegrable (fun x => 2 * (Z x) ^ 2 * |x| ^ (2 * τ - 1) + (2 / τ) * Z x * deriv Z x * |x| ^ (2 * τ)) MeasureTheory.volume 0 R :=
    hderiv_cont.intervalIntegrable 0 R
  rw [intervalIntegral.integral_add (hg_int.sub hf_int) hd_int,
      intervalIntegral.integral_sub hg_int hf_int,
      intervalIntegral.integral_const_mul, hFTC_zero] at hint_nonneg
  linarith

end OMA_mo_282821_aux

theorem OMA.solution : type_of% @OMA.S_mo_282821.main := by
  intro τ R hτ hR Z hZ hZR hZnegR
  have hpos := OMA_mo_282821_aux.half_ineq τ R hτ hR Z hZ hZR
  let W : ℝ → ℝ := fun x => Z (-x)
  have hW : ContDiff ℝ 1 W := hZ.comp contDiff_neg
  have hWR : W R = 0 := hZnegR
  have hneg := OMA_mo_282821_aux.half_ineq τ R hτ hR W hW hWR
  have hW_deriv : ∀ x, deriv W x = -deriv Z (-x) := by
    intro x
    have hd : HasDerivAt W (deriv Z (-x) * (-1)) x :=
      (hZ.differentiable one_ne_zero (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    simpa [mul_neg_one] using hd.deriv
  have hneg1 : (∫ x in (-R)..(0 : ℝ), (Z x) ^ 2 * |x| ^ (2 * τ - 1)) =
      (∫ x in (0 : ℝ)..R, (W x) ^ 2 * |x| ^ (2 * τ - 1)) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
      (f := fun x => (Z x) ^ 2 * |x| ^ (2 * τ - 1))
    simpa [W, abs_neg] using h.symm
  have hneg2 : (∫ x in (-R)..(0 : ℝ), (2 * deriv Z x) ^ 2 * |x| ^ (2 * τ + 1)) =
      (∫ x in (0 : ℝ)..R, (2 * deriv W x) ^ 2 * |x| ^ (2 * τ + 1)) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
      (f := fun x => (2 * deriv Z x) ^ 2 * |x| ^ (2 * τ + 1))
    have hfun : (fun x => (2 * deriv W x) ^ 2 * |x| ^ (2 * τ + 1)) =
        (fun x => (2 * deriv Z (-x)) ^ 2 * |-x| ^ (2 * τ + 1)) := by
      ext x
      rw [hW_deriv x, abs_neg]
      ring
    rw [hfun]
    simpa using h.symm
  have hf_cont : Continuous (fun x : ℝ => (Z x) ^ 2 * |x| ^ (2 * τ - 1)) :=
    (hZ.continuous.pow 2).mul (continuous_abs.rpow_const (fun _ => Or.inr (by linarith)))
  have hg_cont : Continuous (fun x : ℝ => (2 * deriv Z x) ^ 2 * |x| ^ (2 * τ + 1)) :=
    ((continuous_const.mul (hZ.continuous_deriv le_rfl)).pow 2).mul
      (continuous_abs.rpow_const (fun _ => Or.inr (by linarith)))
  have hsplit1 : (∫ x in (-R)..R, (Z x) ^ 2 * |x| ^ (2 * τ - 1)) =
      (∫ x in (-R)..(0 : ℝ), (Z x) ^ 2 * |x| ^ (2 * τ - 1)) +
      (∫ x in (0 : ℝ)..R, (Z x) ^ 2 * |x| ^ (2 * τ - 1)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-R) 0) (hf_cont.intervalIntegrable 0 R)).symm
  have hsplit2 : (∫ x in (-R)..R, (2 * deriv Z x) ^ 2 * |x| ^ (2 * τ + 1)) =
      (∫ x in (-R)..(0 : ℝ), (2 * deriv Z x) ^ 2 * |x| ^ (2 * τ + 1)) +
      (∫ x in (0 : ℝ)..R, (2 * deriv Z x) ^ 2 * |x| ^ (2 * τ + 1)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-R) 0) (hg_cont.intervalIntegrable 0 R)).symm
  rw [hsplit1, hsplit2, hneg1, hneg2]
  linarith
