import OMAStatements.S_arxiv_2504_14457

open MeasureTheory

private theorem integral_power_from_zero {p u : ℝ} (hp : -1 < p) :
    (∫ x in (0 : ℝ)..u, x ^ p) = u ^ (p + 1) / (p + 1) := by
  have hpos : 0 < p + 1 := by linarith
  rw [integral_rpow (Or.inl hp), Real.zero_rpow hpos.ne', sub_zero]

-- adapted from `lintegral_Ioo_left_rpow_eq` in proofs/mo-45322.lean
private theorem power_right {p s t : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun r : ℝ => (r - s) ^ p) volume s t ∧
      (∫ r in s..t, (r - s) ^ p) = (t - s) ^ (p + 1) / (p + 1) := by
  have h : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 (t - s) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  refine ⟨?_, ?_⟩
  · simpa only [zero_add, sub_add_cancel] using h.comp_sub_right s
  · rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ p), sub_self,
      integral_power_from_zero hp]

-- adapted from `lintegral_Ioo_right_rpow_eq` in proofs/mo-45322.lean
private theorem power_left {p s : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun r : ℝ => (s - r) ^ p) volume 0 s ∧
      (∫ r in (0 : ℝ)..s, (s - r) ^ p) = s ^ (p + 1) / (p + 1) := by
  have h : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' hp
  refine ⟨?_, ?_⟩
  · simpa only [sub_zero, sub_self] using (h.comp_sub_left s).symm
  · rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ p), sub_self, sub_zero,
      integral_power_from_zero hp]

private theorem split_kernel {p s t : ℝ} (hp : -1 < p) (hs : s ∈ Set.Icc (0 : ℝ) t) :
    IntervalIntegrable (fun r : ℝ => |s - r| ^ p) volume 0 t ∧
      (∫ r in (0 : ℝ)..t, |s - r| ^ p) =
        s ^ (p + 1) / (p + 1) + (t - s) ^ (p + 1) / (p + 1) := by
  have hleft : Set.EqOn (fun r : ℝ => (s - r) ^ p) (fun r : ℝ => |s - r| ^ p)
      (Set.uIcc 0 s) := by
    rw [Set.uIcc_of_le hs.1]
    intro r hr
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
  have hright : Set.EqOn (fun r : ℝ => (r - s) ^ p) (fun r : ℝ => |s - r| ^ p)
      (Set.uIcc s t) := by
    rw [Set.uIcc_of_le hs.2]
    intro r hr
    dsimp only
    rw [abs_sub_comm s r, abs_of_nonneg (sub_nonneg.mpr hr.1)]
  have hl := (power_left (s := s) hp).1.congr (hleft.mono Set.uIoc_subset_uIcc)
  have hr := (power_right (s := s) (t := t) hp).1.congr (hright.mono Set.uIoc_subset_uIcc)
  refine ⟨hl.trans hr, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,
    ← intervalIntegral.integral_congr hleft, ← intervalIntegral.integral_congr hright,
    (power_left hp).2, (power_right hp).2]

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_14457.main := by
  constructor
  · intro H t hH _ _
    simpa only [sub_add_cancel] using
      (integral_power_from_zero (u := t) (p := 2 * H - 1) (by linarith))
  · intro H t hH _ ht
    set p : ℝ := 2 * H - 2
    have hp : -1 < p := by dsimp [p]; linarith
    refine ⟨fun s hs => (split_kernel hp hs).1, ?_⟩
    have hUpper :
        (∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ p) =
          ∫ s in (0 : ℝ)..t, (t - s) ^ (p + 1) / (p + 1) := by
      apply intervalIntegral.integral_congr
      intro s _
      exact (power_right hp).2
    have hFull :
        (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, |s - r| ^ p) =
          ∫ s in (0 : ℝ)..t, s ^ (p + 1) / (p + 1) + (t - s) ^ (p + 1) / (p + 1) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le ht.le]
      intro s hs
      exact (split_kernel hp hs).2
    -- Reflection exchanges the contributions from the two sides of the diagonal.
    have hReflect :
        (∫ s in (0 : ℝ)..t, (t - s) ^ (p + 1) / (p + 1)) =
          ∫ s in (0 : ℝ)..t, s ^ (p + 1) / (p + 1) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (p + 1) / (p + 1)),
        sub_self, sub_zero]
    have hContinuous : Continuous (fun s : ℝ => s ^ (p + 1) / (p + 1)) :=
      (Real.continuous_rpow_const (by linarith)).div_const _
    have hReflected : Continuous (fun s : ℝ => (t - s) ^ (p + 1) / (p + 1)) :=
      hContinuous.comp (continuous_const.sub continuous_id)
    constructor
    · rw [hFull, hUpper,
        intervalIntegral.integral_add (hContinuous.intervalIntegrable 0 t)
          (hReflected.intervalIntegrable 0 t),
        hReflect]
      ring
    · have hp' : -1 < p + 1 := by linarith
      rw [hUpper, hReflect, intervalIntegral.integral_div, integral_power_from_zero hp',
        show p + 1 + 1 = 2 * H by dsimp [p]; ring,
        show p + 1 = 2 * H - 1 by dsimp [p]; ring]
      have hH₀ : H ≠ 0 := by linarith
      have hDen : 2 * H - 1 ≠ 0 := by linarith
      field_simp [hH₀, hDen]
