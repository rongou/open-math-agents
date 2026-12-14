import OMAStatements.S_mo_439662
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_439662

private theorem drift_neg (x : ℝ) : drift (-x) = -drift x := by
  unfold drift
  by_cases h1 : 0 < x
  · rw [if_pos h1, if_neg (by linarith), if_pos (by linarith), neg_neg]
  · by_cases h2 : x < 0
    · rw [if_neg h1, if_pos h2, if_pos (by linarith), neg_neg]
    · have hx : x = 0 := by linarith
      subst hx
      simp

private theorem hasDerivAt_peanoPos (c t : ℝ) :
    HasDerivAt (peanoPos c) (drift (peanoPos c t)) t := by
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · -- t < c: agrees with 0 on Iio c
    have hval : peanoPos c t = 0 := by unfold peanoPos; rw [if_pos hlt.le]
    have hdrift : drift (peanoPos c t) = 0 := by rw [hval]; unfold drift; simp
    rw [hdrift]
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
    unfold peanoPos
    rw [if_pos (le_of_lt hs)]
  · -- t = c: |peanoPos t s| ≤ (s - t)^2
    have hval : peanoPos t t = 0 := by unfold peanoPos; rw [if_pos le_rfl]
    have hdrift : drift (peanoPos t t) = 0 := by rw [hval]; unfold drift; simp
    rw [hdrift, hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε),
      self_mem_nhdsWithin] with h hball hne
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    have hh_ne : h ≠ 0 := hne
    rw [Real.dist_eq, sub_zero, hval, sub_zero, smul_eq_mul]
    by_cases hle : t + h ≤ t
    · have h0 : peanoPos t (t + h) = 0 := by unfold peanoPos; rw [if_pos hle]
      rw [h0, mul_zero, abs_zero]
      exact hε
    · have hpos : 0 < h := by linarith
      have h1 : peanoPos t (t + h) = h ^ 2 := by
        unfold peanoPos
        rw [if_neg hle]
        ring
      rw [h1]
      have h2 : h⁻¹ * h ^ 2 = h := by field_simp
      rw [h2]
      exact hball
  · -- t > c: agrees with (s - c)^2 on Ioi c
    have hpos : 0 < t - c := by linarith
    have hval : peanoPos c t = (t - c) ^ 2 := by
      unfold peanoPos; rw [if_neg (not_le.mpr hgt)]
    have hdrift : drift (peanoPos c t) = 2 * (t - c) := by
      rw [hval]
      unfold drift
      rw [if_pos (by positivity), Real.sqrt_sq hpos.le]
    rw [hdrift]
    have hsq : HasDerivAt (fun s : ℝ => (s - c) ^ 2) (2 * (t - c)) t := by
      have h1 : HasDerivAt (fun s : ℝ => s - c) 1 t := (hasDerivAt_id t).sub_const c
      have h2 := h1.fun_pow 2
      simpa using h2
    refine hsq.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
    unfold peanoPos
    rw [if_neg (not_le.mpr hs)]

theorem OMA.solution : type_of% @OMA.S_mo_439662.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have h0 : drift 0 = 0 := by unfold drift; simp
    rw [h0]
    exact hasDerivAt_const t (0 : ℝ)
  · intro c hc
    have hp0 : peanoPos c 0 = 0 := by unfold peanoPos; rw [if_pos hc]
    have hn0 : peanoNeg c 0 = 0 := by unfold peanoNeg; rw [hp0, neg_zero]
    refine ⟨hp0, hn0, hasDerivAt_peanoPos c, ?_⟩
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -peanoPos c s) (-drift (peanoPos c t)) t :=
      (hasDerivAt_peanoPos c t).neg
    rw [show peanoNeg c = fun s => -peanoPos c s from rfl, drift_neg]
    exact h1
  · intro c₁ c₂ _ _ hne heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := congr_fun heq c₂
      unfold peanoPos at h
      rw [if_neg (not_le.mpr hlt), if_pos le_rfl] at h
      have hpos : 0 < (c₂ - c₁) ^ 2 := by positivity
      linarith
    · have h := congr_fun heq c₁
      unfold peanoPos at h
      rw [if_pos le_rfl, if_neg (not_le.mpr hgt)] at h
      have hpos : 0 < (c₁ - c₂) ^ 2 := by positivity
      linarith
  · intro c₁ c₂ _ _ heq
    let T : ℝ := max c₁ c₂ + 1
    have h := congr_fun heq T
    have h1 : c₁ < T := by dsimp only [T]; linarith [le_max_left c₁ c₂]
    have h2 : c₂ < T := by dsimp only [T]; linarith [le_max_right c₁ c₂]
    unfold peanoNeg peanoPos at h
    rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)] at h
    have hp1 : 0 < (T - c₁) ^ 2 := by positivity
    have hp2 : 0 < (T - c₂) ^ 2 := by positivity
    linarith
