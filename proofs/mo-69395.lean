import OMAStatements.S_mo_69395
import Mathlib

open MeasureTheory Filter OMA.S_mo_69395
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_69395.main := by
  intro X _ _ μ h
  suffices H : ∀ x y : X, volumeEntropy μ x ≤ volumeEntropy μ y by
    exact fun x y => le_antisymm (H x y) (H y x)
  intro x y
  by_contra! hn
  obtain ⟨t, htY, htX⟩ := EReal.lt_iff_exists_real_btwn.mp hn
  obtain ⟨s, hsY, hst⟩ := EReal.lt_iff_exists_real_btwn.mp htY
  have hst' : s < t := by exact_mod_cast hst
  let c := dist x y
  have hshift : Tendsto (fun r : ℝ => r + c) atTop atTop :=
    tendsto_atTop_add_const_right atTop c tendsto_id
  have hy := eventually_lt_of_limsup_lt hsY
  have hlarge := eventually_gt_atTop (max 1 (s*c/(t-s)))
  have hupper : ∀ᶠ r : ℝ in atTop,
      ((Real.log (μ (Metric.ball x r)).toReal / r : ℝ) : EReal) ≤ (t : EReal) := by
    filter_upwards [h x, hshift.eventually (h y), hshift.eventually hy, hlarge]
      with r hx hyv hyb hr
    have hr0 : 0 < r := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hr)
    have hrc : 0 < r + c := add_pos_of_pos_of_nonneg hr0 dist_nonneg
    have hsub : Metric.ball x r ⊆ Metric.ball y (r + c) := by
      intro z hz
      apply lt_of_le_of_lt (dist_triangle z x y)
      simpa [c, add_comm] using add_lt_add_right (Metric.mem_ball.mp hz) c
    have hl := Real.log_le_log (ENNReal.toReal_pos hx.1.ne' hx.2.ne)
      (ENNReal.toReal_mono hyv.2.ne (measure_mono hsub))
    have hyb' : Real.log (μ (Metric.ball y (r+c))).toReal / (r+c) < s := by exact_mod_cast hyb
    have h1 := (div_lt_iff₀ hrc).mp hyb'
    have h2 := (div_lt_iff₀ (sub_pos.mpr hst')).mp (lt_of_le_of_lt (le_max_right _ _) hr)
    have : Real.log (μ (Metric.ball x r)).toReal / r ≤ t := by
      apply (div_le_iff₀ hr0).mpr
      nlinarith
    exact_mod_cast this
  exact (not_le_of_gt htX) (limsup_le_of_le (by isBoundedDefault) hupper)

