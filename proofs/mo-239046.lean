import OMAStatements.S_mo_239046
import Mathlib
open Filter
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have hc : Tendsto (fun r : ℝ => Real.cosh (r/2)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun r : ℝ => r/4) (fun r => ?_) (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 4))
    rw [Real.cosh_eq]
    have := Real.add_one_le_exp (r/2)
    have := Real.exp_pos (-(r/2))
    linarith
  have h1 : Tendsto (fun r : ℝ => (Real.cosh (r/2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hc
  have h2 := h1.pow 4
  rw [zero_pow (by norm_num)] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hs : 0 < Real.sinh (r/2) := Real.sinh_pos_iff.mpr (by linarith)
  have hc := Real.cosh_pos (r/2)
  have : Real.sinh r = 2 * Real.sinh (r/2) * Real.cosh (r/2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  rw [this]
  congr 1
  field_simp
