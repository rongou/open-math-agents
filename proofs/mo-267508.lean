import OMAStatements.S_mo_267508
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_267508.main := by
  intro n a c L hc
  let E := EuclideanSpace ℝ (Fin n)
  let F := comap (fun ξ : E => ‖ξ‖) atTop
  have hN : Tendsto (fun ξ : E => ‖ξ‖) F atTop := tendsto_comap
  have hi := tendsto_inv_atTop_zero.comp hN
  refine squeeze_zero' (t₀ := F) (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using hi.const_mul ((‖a‖ + ‖L‖) / ‖c‖))
  filter_upwards [hN.eventually_ge_atTop 1] with ξ hx
  have hp : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hx
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hnum : ‖a + L ξ‖ ≤ (‖a‖ + ‖L‖) * ‖ξ‖ := by
    calc
      ‖a + L ξ‖ ≤ ‖a‖ + ‖L ξ‖ := norm_add_le _ _
      _ ≤ ‖a‖ * ‖ξ‖ + ‖L‖ * ‖ξ‖ :=
        add_le_add (le_mul_of_one_le_right (norm_nonneg _) hx) (L.le_opNorm ξ)
      _ = _ := by ring
  rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖ξ‖)]
  calc
    _ ≤ ((‖a‖ + ‖L‖) * ‖ξ‖) / (‖c‖ * ‖ξ‖ ^ 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp

