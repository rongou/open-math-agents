import OMAStatements.S_mo_245100
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_245100.main := by
  intro 𝕜 E ι _ _ _ l f g
  simp only [Metric.tendsto_nhds, dist_eq_norm]
  refine ⟨fun h B ⟨R, hR⟩ ε he => ?_, fun h ε he => ?_⟩
  · filter_upwards [h (ε / (|R| + 1)) (by positivity)] with i hi x hx
    calc ‖f i x - g x‖ ≤ ‖f i - g‖ * (|R| + 1) := ((f i - g).le_opNorm x).trans (by gcongr; linarith [hR x hx, le_abs_self R])
      _ < ε := (lt_div_iff₀ (by positivity)).1 hi
  filter_upwards [h {x | ‖x‖ ≤ 1} ⟨1, fun _ hx => hx⟩ (ε / 2) (half_pos he)] with i hi
  exact ((f i - g).opNorm_le_of_unit_norm (half_pos he).le fun x hx => (hi x hx.le).le).trans_lt (half_lt_self he)
