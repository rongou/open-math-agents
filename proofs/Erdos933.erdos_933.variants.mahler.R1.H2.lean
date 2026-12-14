import OMAReductions.R_Erdos933_erdos_933_variants_mahler_R1
import Mathlib

-- Original proof: @ivillar.
/-! Choose the infimum of the admissible positive exponents, plus 1/n.
Its convergence follows directly from the order characterization of limits;
the reciprocal supplies the strict margin needed for the final bound. -/

open Filter Asymptotics
open scoped Topology

theorem OMA.solution : OMA.R_Erdos933_erdos_933_variants_mahler_R1.H2 := by
  intro F hF
  let s (n : ℕ) : Set ℝ := {ε | 0 < ε ∧ F n < (n : ℝ) ^ (1 + ε)}
  have hb (n) : BddBelow (s n) := ⟨0, fun ε hε => hε.1.le⟩
  have hp (n) : 0 ≤ sInf (s n) := Real.sInf_nonneg fun ε hε => hε.1.le
  have hi : Tendsto (fun n => sInf (s n)) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans_le (hp n)
    · intro a ha
      filter_upwards [hF (a / 2) (by positivity)] with n hn
      exact (csInf_le (hb n) ⟨by positivity, hn⟩).trans_lt (by linarith)
  refine ⟨fun n => sInf (s n) + 1 / (n : ℝ), (isLittleO_one_iff ℝ).mpr ?_, ?_⟩
  · simpa using hi.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  · filter_upwards [hF 1 one_pos, eventually_ge_atTop 1] with n hn h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
    have hlt : sInf (s n) < sInf (s n) + 1 / (n : ℝ) := by
      linarith [one_div_pos.mpr hn0]
    obtain ⟨ε, hε, hεlt⟩ := exists_lt_of_csInf_lt (s := s n) ⟨1, one_pos, hn⟩ hlt
    exact hε.2.trans_le (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast h1) (by linarith))
