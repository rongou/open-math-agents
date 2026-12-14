import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Function
open scoped BigOperators Topology

-- Credit: @JingyuanZhao

/-!
# Differentiability extraction (engine leaf H2)

Proves `OMA.R_..._R1_H2_R1.H2`: for every spatial configuration `space`,
`T.continuation (fun _ => ⟨4, T.centeredTrace⟩) · space` is complex-
differentiable on `orderedTube 2`.

The extraction is a direct application of `T.Properties.reconstruction.analytic`
at `n = 2`.  No `sorry`.
-/

open OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-- The differentiability extraction: `T.Properties order` yields, for every
    spatial configuration `space`, the complex differentiability of
    `T.continuation (fun _ => ⟨4, T.centeredTrace⟩)` on `orderedTube 2`. -/
theorem OMA.solution :
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro g C order T k h1 h2 h3 h4 h5 h6 h7 space
  exact h5.reconstruction.analytic (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) space
