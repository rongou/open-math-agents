import OMAStatements.S_mo_158383
import Mathlib

open Set MeasureTheory OMA.S_mo_158383
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_158383.main := by
  intro Ω ho _ _ u v K hv huv
  rw [eLpNorm_congr_ae huv]
  refine le_trans ?_ le_self_add
  simp only [eLpNorm_exponent_top]
  let M := eLpNormEssSup v (volume.restrict Ω)
  let g := fun x => min ‖v x‖ₑ M
  have ha : ∀ᵐ x ∂volume.restrict Ω, ‖v x‖ₑ ≤ M := ae_le_eLpNormEssSup
  have he : g =ᵐ[volume.restrict Ω] (fun x => ‖v x‖ₑ) :=
    ha.mono fun _ h => min_eq_left h
  have hc := hv.continuous.enorm
  have hc' : Continuous g := hc.min continuous_const
  have hΩ : EqOn g (fun x => ‖v x‖ₑ) Ω :=
    Measure.eqOn_of_ae_eq he hc'.continuousOn hc.continuousOn (by rw [ho.interior_eq]; exact subset_closure)
  refine essSup_le_of_ae_le _ ?_ ⟨⊥, by simp⟩
  filter_upwards [ae_restrict_mem (μ := Measure.hausdorffMeasure 1) isClosed_frontier.measurableSet] with x hx
  exact min_eq_left_iff.mp (hΩ.closure hc' hc (frontier_subset_closure hx))
