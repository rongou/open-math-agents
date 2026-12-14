import OMAStatements.S_mo_261512
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_261512
open MeasureTheory Set

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_261512.main) := by
  intro h
  obtain ⟨E, hE, h1, h2, g, hg, hae⟩ := h 1 4 one_pos (by norm_num)
  have hs : Real.sqrt (1 * 4) = 2 := by
    rw [show (1:ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have : IsFiniteMeasure cell := by unfold cell; infer_instance
  have heq : g =ᵐ[cell] fun x => E.indicator (fun _ => (2:ℝ)) x + Eᶜ.indicator (fun _ => (1/2:ℝ)) x := by
    filter_upwards [hae] with x hx
    rw [hs] at hx
    by_cases hx' : x ∈ E
    · simp only [hx', if_true] at hx
      simp [hx']; linarith
    · simp only [hx', if_false] at hx
      simp [hx']
      linarith
  rw [integral_congr_ae heq, integral_add, integral_indicator hE, integral_indicator hE.compl,
    setIntegral_const, setIntegral_const, h1, h2] at hg
  · norm_num at hg
  · exact (integrable_const _).indicator hE
  · exact (integrable_const _).indicator hE.compl

end OMA.S_mo_261512

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261512.main) := OMA.S_mo_261512.disproof_aux
