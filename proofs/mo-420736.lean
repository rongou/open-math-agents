-- Upstream: statements/mo-420736.lean (declaration OMA.S_mo_420736.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_420736
import Mathlib

open OMA.S_mo_420736

namespace SB420736

lemma phi_nn (r : ℚ) : 0 ≤ phiFn (r * r) :=
  div_nonneg (by nlinarith [mul_self_nonneg r]) (by nlinarith [mul_self_nonneg r])

lemma psi_nn (r : ℚ) (hr : 0 < r) : 0 ≤ psiFn r :=
  mul_nonneg (by positivity) (phi_nn r)

lemma tan_eq (r : ℚ) (hr : 0 < r) :
    tangentialK r 1 0 = (2 * r * r) / ((r * r + 1) * (r * r * r * r + 3 * r * r + 1)) := by
  have h1 : (1 + r * r) ≠ 0 := by positivity
  have h2 : (r * r + 1) ≠ 0 := by positivity
  have h3 : (r * r * r * r + 3 * r * r + 1) ≠ 0 := by positivity
  have h4 : r ≠ 0 := hr.ne'
  have hB : metricB r 1 = r * (r * r * r * r + 3 * r * r + 1) / (r * r + 1) := by
    simp only [metricB, psiFn, phiFn]; field_simp; ring
  have hBr : metricB_r r 1 = 1 + r * r * (3 * r * r * r * r + 7 * r * r + 6) / ((r * r + 1) * (r * r + 1)) := by
    simp only [metricB_r, psiDeriv]; ring
  have hBt : metricB_tt r 1 0 = -r - 3 * (r * r * r * ((2 + r * r) / (1 + r * r))) := by
    simp only [metricB_tt, psiFn, phiFn]; ring
  simp only [tangentialK, metricA]
  rw [hB, hBr, hBt]
  field_simp
  ring

end SB420736

open SB420736 in
theorem OMA.solution : type_of% @OMA.S_mo_420736.main := by
  refine ⟨fun f f' f'' hf => ⟨?_, fun h => ?_⟩, fun r s => ⟨?_, ?_⟩, fun r s u v hr hs hD => ?_, ⟨fun r hr => ⟨tan_eq r hr, ?_⟩, ?_⟩⟩
  · simp only [warpedKRad, neg_nonpos]
    exact ⟨fun h => by have := mul_nonneg h hf.le; rwa [div_mul_cancel₀ _ hf.ne'] at this, fun h => div_nonneg h hf.le⟩
  · exact div_nonpos_iff.mpr (Or.inr ⟨by nlinarith, by positivity⟩)
  · simp only [metricB, psiFn, cartesianPerturb]; ring
  · have hp := phi_nn r
    simp only [cartesianPerturb]
    exact mul_nonneg (add_nonneg (by linarith) (mul_nonneg (by nlinarith [mul_self_nonneg (r * s)]) (mul_self_nonneg _))) (mul_self_nonneg _)
  · have hps := psi_nn r hr
    have hB : 0 < metricB r s := by
      simp only [metricB]; have : 0 ≤ psiFn r * (s * s * s) := mul_nonneg hps (by positivity); nlinarith [mul_pos hr hs]
    have hrr : 0 ≤ metricB_rr r s := by
      simp only [metricB_rr, psiDeriv2]; positivity
    refine ⟨hB, hrr, ?_⟩
    simp only [radialK]
    exact div_nonpos_iff.mpr (Or.inr ⟨neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_self_nonneg v) hB.le) hrr), hD.le⟩)
  · rw [tan_eq r hr]; positivity
  · norm_num [tangentialK, metricA, metricB_tt, metricB_r, metricB, psiFn, psiDeriv, phiFn]
