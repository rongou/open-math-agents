import OMAStatements.S_mo_142767
import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal

open OMA.S_mo_142767



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_142767.main) := by
  intro h
  let x (n : ℕ) : Fin 1 → ℝ := fun _ => ((n : ℝ) + 1)⁻¹
  let z : Fin 1 → ℝ := 0
  have hx : Tendsto x atTop (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro i
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun (n : ℕ) => le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))
        tendsto_natCast_atTop_atTop)
  have hne (n : ℕ) : x n ≠ z := by
    intro e
    exact (by positivity : 0 < ((n : ℝ) + 1)⁻¹).ne' (congrFun e 0)
  have hint : IntegralsConverge (fun n => Measure.dirac (x n)) (Measure.dirac z) := by
    intro f hf
    simpa only [integral_dirac, Function.comp_def] using (hf.continuous.continuousAt.tendsto.comp hx)
  have hs := h 1 _ _ hint {z} (measurableSet_singleton z)
  aesop
