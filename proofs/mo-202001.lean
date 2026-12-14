import OMAStatements.S_mo_202001
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_202001.main := by
  intro M inst vol h f K p hh hf hp hK hm
  rcases eq_or_lt_of_le hp with he | hp'
  · subst p
    simp only [one_div_one, ENNReal.rpow_one, eLpNorm']
    calc
      _ ≤ ∫⁻ y, K * ‖f y‖ₑ ∂vol := lintegral_mono fun y => mul_le_mul_left (hK y) _
      _ = _ := lintegral_const_mul'' K hf.enorm
  let q := p.conjExponent
  have hc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp'
  have hq := (Real.holderConjugate_iff.mp hc.symm).1
  have hpos : 0 ≤ 1 / q := by positivity
  have hsub : 0 ≤ q - 1 := by linarith
  have hi : (∫⁻ y, h y ^ q ∂vol) ≤ K ^ (q-1) := by
    calc
      _ ≤ ∫⁻ y, K ^ (q-1) * h y ∂vol := by
        apply lintegral_mono
        intro y
        calc
          _ = h y ^ (q-1) * h y := by simpa using (ENNReal.rpow_add_of_nonneg (x := h y) (q-1) 1 hsub zero_le_one)
          _ ≤ _ := mul_le_mul_left (ENNReal.rpow_le_rpow (hK y) hsub) _
      _ = _ := lintegral_const_mul'' _ hh.aemeasurable
      _ ≤ _ := by simpa using mul_le_mul_right hm (K ^ (q-1))
  have he : (q-1)*(1/q) = 1/p := by
    have ha := hc.inv_add_inv_eq_one
    rw [sub_mul, one_mul, one_div, mul_inv_cancel₀ (by linarith : q ≠ 0), one_div]
    linarith
  have hb := ENNReal.rpow_le_rpow hi hpos
  rw [← ENNReal.rpow_mul, he] at hb
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq vol hc.symm hh.aemeasurable hf.enorm).trans (mul_le_mul_left hb _)
