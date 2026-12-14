import OMAStatements.S_arxiv_2302_10249
import Mathlib
open MeasureTheory
open scoped ENNReal
open OMA.S_arxiv_2302_10249

private lemma mom_ne {α : Type} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p : ℝ} (hp : 0 < p) : renyiMoment p μ ν ≠ 0 := by
  classical
  unfold renyiMoment
  split_ifs with h
  · intro hz
    have H := (lintegral_eq_zero_iff' ((μ.measurable_rnDeriv ν).pow_const p).aemeasurable).mp hz
    have HH : μ.rnDeriv ν =ᵐ[ν] 0 := by
      filter_upwards [H] with x hx
      simpa [ENNReal.rpow_eq_zero_iff, hp, hp.not_gt] using hx
    have hh := lintegral_congr_ae HH
    simp [Measure.lintegral_rnDeriv h] at hh
  · simp_all

private lemma moment_bound {α : Type} [MeasurableSpace α] (μ ν π : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π] (q l : ℝ) (hq : 1 < q) (hl : 0 < l) (hl' : l < 1) : renyiMoment q μ π ≤ renyiMoment (q/l) μ ν ^ l * renyiMoment ((q-l)/(1-l)) ν π ^ (1-l) := by
  classical
  have hs : 0 < 1-l := by linarith
  have ht : 0 < q-l := by linarith
  have hp : 0 < q := by linarith
  by_cases h : μ ≪ ν
  case neg =>
    have he : renyiMoment (q/l) μ ν = ⊤ := by simp [renyiMoment,h]
    rw [he, ENNReal.top_rpow_of_pos hl, ENNReal.top_mul]
    · exact le_top
    · simp [ENNReal.rpow_eq_zero_iff, mom_ne ν π (div_pos ht hs), hs.not_gt] 
  by_cases k : ν ≪ π
  case neg =>
    have hn := mom_ne μ ν (div_pos hp hl)
    simp only [renyiMoment, if_pos h] at hn
    simp [renyiMoment, k, h, ENNReal.top_rpow_of_pos hs, ENNReal.mul_top, ENNReal.rpow_eq_zero_iff, hn, hl.not_gt]
  simp only [renyiMoment, if_pos h, if_pos k, if_pos (h.trans k)]
  let f := μ.rnDeriv ν
  let g := ν.rnDeriv π
  have hc : (1/l).HolderConjugate (1/(1-l)) := by constructor <;> field_simp <;> nlinarith
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq π hc (f := fun x => f x ^ q * g x ^ l) (g := fun x => g x ^ (q-l)) (by dsimp [f,g]; fun_prop) (by dsimp [g]; fun_prop)
  rw [← lintegral_rnDeriv_mul k (f := fun x => f x ^ (q/l)) (by dsimp [f]; fun_prop)]
  convert H using 1
  · apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := π) h] with x hx
    change f x * g x = _ at hx
    rw [← hx, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    change _ = f x ^ q * g x ^ l * g x ^ (q-l)
    rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ hl.le ht.le, add_sub_cancel]
  · congr 1
    · simp only [one_div, inv_inv, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hl.le), ← ENNReal.rpow_mul, mul_inv_cancel₀ hl.ne', ENNReal.rpow_one, div_eq_mul_inv, mul_comm, one_mul, mul_one, g]
    · simp [one_div, ← ENNReal.rpow_mul, div_eq_mul_inv]
      grind

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10249.main := by
  intro α _ μ ν π _ _ _ q l hq hl hl'
  have H := ENNReal.log_le_log (moment_bound μ ν π q l hq hl hl')
  rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_rpow] at H
  unfold renyi
  have hb : 0 ≤ ((↑((q-1)⁻¹) : EReal)) := by exact_mod_cast inv_nonneg.mpr (sub_nonneg.mpr hq.le)
  refine (mul_le_mul_of_nonneg_left H hb).trans_eq ?_
  have hd (x y : EReal) : (↑((q-1)⁻¹) : EReal) * (x+y) = ↑((q-1)⁻¹)*x + ↑((q-1)⁻¹)*y := by
    induction x using EReal.rec <;> induction y using EReal.rec <;> simp [EReal.coe_pos.mpr (inv_pos.mpr (sub_pos.mpr hq)), EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr (sub_pos.mpr hq))), EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr (sub_pos.mpr hq))), ← EReal.coe_mul, ← EReal.coe_add, mul_add]
  rw [hd, ← mul_assoc, ← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, ← EReal.coe_mul]
  have ha : q/l - 1 = (q-l)/l := by field_simp
  have hc : (q-l)/(1-l)-1 = (q-1)/(1-l) := by field_simp [show 1-l ≠ 0 by linarith] <;> ring
  rw [ha,hc]
  congr 2 <;> congr 1 <;> field_simp [show q-l ≠ 0 by linarith, show q-1 ≠ 0 by linarith] <;> ring
