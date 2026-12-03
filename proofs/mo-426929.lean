import OMAStatements.S_mo_426929
import Mathlib
open MeasureTheory Set OMA.S_mo_426929
open scoped ENNReal
private noncomputable def F (a x : ℝ) : ℝ≥0∞ := if 0 < x then ENNReal.ofReal (x ^ a) else 0
private theorem measF (a : ℝ) : Measurable (F a) := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
private theorem level {u a b : ℝ} (hu : 0 < u) (hb : b < 0) (hab : a*b=1) : distF (F a) u = ENNReal.ofReal (u ^ b) := by
  have he : {x | ENNReal.ofReal u < F a x} = Ioo 0 (u ^ b) := by
    ext x
    by_cases hx : 0 < x
    · change (ENNReal.ofReal u < (if 0 < x then ENNReal.ofReal (x^a) else 0)) ↔ 0 < x ∧ x < u^b
      rw [if_pos hx, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le, and_iff_right hx]
      have h := Real.rpow_lt_rpow_iff_of_neg (Real.rpow_pos_of_pos hx a) hu hb
      rwa [← Real.rpow_mul hx.le, hab, Real.rpow_one, iff_comm] at h
    · simp [F,hx]
  simp [distF,he,Real.volume_Ioo]
private theorem weakF : weak (fun t => t ^ (1/(4/3:ℝ))) (F (-(3/4))) := by
  refine ⟨1,by simp,?_⟩
  intro u hu
  change ENNReal.ofReal u * distF _ u ^ (1/(4/3:ℝ)) ≤ 1
  rw [level (b:= -(4/3)) hu (by norm_num) (by norm_num), ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hu.le _) (by norm_num), ← Real.rpow_mul hu.le, ← ENNReal.ofReal_mul hu.le]
  nth_rw 1 [← Real.rpow_one u]
  rw [← Real.rpow_add hu]
  norm_num
private theorem lower (x : ℝ) : F (-(1/2)) x ≤ conv (F (-(3/4))) (F (-(3/4))) x := by
  by_cases hx : 0 < x
  · let a : ℝ := -(3/4)
    let k := ENNReal.ofReal (x^a)
    calc
      _ = ∫⁻ _ : ℝ in Ioo 0 x, k*k := by
        simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, k, F,if_pos hx]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hx]
        nth_rw 3 [← Real.rpow_one x]
        rw [← Real.rpow_add hx]; norm_num [a]
      _ ≤ ∫⁻ y in Ioo 0 x, F a y * F a (x-y) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro y hy
        have hd : 0 < x-y := sub_pos.mpr hy.2
        simp only [F,if_pos hy.1,if_pos hd]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hy.1 hy.2.le (by norm_num [a]))) (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hd (by linarith [hy.1]) (by norm_num [a])))
      _ ≤ _ := lintegral_mono_set (subset_univ _) |>.trans_eq (by simp [conv,a])
  · simp [F,hx]
theorem OMA.solution : type_of% @OMA.S_mo_426929.main := by
  refine ⟨4/3,4/3,2,by norm_num,by norm_num,by norm_num,?_,F (-(3/4)),F (-(3/4)),measF _,measF _,weakF,weakF,?_⟩
  · intro s hs
    rw [← Real.rpow_add hs]
    nth_rw 1 [← Real.rpow_one s]
    rw [← Real.rpow_add hs]
    norm_num
  · intro H
    apply not_integrableOn_Ioi_rpow (-1)
    refine ⟨(by fun_prop : Measurable (fun x : ℝ => x ^ (-1:ℝ))).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).2 (lt_of_le_of_lt ?_ H.lt_top)⟩
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu using Real.rpow_nonneg (le_of_lt hu) _
    · apply setLIntegral_mono' measurableSet_Ioi
      intro u hu
      have hd : distF (F (-(1/2))) u ≤ distF (conv (F (-(3/4))) (F (-(3/4)))) u := measure_mono (fun x hx => lt_of_lt_of_le hx (lower x))
      rw [level (b:= -2) hu (by norm_num) (by norm_num)] at hd
      have z := ENNReal.rpow_le_rpow hd (by norm_num : 0 ≤ 1/(2:ℝ))
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (by norm_num), ← Real.rpow_mul (le_of_lt hu)] at z
      convert z using 1 <;> norm_num
