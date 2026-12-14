import OMAStatements.S_mo_280717
import Mathlib

open Filter Set MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_280717.main := by
  intro n f hf ⟨C, hc, hbound⟩ x a T ha hx hblow hsq
  let g := fun t => C * (1 + ‖x t‖^2)
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo a T) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hg : IntegrableOn g (Ioo a T) := (hone.add hsq).const_mul C
  let K := ∫ t in Ioo a T, g t
  obtain ⟨b, hb, hbig⟩ := (Eventually.and (Ioo_mem_nhdsLT ha) (hblow.eventually_gt_atTop (K + ‖x a‖))).exists
  have sub : Ioc a b ⊆ Ioo a T := fun t ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
  have der : ∀ t ∈ uIcc a b, HasDerivAt x (f (x t)) t := by
    rw [uIcc_of_le hb.1.le]
    exact fun t ht => hx t ⟨ht.1, ht.2.trans_lt hb.2⟩
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt der
    (hf.comp_continuousOn fun t ht => (der t ht).continuousAt.continuousWithinAt).intervalIntegrable
  have hnorm : ‖x b - x a‖ ≤ K := by
    rw [← ftc]
    calc
      _ ≤ ∫ t in a..b, g t := intervalIntegral.norm_integral_le_of_norm_le hb.1.le
        (Eventually.of_forall fun t _ => hbound _) ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        hb.1.le).2 (hg.mono_set sub))
      _ ≤ K := by
        rw [intervalIntegral.integral_of_le hb.1.le]
        exact setIntegral_mono_set hg (Eventually.of_forall fun t => mul_nonneg hc (by positivity))
          (Eventually.of_forall fun _ ht => sub ht)
  linarith [norm_sub_norm_le (x b) (x a)]
