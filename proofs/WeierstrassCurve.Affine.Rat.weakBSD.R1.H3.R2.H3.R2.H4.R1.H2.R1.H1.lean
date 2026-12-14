import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1
import Mathlib

/-!
# Exponentially accurate truncation of Fourier logarithmic moments

Evaluate the q-expansion at height c/4 for an absolute coefficient
majorant. On t>1 the remaining exponential supplies geometric decay in
the cutoff m and an integrable bound in t. This works without a Fricke
identity or any arithmetic hypothesis on the modular form.
-/

open Filter MeasureTheory Set UpperHalfPlane
open scoped Topology

namespace FourierLogMoments

private theorem q_axis {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasSum (fun n : ℕ => (qExpansion 1 f).coeff (n+1) *
      (Real.exp (-(2 * Real.pi * c * (n+1) * t)) : ℂ))
      (f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))) := by
  let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have hper : (1:ℝ) ∈ Γ.strictPeriods := by
    change (1:ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  let _ : Fact (IsCusp OnePoint.infty Γ) :=
    ⟨Γ.isCusp_of_mem_strictPeriods zero_lt_one hper⟩
  let τ := ofComplex (Complex.I * ((c*t : ℝ) : ℂ))
  have hs := ModularForm.hasSum_qExpansion f zero_lt_one hper τ
  have hz := CuspFormClass.qExpansion_coeff_zero f zero_lt_one hper
  have hshift := (hasSum_nat_add_iff' 1).mpr hs
  rw [Finset.sum_range_one,hz,zero_mul,sub_zero] at hshift
  refine hshift.congr_fun ?_
  intro n
  simp [τ,Function.Periodic.qParam, ofComplex_apply_eq_ite, mul_pos hc ht,
    ← Complex.exp_nat_mul,Complex.ofReal_exp]
  grind [Complex.I_sq]

private theorem axis_continuous {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun t : ℝ => f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))) (Ioi 1) := by
  apply (ModularFormClass.continuous f).comp_continuousOn
  refine UpperHalfPlane.continuousOn_ofComplex_I_mul.comp
    (continuous_const.mul continuous_id).continuousOn ?_
  intro t ht
  exact mul_pos hc (zero_lt_one.trans ht)

private theorem log_exp_integrable (j : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => (Real.log t)^j * Real.exp (-(b*t))) (Ioi 1) := by
  have hpow : IntegrableOn (fun t : ℝ => t^j * Real.exp (-(b*t))) (Ioi 0) := by
    simpa only [Real.rpow_one,Real.rpow_natCast, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (j:ℝ)) (p := 1) (b := b)
        (by linarith [(Nat.cast_nonneg (α := ℝ) j)]) zero_lt_one hb
  refine (hpow.mono_set (Ioi_subset_Ioi zero_le_one)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 1 < t := ht
  have ht0 := zero_lt_one.trans ht'
  have hlog := Real.log_nonneg ht'.le
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog
    ((Real.log_le_sub_one_of_pos ht0).trans (by linarith)) j) (Real.exp_pos _).le

private theorem geometric_tail {a : ℕ → ℂ} {F : ℝ → ℂ} {c : ℝ}
    (hc : 0 < c) (hs : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ => a n * (Real.exp (-(2 * Real.pi * c * (n+1) * t)) : ℂ)) (F t)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (t : ℝ), 1 < t →
      ‖F t - ∑ n ∈ Finset.range m, a n * (Real.exp (-(2 * Real.pi * c * (n+1) * t)) : ℂ)‖ ≤
        K * Real.exp (-(Real.pi*c*t)) * Real.exp (-(Real.pi*c*m/2)) := by
  let b := Real.pi*c
  have hb : 0 < b := by unfold b; positivity
  let r := Real.exp (-(b/2))
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr0 : 0 < r := Real.exp_pos _
  let g := fun n : ℕ => a n * (Real.exp (-(2 * Real.pi * c * (n+1) * (1/4))) : ℂ)
  have hsum : Summable (fun n => ‖g n‖) := (hs (1/4) (by norm_num)).summable.norm
  let C := ∑' n, ‖g n‖
  have hC : 0 ≤ C := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨C / (1-r),div_nonneg hC (sub_nonneg.mpr hr.le),?_⟩
  intro m t ht
  have hp (k : ℕ) : r^k = Real.exp (-(Real.pi*c*k/2)) := by
    unfold r b
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hbd (n : ℕ) :
      ‖a n * (Real.exp (-(2 * Real.pi * c * (n+1) * t)) : ℂ)‖ ≤
        (C * Real.exp (-(b*t))) * r^n := by
    have hn : ‖g n‖ ≤ C := hsum.le_tsum n (fun _ _ => norm_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le) (pow_nonneg hr0.le n))
    unfold g b
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      hp, mul_assoc ‖a n‖ (Real.exp _) (Real.exp _), ← Real.exp_add,
      mul_assoc ‖a n‖ (Real.exp _) (Real.exp _), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have htn : (n:ℝ) ≤ n*t := le_mul_of_one_le_right (by positivity) ht.le
    have hineq : ((n:ℝ)+1)*(1/2) + t + n/2 ≤ 2*(n+1)*t := by
      nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
    have hh := mul_le_mul_of_nonneg_left hineq hb.le
    unfold b at hh
    linarith only [hh]
  rw [norm_sub_rev]
  refine (norm_sub_le_of_geometric_bound_of_hasSum hr hbd
    (hs t (zero_lt_one.trans ht)) m).trans_eq ?_
  rw [hp]
  unfold b
  ring

private theorem integral_tail {a : ℕ → ℂ} {F : ℝ → ℂ} {c : ℝ}
    (hc : 0 < c) (hF : ContinuousOn F (Ioi 1))
    (hs : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ => a n * (Real.exp (-(2 * Real.pi * c * (n+1) * t)) : ℂ)) (F t)) :
    ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧ ∀ j : ℕ,
      IntegrableOn (fun t => (Real.log t)^j • F t) (Ioi 1) ∧
      ∀ m : ℕ,
        ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) -
          ∑ n ∈ Finset.range m, a n *
            (((∫ t in Ioi (1:ℝ), (Real.log t)^j *
              Real.exp (-(2 * Real.pi * c * (n+1) * t))) : ℝ) : ℂ)‖ ≤
          B j * Real.exp (-(Real.pi * c * m / 2)) := by
  obtain ⟨K,hK,hbd⟩ := geometric_tail hc hs
  let g := fun j : ℕ => fun t : ℝ => K * ((Real.log t)^j * Real.exp (-(Real.pi*c*t)))
  have hg (j) : IntegrableOn (g j) (Ioi 1) :=
    (log_exp_integrable j (mul_pos Real.pi_pos hc)).const_mul K
  refine ⟨fun j => ∫ t in Ioi (1:ℝ), g j t,?_,?_⟩
  · intro j
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hlog := Real.log_nonneg (le_of_lt (show 1 < t from ht))
    unfold g
    positivity
  intro j
  let U := fun t => (Real.log t)^j • F t
  let X := fun (n : ℕ) (t : ℝ) => a n *
    (((Real.log t)^j * Real.exp (-(2 * Real.pi * c * (n+1) * t)) : ℝ) : ℂ)
  let D := fun m : ℕ => Real.exp (-(Real.pi * c * m / 2))
  let S := fun (m : ℕ) (t : ℝ) => ∑ n ∈ Finset.range m, X n t
  have hw (m : ℕ) : ∀ᵐ t ∂(volume.restrict (Ioi (1:ℝ))),
      ‖U t - S m t‖ ≤ g j t * D m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 1 < t := ht
    have hl := pow_nonneg (Real.log_nonneg ht'.le) j
    have he : U t - S m t = (Real.log t)^j •
        (F t - ∑ n ∈ Finset.range m, a n *
          (Real.exp (-(2 * Real.pi * c * (n+1) * t)) : ℂ)) := by
      rw [smul_sub,Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [X,Complex.ofReal_mul,Complex.real_smul]
      ring
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hl]
    exact (mul_le_mul_of_nonneg_left (hbd m t ht') hl).trans_eq (by unfold g D; ring)
  have hx (n : ℕ) : IntegrableOn (X n) (Ioi 1) :=
    (log_exp_integrable j (by positivity : 0 < 2 * Real.pi * c * (n+1))).ofReal.const_mul (a n)
  have hU : IntegrableOn U (Ioi 1) := by
    have hlog : ContinuousOn Real.log (Ioi 1) :=
      continuousOn_id.log (fun t ht => (zero_lt_one.trans (show 1 < t from ht)).ne')
    refine ((hg j).mul_const (D 0)).mono'
      (((hlog.pow j).smul hF).aestronglyMeasurable measurableSet_Ioi) ?_
    simpa only [S,Finset.range_zero,Finset.sum_empty,sub_zero] using hw 0
  refine ⟨hU, fun m => ?_⟩
  have hi : (∫ t in Ioi (1:ℝ), S m t) =
      ∑ n ∈ Finset.range m, a n *
        (((∫ t in Ioi (1:ℝ), (Real.log t)^j *
          Real.exp (-(2 * Real.pi * c * (n+1) * t))) : ℝ) : ℂ) := by
    unfold S
    rw [integral_finsetSum _ (fun n _ => hx n)]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold X
    rw [integral_const_mul,integral_complex_ofReal]
  rw [← hi,← integral_sub hU (integrable_finsetSum _ (fun n _ => hx n))]
  exact (norm_integral_le_of_norm_le ((hg j).mul_const (D m)) (hw m)).trans_eq
    (integral_mul_const _ _)

end FourierLogMoments

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1.H1 := by
  intro N _ f c hc
  let a := fun n : ℕ => (qExpansion 1 f).coeff (n+1)
  simpa only [Nat.cast_add,Nat.cast_one] using
    FourierLogMoments.integral_tail (a := a) hc (FourierLogMoments.axis_continuous f hc)
      (fun _ ht => FourierLogMoments.q_axis f hc ht)
