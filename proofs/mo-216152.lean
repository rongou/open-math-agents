import OMAStatements.S_mo_216152
import Mathlib

namespace OMA.Aux216152
open MeasureTheory Set OMA.S_mo_216152

theorem mainaux : ∀ a c : ℝ, 0 < a →
    ∃ f : ℝ → ℝ, IsProbDensityOnIoi f ∧
      ∀ s : ℂ, 0 < s.re →
        MellinConvergent (fun x => (f x : ℂ)) s ∧
          mellin (fun x => (f x : ℂ)) s = (a : ℂ) ^ ((c : ℂ) * (s - 1)) * Complex.Gamma s := by
  intro a c ha
  set b : ℝ := a ^ (-c) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos ha _
  have hE : ∀ s : ℂ, 0 < s.re → MellinConvergent (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) s := by
    intro s hs
    have := Complex.GammaIntegral_convergent hs
    unfold MellinConvergent
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp [mul_comm]
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-(b * x))) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x)) 0 hb0).2
      (by simpa using exp_neg_integrableOn_Ioi 0 zero_lt_one)
    exact this
  refine ⟨fun x => b * Real.exp (-(b * x)), ⟨?_, ?_, hint.const_mul b, ?_⟩, ?_⟩
  · fun_prop
  · intro x _; positivity
  · rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x)) 0 hb0]
    rw [mul_zero, integral_exp_neg_Ioi_zero]
    simp
    field_simp
  · intro s hs
    have h1 : (fun x : ℝ => ((b * Real.exp (-(b * x)) : ℝ) : ℂ)) =
        fun x => (b : ℂ) • (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) (b * x) := by
      funext x; simp
    rw [h1]
    refine ⟨(MellinConvergent.const_smul (MellinConvergent.comp_mul_left hb0 |>.2 (hE s hs)) _), ?_⟩
    rw [mellin_const_smul]
    erw [mellin_comp_mul_left (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) s hb0]
    rw [← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hs]
    have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
    have e1 : (b : ℂ) = (a : ℂ) ^ ((-c : ℝ) : ℂ) := by
      rw [hb, Complex.ofReal_cpow ha.le]
    have e2 : (b : ℂ) ^ (-s) * (b : ℂ) = (a : ℂ) ^ ((c : ℂ) * (s - 1)) := by
      have : (b : ℂ) ^ (-s) * (b : ℂ) = (b : ℂ) ^ (-s + 1) := by
        rw [Complex.cpow_add _ _ hbc, Complex.cpow_one]
      rw [this, e1, ← Complex.cpow_mul]
      · congr 1; push_cast; ring
      · have : (Complex.log (a:ℂ)).im = 0 := by
          rw [← Complex.ofReal_log ha.le]; simp
        simp [this]
        exact Real.pi_pos
      · have : (Complex.log (a:ℂ)).im = 0 := by
          rw [← Complex.ofReal_log ha.le]; simp
        simp [this]
        linarith [Real.pi_pos]
    rw [smul_eq_mul, smul_eq_mul, ← e2]
    ring


end OMA.Aux216152

theorem OMA.solution : type_of% @OMA.S_mo_216152.main := OMA.Aux216152.mainaux
