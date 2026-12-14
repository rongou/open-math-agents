import OMAStatements.S_mo_200670
import Mathlib

open Complex

namespace OMA.P200670

/-- The derivative of the trigonometric polynomial. -/
noncomputable def dtrig (S : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ S, c n * (exp (2 * Real.pi * I * n * x) * (2 * Real.pi * I * n))

lemma hd (S : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (OMA.S_mo_200670.trig S c) (dtrig S c x) x := by
  unfold OMA.S_mo_200670.trig dtrig
  apply HasDerivAt.fun_sum
  intro n _
  have h1 : HasDerivAt (fun y : ℝ => (2 * Real.pi * I * n * y : ℂ)) (2 * Real.pi * I * n) x := by
    have := ((hasDerivAt_id x).ofReal_comp).const_mul (2 * Real.pi * I * n : ℂ)
    simpa using this
  exact (h1.cexp).const_mul (c n)

lemma cont (S : Finset ℤ) (c : ℤ → ℂ) : Continuous (dtrig S c) := by
  unfold dtrig; fun_prop

lemma trig_one (S : Finset ℤ) (c : ℤ → ℂ) :
    OMA.S_mo_200670.trig S c 1 = OMA.S_mo_200670.trig S c 0 := by
  unfold OMA.S_mo_200670.trig
  refine Finset.sum_congr rfl fun n _ => ?_
  have : (2 * Real.pi * I * n * ((1 : ℝ) : ℂ)) = n * (2 * Real.pi * I) := by push_cast; ring
  rw [this, exp_int_mul_two_pi_mul_I]
  simp

lemma pt (z : ℂ) : 1 - 2 * z.re ≤ ‖1 - z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

lemma low (S : Finset ℤ) (c : ℤ → ℂ) :
    1 ≤ ∫ x in (0 : ℝ)..1, ‖1 - dtrig S c x‖ ^ 2 := by
  have hQ : ∀ x : ℝ, HasDerivAt (fun y => (OMA.S_mo_200670.trig S c y).re) (dtrig S c x).re x :=
    fun x => by
      exact (Complex.reCLM.hasFDerivAt).comp_hasDerivAt x (hd S c x)
  have hint : ∫ x in (0 : ℝ)..1, (dtrig S c x).re = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hQ x)
      ((Complex.continuous_re.comp (cont S c)).intervalIntegrable _ _), trig_one]
    simp
  have hc : Continuous fun x => (dtrig S c x).re := Complex.continuous_re.comp (cont S c)
  calc (1 : ℝ) = ∫ x in (0 : ℝ)..1, (1 - 2 * (dtrig S c x).re) := by
        rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, hint]
        · simp
        · exact intervalIntegrable_const
        · exact (hc.const_mul 2).intervalIntegrable _ _
    _ ≤ ∫ x in (0 : ℝ)..1, ‖1 - dtrig S c x‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on zero_le_one
        · exact (continuous_const.sub (hc.const_mul 2)).intervalIntegrable _ _
        · exact ((continuous_const.sub (cont S c)).norm.pow 2).intervalIntegrable _ _
        · intro x _; exact pt _

end OMA.P200670

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200670.main) := by
  intro h
  obtain ⟨S, c, hlt⟩ := h (fun x => (x : ℂ)) Complex.ofRealCLM.contDiff (1 / 2) (by norm_num)
  have hf : deriv (fun x : ℝ => (x : ℂ)) = fun _ => 1 := by
    funext x; exact ((hasDerivAt_id x).ofReal_comp).deriv.trans (by simp)
  have hp : deriv (OMA.S_mo_200670.trig S c) = OMA.P200670.dtrig S c := by
    funext x; exact (OMA.P200670.hd S c x).deriv
  rw [hf, hp] at hlt
  have h1 := OMA.P200670.low S c
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..1, ‖(x : ℂ) - OMA.S_mo_200670.trig S c x‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => by positivity)
  linarith
