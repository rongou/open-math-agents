import OMAStatements.S_mo_119210

namespace LogarithmicSummandProof

open OMA.S_mo_119210
open Filter Topology

private theorem log_two_positive : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private theorem logarithmicIntegralDifference_zero (x : ℝ) (hx : 2 ≤ x) :
    logarithmicIntegralDifference 0 x = (Real.log (Real.log x / Real.log 2) : ℂ) := by
  have hlog : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx)
  calc
    logarithmicIntegralDifference 0 x =
        (∫ u in Real.log 2..Real.log x, ((u⁻¹ : ℝ) : ℂ)) := by
      simp only [logarithmicIntegralDifference, zero_mul, Complex.exp_zero, one_div,
        Complex.ofReal_inv]
    _ = Complex.ofReal (∫ u in Real.log 2..Real.log x, u⁻¹) :=
      intervalIntegral.integral_ofReal (f := fun u : ℝ ↦ u⁻¹)
    _ = (Real.log (Real.log x / Real.log 2) : ℂ) :=
      congrArg Complex.ofReal (integral_inv_of_pos log_two_positive hlog)

private theorem tendsto_log_ratio :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x / Real.log 2)) atTop atTop := by
  have hdiv : Tendsto (fun x : ℝ ↦ Real.log x / Real.log 2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos log_two_positive).2 Real.tendsto_log_atTop
  exact Real.tendsto_log_atTop.comp hdiv

theorem main_proof :
    ∀ (n : ℕ), 0 < n → ∀ (s z : ℂ),
    (z = 1 ∨ riemannZeta z = 0) → (n : ℂ) * s = z →
    (∀ x : ℝ, 2 ≤ x →
      signedSummand n s z x = summandSign z * (Real.log (Real.log x / Real.log 2) : ℂ)) ∧
    Tendsto (fun x : ℝ ↦ (signedSummand n s z x).re) atTop
      (if z = 1 then atTop else atBot) := by
  intro n _hn s z _hz hzs
  have hvalue : ∀ x : ℝ, 2 ≤ x →
      signedSummand n s z x = summandSign z * (Real.log (Real.log x / Real.log 2) : ℂ) := by
    intro x hx
    rw [signedSummand, hzs, sub_self, zero_div, logarithmicIntegralDifference_zero x hx]
  refine ⟨hvalue, ?_⟩
  have hge : ∀ᶠ x : ℝ in atTop, 2 ≤ x := eventually_ge_atTop 2
  by_cases hz : z = 1
  · rw [if_pos hz]
    refine tendsto_log_ratio.congr' (hge.mono ?_)
    intro x hx
    simp only [hvalue x hx, summandSign, if_pos hz, one_mul, Complex.ofReal_re]
  · rw [if_neg hz]
    have hneg : Tendsto (fun x : ℝ ↦ -Real.log (Real.log x / Real.log 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_log_ratio
    refine hneg.congr' (hge.mono ?_)
    intro x hx
    simp only [hvalue x hx, summandSign, if_neg hz, neg_one_mul, Complex.neg_re,
      Complex.ofReal_re]

end LogarithmicSummandProof

theorem OMA.solution : type_of% @OMA.S_mo_119210.main := LogarithmicSummandProof.main_proof
