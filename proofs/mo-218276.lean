import OMAStatements.S_mo_218276
import Mathlib

/-!
Each term `mu ^ (-s) - lam ^ (-s)` has derivative `log lam - log mu` at `0`. Summing and using
`log` of products, the perturbation adds `log ∏ lam - log ∏ mu = -log detS` to the derivative at
`0`, and then `exp (-(d - log detS)) = detS * exp (-d)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218276.main := by
  intro m ζP lam mu detS hP hlam hmu hdet hprod ζPS
  have hd : ∀ i, HasDerivAt (fun s : ℝ => mu i ^ (-s) - lam i ^ (-s))
      (Real.log (mu i) * -1 * mu i ^ (-(0:ℝ)) - Real.log (lam i) * -1 * lam i ^ (-(0:ℝ))) 0 :=
    fun i => (HasDerivAt.const_rpow (hmu i) (hasDerivAt_neg' (0:ℝ))).sub (HasDerivAt.const_rpow (hlam i) (hasDerivAt_neg' (0:ℝ)))
  have e : ∀ i, Real.log (mu i) * -1 * mu i ^ (-(0:ℝ)) - Real.log (lam i) * -1 * lam i ^ (-(0:ℝ))
      = Real.log (lam i) - Real.log (mu i) := by
    intro i
    rw [neg_zero, Real.rpow_zero, Real.rpow_zero]
    ring
  have hv : ∑ i, (Real.log (mu i) * -1 * mu i ^ (-(0:ℝ)) - Real.log (lam i) * -1 * lam i ^ (-(0:ℝ)))
      = -Real.log detS := by
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib,
      ← Real.log_prod (fun i _ => (hlam i).ne'), ← Real.log_prod (fun i _ => (hmu i).ne'), hprod,
      Real.log_mul hdet.ne' (Finset.prod_pos (fun i _ => hlam i)).ne']
    ring
  have H0 := hP.hasDerivAt.add (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i))
  have H : HasDerivAt ζPS (deriv ζP 0 + -Real.log detS) 0 := H0.congr_deriv (by rw [hv])
  refine ⟨H.differentiableAt, ?_, ?_⟩
  · rw [H.deriv]
    ring
  · unfold OMA.S_mo_218276.detZeta
    rw [H.deriv, show -(deriv ζP 0 + -Real.log detS) = Real.log detS + -deriv ζP 0 by ring,
      Real.exp_add, Real.exp_log hdet]
