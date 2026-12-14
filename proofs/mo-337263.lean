import OMAStatements.S_mo_337263
import Mathlib
open Filter
theorem OMA.solution : type_of% @OMA.S_mo_337263.main := by
  let w := fun t : ℝ => Real.exp (-t)
  let u := fun t : ℝ => Real.exp (w t)
  have dw (t : ℝ) : HasDerivAt w (-w t) t := by simpa [w] using (hasDerivAt_id t).neg.exp
  have du (t : ℝ) : HasDerivAt u (u t * (-w t)) t := (dw t).exp
  let z := fun t => 1 + (u t)^2 + ((u t)^2)^2
  have hp (t : ℝ) : 0 < u t := Real.exp_pos _
  have hz (t : ℝ) : 0 < z t := by dsimp [z]; positivity
  refine ⟨fun t => 1/z t, fun t => (u t)^2 / z t, fun t => ((u t)^2)^2 / z t, fun t => ?_, ?_⟩
  · have h₁ (s y : ℝ) : y / z s / (1 / z s) = y := by field_simp [(hz s).ne']
    refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
    · field_simp [(hz t).ne']; simp [z]; ring
    · simp only [h₁, Real.log_pow, u, Real.log_exp, Nat.cast_ofNat]
      exact ((dw t).const_mul 2).congr_deriv (by ring)
    · simp only [h₁, Real.log_pow, u, Real.log_exp, Nat.cast_ofNat]
      exact (((dw t).const_mul 2).const_mul 2).congr_deriv (by ring)
  · rintro ⟨a,b,c,hab,h⟩
    have hh : (fun t => a * u t + b * (u t)^2) =ᶠ[nhds (0:ℝ)] (fun _ => c) := by
      filter_upwards [h] with t ht
      simpa [div_div_eq_mul_div, (hz t).ne', Real.sqrt_sq (hp t).le, Real.sqrt_sq (sq_nonneg (u t))] using ht
    have hd (t : ℝ) : HasDerivAt (fun s => a*u s + b*(u s)^2) ((a+2*b*u t)* (u t*(-w t))) t :=
      (((du t).const_mul a).add (((du t).pow 2).const_mul b)).congr_deriv (by ring)
    have hlin : (fun t => a+2*b*u t) =ᶠ[nhds (0:ℝ)] (fun _ => 0) := by
      filter_upwards [eventually_eventually_nhds.mpr hh] with t ht
      have zz := ((hd t).congr_of_eventuallyEq (ht.mono fun _ h => h.symm)).unique (hasDerivAt_const t c)
      exact (mul_eq_zero.mp zz).resolve_right (mul_ne_zero (hp t).ne' (neg_ne_zero.mpr (Real.exp_ne_zero _)))
    have zz := ((((du 0).const_mul (2*b)).const_add a).congr_of_eventuallyEq hlin.symm).unique (hasDerivAt_const 0 (0:ℝ))
    have hb : b = 0 := by simpa [u,w] using zz
    have ha := hlin.self_of_nhds
    simp [hb] at ha
    exact hab.elim (· ha) (· hb)
