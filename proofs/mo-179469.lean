import OMAStatements.S_mo_179469
import Mathlib
open OMA.S_mo_179469
theorem OMA.solution : type_of% @OMA.S_mo_179469.main := by
  have hf (y : ℝ) : 0 < f y := by
    unfold f
    nlinarith [sq_nonneg (y^2-1/4)]
  have df : deriv f = fun y => -y + 4*y^3 := by
    funext y
    have heq : f = ((fun x : ℝ => 1) - fun x => (id x)^2 / 2) + id^4 := by
      funext z
      unfold f
      simp [id]
    rw [heq]
    have D := (((hasDerivAt_const y (1:ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2)).add ((hasDerivAt_id y).pow 4)).deriv
    convert D using 1 <;> simp [id] <;> ring
  have ddf : deriv (deriv f) 0 = -1 := by
    rw [df]
    have D := (((hasDerivAt_id (0:ℝ)).neg).add (((hasDerivAt_id (0:ℝ)).pow 3).const_mul 4)).deriv
    simpa [Pi.add_def, Pi.neg_def, id] using D
  have geo (w : ℝ → ℝ) (h : w 0 = 1) (d : deriv w 0 = 0) : Geo w id (fun _ => 0) := by
    refine ⟨differentiable_id, differentiable_const _, ⟨1, ?_⟩, ?_, ?_⟩
    · intro t; norm_num [h]
    · intro t; simpa [d,h] using (hasDerivAt_const t (0:ℝ))
    · intro t; norm_num [h]
  have jac (w : ℝ → ℝ) (h : w 0 = 1) (d : deriv (deriv w) 0 = -1) : Jac w Real.sin := by
    refine ⟨Real.differentiable_sin, ?_⟩
    intro t
    simpa [d,h, Real.deriv_sin] using Real.hasDerivAt_cos t
  constructor
  · refine ⟨⟨by unfold f; fun_prop, hf⟩, geo f (by norm_num [f]) (by simp [df]), ⟨Real.sin, jac f (by norm_num [f]) ddf, Real.sin_zero, Real.sin_pi, by simp⟩, ?_⟩
    rintro ⟨x,y,T,hT,⟨hx,hy,⟨c,hc⟩,_,hs⟩,px,py⟩
    obtain ⟨a,_,ha⟩ := exists_deriv_eq_zero hT hx.continuous.continuousOn (by simpa using (px 0).symm)
    obtain ⟨b,_,hb⟩ := exists_deriv_eq_zero hT hy.continuous.continuousOn (by simpa using (py 0).symm)
    have h0 : c = 0 := by simpa [ha] using (hc a).symm
    have hxb : deriv x b = 0 := (mul_eq_zero.mp ((hc b).trans h0)).resolve_left (pow_ne_zero _ (hf _).ne')
    simpa [hb,hxb] using hs b
  · intro w _ _ h d dd
    refine ⟨id, fun _ => 0, Real.sin, geo w h d, fun _ => rfl, ?_, jac w h dd, Real.sin_periodic, Real.sin_zero, by simp⟩
    intro t
    simp [AddCircle.coe_add]
