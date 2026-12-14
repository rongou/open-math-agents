import OMAStatements.S_mo_358431
import Mathlib
open Real OMA.S_mo_358431

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_358431.main := by
  intro z x y hz hx hy
  dsimp only
  let k := (1 + cosh (z/2))/2
  let s := sinh (x/2)
  let c := cosh (x/2)
  let t := sinh (y/2)
  let d := cosh (y/2)
  let r := √(s^2+k)
  let a := lengthArgument k x y
  let u := √(a^2-1)
  let v := √(a^2-1+k)
  let b := c*(u/v)
  have hk : 0 < k := by dsimp [k]; positivity
  have hs : 0 < s := sinh_pos_iff.mpr (by linarith)
  have ht : 0 < t := sinh_pos_iff.mpr (by linarith)
  have hd : 1 ≤ d := one_le_cosh _
  have hc : 0 < c := cosh_pos _
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r^2=s^2+k := Real.sq_sqrt (by positivity)
  have hc2 : c^2-s^2=1 := cosh_sq_sub_sinh_sq _
  have hd2 : d^2-t^2=1 := cosh_sq_sub_sinh_sq _
  have has : a*s=d*r := by change d*r/s*s=_; field_simp
  have ha : 1<a := by
    have hsr : s<r := by nlinarith
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) hr.le, mul_nonneg (sub_nonneg.mpr hn) hs.le]
  have hu0 : 0<a^2-1 := by nlinarith
  have hu : 0<u := Real.sqrt_pos.2 hu0
  have hv : 0<v := Real.sqrt_pos.2 (by linarith)
  have hu2 : u^2=a^2-1 := Real.sq_sqrt hu0.le
  have hv2 : v^2=a^2-1+k := Real.sq_sqrt (by linarith)
  have hbs : b*v=c*u := by dsimp only [b]; field_simp
  have hsq : (b*v)^2-v^2=(t*r)^2 := by
    rw [hbs]; linear_combination u^2*hc2 + (s^2+1)*hu2 - hv2 + (a*s+d*r)*has + r^2*hd2 + hr2
  have hb0 : 0<b := by dsimp [b]; positivity
  have hb : 1<b := by by_contra! hn; have hh := mul_le_mul_of_nonneg_right hn hv.le; nlinarith [sq_nonneg (b*v), mul_self_le_mul_self (mul_nonneg hb0.le hv.le) (show b*v≤v by simpa using hh), sq_pos_of_pos (mul_pos ht hr)]
  let w := √(b^2-1)
  have hw : 0<w := Real.sqrt_pos.2 (by nlinarith)
  have hw2 : w^2=b^2-1 := Real.sq_sqrt (by nlinarith)
  have hwv : w*v=t*r := by nlinarith [sq_nonneg (w*v-t*r), show (w*v)^2=(t*r)^2 by linear_combination v^2*hw2 + hsq, mul_pos hw hv, mul_pos ht hr]
  have dx : DifferentiableAt ℝ (fun q => lengthArgument k q y) x := by unfold lengthArgument; fun_prop (disch := first | exact hs.ne' | positivity)
  let p := deriv (fun q => lengthArgument k q y) x
  have px : HasDerivAt (fun q => lengthArgument k q y) p x := dx.hasDerivAt
  have dy := ((Real.hasDerivAt_cosh (y/2)).comp y ((hasDerivAt_id y).div_const 2)).mul_const r
  have py : HasDerivAt (fun q => lengthArgument k x q) (t*(1/2)*r/s) y := dy.div_const s
  have ds : DifferentiableAt ℝ (twistScale k) a := by unfold twistScale; fun_prop (disch := first | exact hu0.ne' | exact hv.ne' | linarith)
  let m := deriv (twistScale k) a
  have mx := ds.hasDerivAt.comp x px
  have my := ds.hasDerivAt.comp y py
  have cx := (Real.hasDerivAt_cosh (x/2)).comp x ((hasDerivAt_id x).div_const 2)
  have bx := cx.mul mx
  have by' := my.const_mul c
  have lx := ((Real.hasDerivAt_arcosh ha).comp x px).const_mul 2
  have ly := ((Real.hasDerivAt_arcosh ha).comp y py).const_mul 2
  have tx := ((Real.hasDerivAt_arcosh hb).comp x bx).const_mul (-2)
  have ty := ((Real.hasDerivAt_arcosh hb).comp y by').const_mul (-2)
  change _ * _ - _ * _ = _
  rw [show deriv (fun q => newLength k q y) x = _ from lx.deriv, show deriv (fun q => newTwist k x q) y = _ from ty.deriv, show deriv (fun q => newLength k x q) y = _ from ly.deriv, show deriv (fun q => newTwist k q y) x = _ from tx.deriv]
  change 2*(u⁻¹*p)*(-2*(w⁻¹*(c*(m*(t*(1/2)*r/s))))) - 2*(u⁻¹*(t*(1/2)*r/s))*(-2*(w⁻¹*(s*(1/2)*(u/v)+c*(m*p))))=1
  field_simp
  linear_combination -u*s*hwv
