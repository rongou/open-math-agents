import OMAStatements.S_mo_397310
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open OMA.S_mo_397310 Real

namespace OMA.P_mo_397310

lemma sinP {v : ℝ} (h : 0 < v) (k : v < π / 2) : 0 < sin v :=
  sin_pos_of_pos_of_lt_pi h (by linarith [pi_pos])

lemma cosP {v : ℝ} (h : 0 < v) (k : v < π / 2) : 0 < cos v :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], k⟩

lemma halfLog {v : ℝ} (h : 0 < v) (k : v < π / 2) :
    HasDerivAt (fun w => log (tan (w / 2))) (1 / sin v) v := by
  have hc := cosP (v := v / 2) (by linarith) (by linarith [pi_pos])
  have hs := sinP (v := v / 2) (by linarith) (by linarith [pi_pos])
  have hl := ((hasDerivAt_tan hc.ne').comp v ((hasDerivAt_id v).div_const 2)).log
    (by simpa [Function.comp_def, tan_eq_sin_div_cos] using (div_ne_zero hs.ne' hc.ne'))
  apply (show HasDerivAt (fun w => log (tan (w / 2))) _ v from hl).congr_deriv
  have ht : sin v = 2 * sin (v / 2) * cos (v / 2) := by
    conv_lhs => rw [show v = 2 * (v / 2) by ring, sin_two_mul]
  simp only [Function.comp_def, id, tan_eq_sin_div_cos]
  rw [ht]
  field_simp
  <;> ring

lemma form (a b u v x y : ℝ) (hs : sin v ≠ 0) :
    vecDot3 (fun i => x * diniDu a b u v i + y * diniDv a u v i)
      (fun i => x * diniDu a b u v i + y * diniDv a u v i) =
      (a^2 * sin v^2 + b^2)*x^2 + 2*(a*b*cos v^2 / sin v)*x*y +
      (a^2*cos v^2 / sin v^2)*y^2 := by
  simp [vecDot3, diniDu, diniDv, Fin.sum_univ_succ]
  field_simp
  linear_combination
    (a^2 * sin v^2 * (x^2 * sin v^2 + y^2 * cos v^2)) * sin_sq_add_cos_sq u +
    a^2 * y^2 * cos v^2 * sin_sq_add_cos_sq v

lemma duForm (a b u v : ℝ) (hs : sin v ≠ 0) : vecDot3 (diniDu a b u v) (diniDu a b u v) =
    a^2*sin v^2+b^2 := by simpa using form a b u v 1 0 hs

lemma dvForm (a b u v : ℝ) (hs : sin v ≠ 0) : vecDot3 (diniDv a u v) (diniDv a u v) =
    a^2*cos v^2/sin v^2 := by simpa using form a b u v 0 1 hs

lemma mixForm (a b u v : ℝ) : vecDot3 (diniDu a b u v) (diniDv a u v) =
    a*b*cos v^2/sin v := by simp [vecDot3, diniDu, diniDv]; ring

lemma sinInj {v w : ℝ} (hv : 0 < v) (kv : v < π/2) (hw : 0 < w) (kw : w < π/2)
    (h : sin v = sin w) : v = w := by
  simpa only [arcsin_sin (show -(π/2) ≤ v by linarith [pi_pos]) kv.le,
    arcsin_sin (show -(π/2) ≤ w by linarith [pi_pos]) kw.le] using congrArg arcsin h

lemma polar (a b : ℝ) (hb : 0 < b) (u v : ℝ) :
    let p := diniToH2 a b u v
    0 < p.2 ∧ b*p.1 = a*sin v*p.2 := by
  have hd : 0 < sqrt (a^2*sin v^2+b^2) := sqrt_pos.2 (by positivity)
  constructor
  · exact mul_pos (exp_pos _) (div_pos hb hd)
  · dsimp [diniToH2]; ring

lemma bij (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ p : ℝ × ℝ, inHyperbolicWedge a b p →
      ∃! uv : ℝ × ℝ, (0 < uv.2 ∧ uv.2 < π/2) ∧ diniToH2 a b uv.1 uv.2 = p := by
  rintro ⟨x,y⟩ ⟨hy,hx,hxy⟩
  let v := arcsin (b*x/(a*y))
  have hv0 : 0 < b*x/(a*y) := by positivity
  have hv1 : b*x/(a*y) < 1 := (div_lt_one (by positivity)).2 hxy
  have hv : 0 < v := arcsin_pos.2 hv0
  have kv : v < π/2 := arcsin_lt_pi_div_two.2 hv1
  have hs : sin v = b*x/(a*y) := sin_arcsin (by linarith) hv1.le
  let d := sqrt (a^2*sin v^2+b^2)
  have hd : 0 < d := sqrt_pos.2 (by positivity)
  let u := (log (y*d/b) - diniRho a b 0 v)/b
  have hu : diniRho a b u v = log (y*d/b) := by
    dsimp [u, diniRho]; field_simp; ring
  have hyu : (diniToH2 a b u v).2 = y := by
    change exp (diniRho a b u v)*(b/d) = y
    rw [hu, exp_log (by positivity)]
    field_simp
  have hxu : (diniToH2 a b u v).1 = x := by
    have h := (polar a b hb u v).2
    rw [hyu, hs] at h
    field_simp at h
    nlinarith
  refine ⟨(u,v), ⟨⟨hv,kv⟩, Prod.ext hxu hyu⟩, ?_⟩
  rintro ⟨U,V⟩ ⟨⟨hV,kV⟩,hUV⟩
  have h := (polar a b hb U V).2
  have h' := (polar a b hb u v).2
  rw [hUV] at h
  rw [hxu, hyu] at h'
  have hs' : sin V = sin v := by nlinarith [mul_pos ha hy, mul_eq_zero.mp (show (sin V-sin v)*(a*y) = 0 by linear_combination h' - h)]
  obtain rfl := sinInj hV kV hv kv hs'
  have he := congrArg Prod.snd hUV
  change exp (diniRho a b U v)*(b/d) = y at he
  rw [← hyu] at he
  change exp (diniRho a b U v)*(b/d) = exp (diniRho a b u v)*(b/d) at he
  have hh := exp_injective (mul_right_cancel₀ (div_ne_zero hb.ne' hd.ne') he)
  exact Prod.ext (by dsimp [diniRho] at hh; nlinarith [mul_eq_zero.mp (show b*(U-u) = 0 by linear_combination hh)]) rfl

lemma radial {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : a^2+b^2=1)
    (hv : 0 < v) (kv : v < π/2) :
    HasDerivAt (diniRho a b u) (a*b^2*cos v^2/(sin v*(a^2*sin v^2+b^2))) v := by
  let E := a^2*sin v^2+b^2
  have hE : 0 < E := by dsimp [E]; positivity
  have hs := sinP hv kv
  have hfac : (1-a*cos v)*(1+a*cos v) = E := by
    dsimp [E]; linear_combination -hn - a^2 * sin_sq_add_cos_sq v
  have hp : 0 < 1+a*cos v := by linarith [mul_pos ha (cosP hv kv)]
  have hm : 1-a*cos v ≠ 0 := by intro h; rw [h, zero_mul] at hfac; exact hE.ne' hfac.symm
  have hd := (hasDerivAt_cos v).const_mul a
  have hl := (((hd.const_sub 1).div (hd.const_add 1) hp.ne').log (div_ne_zero hm hp.ne'))
  have hl' : HasDerivAt (fun w => log ((1-a*cos w)/(1+a*cos w))) (2*a*sin v/E) v := by
    apply (show HasDerivAt (fun w => log ((1-a*cos w)/(1+a*cos w))) _ v from hl).congr_deriv
    change ((-(a * -sin v) * (1+a*cos v) - (1-a*cos v)*(a * -sin v)) /
      (1+a*cos v)^2) / ((1-a*cos v)/(1+a*cos v)) = 2*a*sin v/E
    rw [← hfac]; field_simp; ring
  apply (((halfLog hv kv).const_mul a).const_add (b*u) |>.sub (hl'.const_mul (1/2))).congr_deriv
  have hdiff : E - sin v^2 = b^2*cos v^2 := by
    dsimp [E]; linear_combination sin v^2 * hn - b^2 * sin_sq_add_cos_sq v
  change a*(1/sin v) - (1/2)*(2*a*sin v/E) = a*b^2*cos v^2/(sin v*E)
  field_simp [hs.ne', hE.ne']
  linear_combination hdiff

lemma angular (s b d m n : ℝ) (hd : d ≠ 0) (hb : b ≠ 0) (hs : d^2=s^2+b^2) :
    ((s*m+n-s*(s*n/d^2))^2+(b*m-b*(s*n/d^2))^2)/b^2 =
      d^2*m^2/b^2+n^2/d^2 := by
  field_simp
  linear_combination (-(d^4*m^2) + 2*d^2*m*n*s + d^2*n^2 - n^2*s^2) * hs

lemma metric (a b u v : ℝ) (ha : 0<a) (hb : 0<b) (hn : a^2+b^2=1)
    (hv : 0<v) (kv : v<π/2) :
    ∃ xu xv yu yv : ℝ,
      HasDerivAt (fun w => (diniToH2 a b w v).1) xu u ∧
      HasDerivAt (fun w => (diniToH2 a b u w).1) xv v ∧
      HasDerivAt (fun w => (diniToH2 a b w v).2) yu u ∧
      HasDerivAt (fun w => (diniToH2 a b u w).2) yv v ∧
      ∀ x y : ℝ, ((xu*x+xv*y)^2+(yu*x+yv*y)^2)/(diniToH2 a b u v).2^2 =
        vecDot3 (fun i => x*diniDu a b u v i+y*diniDv a u v i)
          (fun i => x*diniDu a b u v i+y*diniDv a u v i) := by
  let s := a*sin v
  let t := a*cos v
  let E := a^2*sin v^2+b^2
  let d := sqrt E
  let r := a*b^2*cos v^2/(sin v*E)
  let e := exp (diniRho a b u v)
  have hE : 0<E := by dsimp [E]; positivity
  have hd : 0<d := sqrt_pos.2 hE
  have hd2 : d^2=E := sq_sqrt hE.le
  have he : 0<e := exp_pos _
  have hs := sinP hv kv
  have hS := (hasDerivAt_sin v).const_mul a
  have hD : HasDerivAt (fun w => sqrt (a^2*sin w^2+b^2)) (s*t/d) v := by
    apply (((hasDerivAt_sin v).pow 2 |>.const_mul (a^2) |>.add_const (b^2)).sqrt hE.ne').congr_deriv
    dsimp [s,t,d,E]; field_simp
  have hU : HasDerivAt (fun w => exp (diniRho a b w v)) (b*e) u := by
    simpa [diniRho, e, mul_comm] using
      ((((hasDerivAt_id u).const_mul b).add_const (a*log (tan (v/2)))).sub_const
        (1/2*log ((1-a*cos v)/(1+a*cos v)))).exp
  have hV := (radial ha hb hn hv kv (u := u)).exp
  refine ⟨_, _, _, _, hU.mul_const (s/d), hV.mul (hS.div hD hd.ne'),
    hU.mul_const (b/d), hV.mul ((hasDerivAt_const v b).div hD hd.ne'), ?_⟩
  intro x y
  rw [form a b u v x y hs.ne']
  change ((b*e*(s/d)*x + (e*r*(s/d)+e*((t*d-s*(s*t/d))/d^2))*y)^2 +
    (b*e*(b/d)*x + (e*r*(b/d)+e*((0*d-b*(s*t/d))/d^2))*y)^2)/(e*(b/d))^2 = _
  calc
    _ = ((s*(b*x+r*y)+t*y-s*(s*(t*y)/d^2))^2 +
        (b*(b*x+r*y)-b*(s*(t*y)/d^2))^2)/b^2 := by field_simp; ring
    _ = d^2*(b*x+r*y)^2/b^2+(t*y)^2/d^2 :=
      angular s b d _ _ hd.ne' hb.ne' (by rw [hd2]; dsimp [s,E]; ring)
    _ = _ := by
      rw [hd2]
      have hc : b^2*cos v^2+sin v^2=E := by
        dsimp [E]; linear_combination -(sin v^2)*hn + b^2*sin_sq_add_cos_sq v
      have hcross : E*r/b = a*b*cos v^2/sin v := by
        change E*(a*b^2*cos v^2/(sin v*E))/b = _
        field_simp [hE.ne', hs.ne', hb.ne'] <;> ring
      have hdiag : E*r^2/b^2+t^2/E = a^2*cos v^2/sin v^2 := by
        calc
          _ = a^2*cos v^2*(b^2*cos v^2+sin v^2)/(sin v^2*E) := by
            change E*(a*b^2*cos v^2/(sin v*E))^2/b^2+(a*cos v)^2/E = _
            field_simp [hE.ne', hs.ne', hb.ne'] <;> ring
          _ = _ := by rw [hc]; field_simp [hE.ne', hs.ne']
      change _ = E*x^2 + _ + _
      calc
        _ = E*x^2+2*(E*r/b)*x*y+(E*r^2/b^2+t^2/E)*y^2 := by
          field_simp [hE.ne', hb.ne'] <;> ring
        _ = _ := by rw [hcross, hdiag]

lemma disks (R : ℝ) :
    ∃ (a b : ℝ) (p₀ : ℝ × ℝ), 0<a ∧ 0<b ∧ a^2+b^2=1 ∧
      inHyperbolicWedge a b p₀ ∧
      ∀ p : ℝ × ℝ, inHyperbolicDisk p₀ p R → inHyperbolicWedge a b p := by
  let C := cosh R
  let K := 8*C^2
  let d := sqrt (K^2+1)
  have hC : 0<C := cosh_pos _
  have hK : 0<K := by dsimp [K]; positivity
  have hd : 0<d := sqrt_pos.2 (by positivity)
  have hC1 : 1≤C := by
    by_contra! h
    have hh : 0 < (1-C)*(1+C) := mul_pos (sub_pos.2 h) (by positivity)
    nlinarith [cosh_sq R, sq_nonneg (sinh R)]
  refine ⟨K/d, 1/d, (2*C,1), by positivity, by positivity, ?_, ?_, ?_⟩
  · field_simp
    rw [show d^2=K^2+1 from sq_sqrt (by positivity)]
  · refine ⟨by norm_num, by positivity, ?_⟩
    change 1/d*(2*C)<K/d*1
    rw [mul_one, div_mul_eq_mul_div, one_mul, div_lt_div_iff_of_pos_right hd]
    dsimp [K]; nlinarith [sq_nonneg (C-1)]
  · rintro ⟨x,y⟩ ⟨hy,h⟩
    have h' : (x-2*C)^2+y^2+1 < 2*y*C := by
      change 1+((x-2*C)^2+(y-1)^2)/(2*y*1)<C at h
      have := (div_lt_iff₀ (show 0<2*y*1 by positivity)).1 (show ((x-2*C)^2+(y-1)^2)/(2*y*1) < C-1 by linarith [h])
      nlinarith
    have hL : 1<2*y*C := by nlinarith [sq_nonneg (x-2*C), sq_nonneg y]
    have hx : 0<x := by
      by_contra! h
      nlinarith [sq_nonneg (y-C), mul_nonpos_of_nonneg_of_nonpos hC.le h, sq_nonneg x]
    have hx' : x<3*C := by
      by_contra! h
      nlinarith [sq_nonneg (y-C), sq_nonneg (x-3*C), mul_nonneg hC.le (sub_nonneg.2 h)]
    refine ⟨hy,hx,?_⟩
    change 1/d*x<K/d*y
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hd]
    dsimp [K]
    nlinarith [mul_pos hC (sub_pos.2 hL)]

end OMA.P_mo_397310

open OMA.P_mo_397310

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_397310.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b u v ha hb hv kv
    have hs := sinP hv kv
    have hc := cosP hv kv
    have det : (a^2*sin v^2+b^2)*(a^2*cos v^2/sin v^2)-
        (a*b*cos v^2/sin v)^2 = a^2*(a^2+b^2)*cos v^2 := by
      field_simp
      linear_combination -b^2 * sin_sq_add_cos_sq v
    refine ⟨?_,?_,duForm a b u v hs.ne', mixForm a b u v, dvForm a b u v hs.ne', ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [diniSurface, diniDu, mul_assoc, mul_neg] using ((hasDerivAt_cos u).const_mul a).mul_const (sin v)
      · simpa [diniSurface, diniDu] using ((hasDerivAt_sin u).const_mul a).mul_const (sin v)
      · simpa [diniSurface, diniDu] using ((hasDerivAt_id u).const_mul b).const_add (a*(cos v+log (tan (v/2))))
    · intro i
      fin_cases i
      · simpa [diniSurface, diniDv] using (hasDerivAt_sin v).const_mul (a*cos u)
      · simpa [diniSurface, diniDv] using (hasDerivAt_sin v).const_mul (a*sin u)
      · simp [diniSurface, diniDv]
        apply (((hasDerivAt_cos v).add (halfLog hv kv)).const_mul a).congr_deriv
        field_simp
        linear_combination -sin_sq_add_cos_sq v
    · rwa [duForm a b u v hs.ne', dvForm a b u v hs.ne', mixForm]
    · rw [duForm a b u v hs.ne', dvForm a b u v hs.ne', mixForm, det]; positivity
  · intro a b u v U V ha hb hv kv hV kV h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [diniSurface] at h0 h1 h2
    have hsq : (a*sin v)^2=(a*sin V)^2 := by
      linear_combination (a*cos u*sin v+a*cos U*sin V)*h0+
        (a*sin u*sin v+a*sin U*sin V)*h1-(a*sin v)^2*sin_sq_add_cos_sq u+
        (a*sin V)^2*sin_sq_add_cos_sq U
    have hs : sin v=sin V := by
      have hh : (a*sin v-a*sin V)*(a*sin v+a*sin V)=0 := by linear_combination hsq
      have hh' := (mul_eq_zero.mp hh).resolve_right (ne_of_gt (add_pos (mul_pos ha (sinP hv kv)) (mul_pos ha (sinP hV kV))))
      exact mul_left_cancel₀ ha.ne' (sub_eq_zero.mp hh')
    obtain rfl := sinInj hv kv hV kV hs
    exact ⟨mul_left_cancel₀ hb.ne' (by linarith [h2]), rfl⟩
  · intro a b ha hb hn
    refine ⟨?_, bij a b ha hb, fun u v hv kv => metric a b u v ha hb hn hv kv⟩
    intro u v hv kv
    have ⟨hy, h⟩ := polar a b hb u v
    have hs := sinP hv kv
    have hs1 : sin v < 1 := by nlinarith [sin_sq_add_cos_sq v, sq_pos_of_pos (cosP hv kv), sq_nonneg (sin v-1)]
    refine ⟨hy, (mul_pos_iff_of_pos_left hb).1 (h ▸ mul_pos (mul_pos ha hs) hy), ?_⟩
    rw [h]
    simpa using mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs1 ha) hy
  · intro R _
    exact disks R
