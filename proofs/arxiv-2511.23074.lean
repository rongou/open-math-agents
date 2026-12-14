import OMAStatements.S_arxiv_2511_23074

open OMA.S_arxiv_2511_23074
open MeasureTheory Set

private abbrev X := Space 2
private noncomputable def q (x : X) : ℝ := x 0 ^ 2 + x 1 ^ 2
private noncomputable def r (t : ℝ) : ℝ := 5 - 2*t
private noncomputable def s (t : ℝ) : ℝ := 2-t
private noncomputable def c (t : ℝ) : ℝ := Real.sqrt (r t / 5)
private noncomputable def quad (k d : ℝ) (x : X) := k * q x + d
private noncomputable def w : Flow 2 where
  level t := quad 1 (-r t)
  f t := quad (1/(2*r t)) (Real.log (r t) - Real.log (s t))
  move t y i := c t * y i

private lemma ld (k d : ℝ) (x v : X) :
    lineDerivative (quad k d) x v = 2*k*(x 0*v 0+x 1*v 1) := by
  unfold lineDerivative
  have a (i : Fin 2) : HasDerivAt (fun h : ℝ => x i + h * v i) (v i) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (x i)).add ((hasDerivAt_id (0 : ℝ)).mul_const (v i)) using 1 <;> first | rfl | simp
  convert (((((a 0).pow 2).add ((a 1).pow 2)).const_mul k).add_const d).deriv using 1 <;>
    simp [quad, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma grad (k d : ℝ) (x : X) :
    spaceGradient (quad k d) x = fun i => 2*k*x i := by
  funext i
  unfold spaceGradient
  rw [ld]
  fin_cases i <;> simp [Pi.single_apply]

private lemma sl (k d : ℝ) (x v : X) :
    secondOnLine (quad k d) x v = 2*k*q v := by
  unfold secondOnLine
  change deriv (fun h : ℝ => lineDerivative (quad k d) (x + h • v) v) 0 = _
  simp_rw [ld]
  have a (i : Fin 2) : HasDerivAt (fun h : ℝ => (x i + h * v i) * v i) (v i * v i) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (x i)).add ((hasDerivAt_id (0 : ℝ)).mul_const (v i))).mul_const (v i) using 1 <;> first | rfl | simp
  convert (((a 0).add (a 1)).const_mul (2*k)).deriv using 1 <;>
    simp [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring <;> simp

private lemma lap (k d : ℝ) (x : X) : spaceLaplacian (quad k d) x = 4*k := by
  simp [spaceLaplacian, sl, Fin.sum_univ_two, q, Pi.single_apply]
  ring

private lemma dt_r (t : ℝ) (hr : r t ≠ 0) (hs : s t ≠ 0) (x : X) :
    deriv (fun u => w.f u x) t = q x / (r t)^2 - 2/r t + 1/s t := by
  have dr : HasDerivAt r (-2) t := by
    convert (hasDerivAt_const t (5 : ℝ)).sub ((hasDerivAt_id t).const_mul 2) using 1 <;> first | rfl | simp [r]
  have ds : HasDerivAt s (-1) t := by
    convert (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t) using 1 <;> first | rfl | simp [s]
  have h := (((hasDerivAt_const t (1 : ℝ)).div (dr.const_mul 2) (mul_ne_zero (by norm_num) hr)).mul_const (q x)).add ((dr.log hr).sub (ds.log hs))
  convert h.deriv using 1
  · rfl
  · field_simp
    <;> ring

private lemma dom (t : ℝ) (x : X) : x ∈ domain w t ↔ q x < r t := by
  change 1*q x + -r t < 0 ↔ _
  constructor <;> intro hh <;> linarith

private lemma qc (a : ℝ) (x : X) : q (fun i => a*x i) = a^2*q x := by
  unfold q
  ring

private lemma admiss : Admissible 1 2 w := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    funext i
    simp [w, c, r]
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have hr : 0 < r t := by unfold r; linarith
  have hs : 0 < s t := by unfold s; linarith
  have hc : 0 < c t := Real.sqrt_pos.2 (by positivity)
  have hc2 : c t ^ 2 = r t / 5 := Real.sq_sqrt (by positivity)
  have hq : Continuous q := by unfold q; fun_prop
  refine ⟨⟨0, (dom t 0).2 (by simpa [q] using hr)⟩, ⟨3, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx i
    have hx' := (dom t x).1 hx
    fin_cases i <;> rw [abs_le] <;> simp at * <;> unfold q r at hx' <;> constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · exact isOpen_lt (by change Continuous (quad 1 (-r t)); unfold quad; fun_prop) continuous_const
  · change IsClosed {x : X | quad 1 (-r t) x ≤ 0}
    exact isClosed_le (by unfold quad; fun_prop) continuous_const
  · intro x hx
    constructor
    · unfold w quad q r Function.uncurry
      fun_prop
    · unfold w quad q Function.uncurry
      have hr' : 5 - 2*(t,x).1 ≠ 0 := hr.ne'
      have hs' : 2 - (t,x).1 ≠ 0 := hs.ne'
      have hh : 2 * (5 - 2*(t,x).1) ≠ 0 := mul_ne_zero (by norm_num) hr'
      unfold r s
      fun_prop
  · intro x hx
    change quad 1 (-r t) x = 0 at hx
    have hx' : q x = r t := by unfold quad at hx; linarith
    dsimp [w]
    rw [grad, grad, lap, sl]
    simp only [dot, Fin.sum_univ_two]
    have hpos : 0 < (2*1*x 0)*(2*1*x 0)+(2*1*x 1)*(2*1*x 1) := by unfold q at hx'; nlinarith
    refine ⟨hpos, ?_⟩
    simp only [q]
    unfold q at hx'
    field_simp [hr.ne', hpos.ne']
    rw [show x 0 ^ 2 + x 1 ^ 2 = r t from hx']
    <;> ring_nf
    <;> field_simp [hr.ne']
    <;> ring
  · intro x hx
    rw [dt_r t hr.ne' hs.ne']
    change _ + spaceLaplacian (quad _ _) x = dot (spaceGradient (quad _ _) x) (spaceGradient (quad _ _) x) + _
    rw [lap, grad]
    simp [dot, Fin.sum_univ_two, q, s]
    field_simp [hr.ne', show 2-t ≠ 0 from hs.ne']
    <;> ring
  · refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rw [dom] at hy ⊢
      change q (fun i => c t*y i) < r t
      rw [qc, hc2]
      unfold r at hy
      nlinarith
    · intro y hy z hz h
      funext i
      have hi := congrFun h i
      change c t*y i = c t*z i at hi
      exact mul_left_cancel₀ hc.ne' hi
    · intro z hz
      refine ⟨fun i => (c t)⁻¹*z i, ?_, ?_⟩
      · rw [dom] at hz ⊢
        rw [qc, inv_pow, hc2]
        rw [inv_mul_eq_div, div_lt_iff₀ (show 0 < r t / 5 by positivity)]
        norm_num [r] at ⊢ hz
        linarith
      · funext i
        simp [w, mul_assoc, hc.ne']
  · intro y hy i
    have dr : HasDerivAt r (-2) t := by
      convert (hasDerivAt_const t (5 : ℝ)).sub ((hasDerivAt_id t).const_mul 2) using 1 <;> first | rfl | simp [r]
    have h := (((dr.div_const 5).sqrt (show r t / 5 ≠ 0 by positivity))).mul_const (y i)
    change HasDerivAt (fun u => c u*y i) (-spaceGradient (quad _ _) (w.move t y) i) t
    rw [grad]
    have he : -(2*(1/(2*r t))*(c t*y i)) = (-2/5 / (2*c t)) * y i := by
      field_simp [hr.ne', hc.ne']
      linear_combination -5 * y i * hc2
    change HasDerivAt (fun u => c u*y i) (-(2*(1/(2*r t))*(c t*y i))) t
    rw [he]
    exact h

private lemma expr (t : ℝ) (hr : r t ≠ 0) (y : X) (hc : c t ^ 2 = r t / 5) :
    (let x := w.move t y
     let g := spaceGradient (w.f t) x
     2*(2-t)*spaceLaplacian (w.f t) x - (2-t)*dot g g + w.f t x - (2 : ℝ)) =
     4*(2-t)/r t - (2-t)*q y/(5*r t) + q y/10 + Real.log (r t) - Real.log (s t) - 2 := by
  dsimp [w]
  rw [lap, grad]
  simp only [dot, Fin.sum_univ_two, quad]
  rw [qc, hc]
  unfold q
  field_simp [hr]
  ring_nf
  rw [hc]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2511_23074.main) := by
  intro h
  have mono := h 1 (by norm_num) 1 2 w admiss
  have hm := mono (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1:ℝ) ∈ Icc 0 1 by constructor <;> norm_num) (by norm_num : (0:ℝ) ≤ 1)
  let D := domain w 0
  let density := fun y : X => Real.exp (-w.f 0 y)
  let A := fun t y => (4*(2-t)/r t - (2-t)*q y/(5*r t) + q y/10 + Real.log (r t) - Real.log (s t) - 2) * density y
  have ho : IsOpen D := isOpen_lt (by change Continuous (quad 1 (-r 0)); unfold quad q; fun_prop) continuous_const
  have hs : D ⊆ Icc (fun _ => -3) (fun _ => 3) := by
    intro y hy
    rw [dom] at hy
    constructor <;> intro i <;> fin_cases i <;> unfold q r at hy <;> simp <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hd : Continuous density := by unfold density w quad q; fun_prop
  have hi : IntegrableOn density D := hd.integrableOn_Icc.mono_set hs
  have ha (t : ℝ) : IntegrableOn (A t) D := by
    have hc : Continuous (A t) := by unfold A q; fun_prop
    exact hc.integrableOn_Icc.mono_set hs
  have hp : 0 < ∫ y in D, density y := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) hi).2
    have he : Function.support density = univ := by ext y; simp [density, Function.mem_support, Real.exp_ne_zero]
    rw [he, univ_inter]
    exact ho.measure_pos volume ⟨0, (dom 0 0).2 (by norm_num [q,r])⟩
  have he (t : ℝ) (ht : t = 0 ∨ t = 1) : weightedEntropy 2 w t = ∫ y in D, A t y := by
    have hr : 0 < r t := by rcases ht with h|h <;> norm_num [h,r]
    unfold weightedEntropy
    apply setIntegral_congr_fun ho.measurableSet
    intro y hy
    simpa [A, density] using congrArg (fun a : ℝ => a * Real.exp (-w.f 0 y)) (expr t hr.ne' y (Real.sq_sqrt (by positivity)))
  have hl : Real.log 3 - Real.log 1 - (Real.log 5 - Real.log 2) < 1/5 := by
    have hh := Real.log_lt_sub_one_of_pos (show 0 < (6/5:ℝ) by norm_num) (by norm_num : (6/5:ℝ) ≠ 1)
    rw [Real.log_div (by norm_num) (by norm_num), show (6:ℝ) = 3*2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)] at hh
    simp only [Real.log_one, sub_zero]
    linarith
  let e := 1/5 - (Real.log 3 - Real.log 1 - (Real.log 5 - Real.log 2))
  have ep : 0 < e := by dsimp [e]; linarith
  have hle : ∫ y in D, A 1 y ≤ ∫ y in D, (A 0 y - e*density y) := by
    apply setIntegral_mono_on (ha 1) ((ha 0).sub (hi.const_mul e)) ho.measurableSet
    intro y hy
    have hy' := (dom 0 y).1 hy
    norm_num [r] at hy'
    unfold A e
    norm_num [r,s]
    have hh : 0 ≤ density y := (Real.exp_pos _).le
    nlinarith [mul_nonneg (show 0 ≤ 5-q y by linarith) hh]
  rw [integral_sub (ha 0) (hi.const_mul e), integral_const_mul] at hle
  unfold entropy at hm
  change weightedEntropy 2 w 0 / (∫ y in D, density y) + _ ≤ weightedEntropy 2 w 1 / (∫ y in D, density y) + _ at hm
  rw [he 0 (Or.inl rfl), he 1 (Or.inr rfl)] at hm
  have hh := (div_le_div_iff_of_pos_right hp).1 (le_of_add_le_add_right hm)
  nlinarith [mul_pos ep hp]
