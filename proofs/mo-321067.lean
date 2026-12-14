import OMAStatements.S_mo_321067

-- Crux. For every a : ℝ with 0 < a and every x y : ℂ,
-- derivativeCommutator a x y = (I / 2) * (‖x - y‖ ^ 2 : ℝ) * kernel a x y.

open Complex MeasureTheory
open scoped InnerProductSpace ENNReal Topology

open OMA.S_mo_321067

noncomputable section

private theorem wh (x y : ℂ) : wedge y x = -wedge x y := by
  unfold wedge
  ring

private theorem wz (x : ℂ) : wedge 0 x = 0 := by simp [wedge]
private theorem wrz (x : ℂ) : wedge x 0 = 0 := by simp [wedge]

private theorem coord_sub (j : Fin 2) (x y : ℂ) :
    coord j (x-y) = coord j x - coord j y := by
  unfold coord
  split <;> simp

private theorem cont_coord (j : Fin 2) : Continuous (coord j) := by
  unfold coord
  split <;> fun_prop

private theorem cont_kernel (a : ℝ) :
    Continuous (fun p : ℂ × ℂ => kernel a p.1 p.2) := by
  unfold kernel wedge
  fun_prop

private theorem cont_derivative (a : ℝ) (j : Fin 2) :
    Continuous (fun p : ℂ × ℂ => derivative a j p.1 p.2) := by
  unfold derivative
  have h₁ := (cont_coord j).comp (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ))
  have h₂ := (cont_coord j).comp (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ))
  change Continuous (fun p : ℂ × ℂ => coord j p.1) at h₁
  change Continuous (fun p : ℂ × ℂ => coord j p.2) at h₂
  have h := cont_kernel a
  exact ((continuous_const.mul (continuous_ofReal.comp (h₁.sub h₂))).mul h)

private theorem kdiag (a : ℝ) (x : ℂ) : kernel a x x = (a / Real.pi : ℝ) := by
  simp [kernel, wedge, mul_comm x.re x.im]

private theorem kstar (a : ℝ) (x y : ℂ) : kernel a y x = star (kernel a x y) := by
  rw [kernel, kernel, wh x y, norm_sub_rev y x]
  simp only [Complex.star_def, map_mul, map_sub, map_neg, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.conj_I]
  congr 2 <;> push_cast <;> ring

private theorem kMag (a : ℝ) : kernel a = magneticKernel a (kernel a 0) := by
  funext x y
  simp only [kernel, magneticKernel, zero_sub, norm_neg, norm_sub_rev y x, wz, ofReal_zero,
    mul_zero, sub_zero, sub_eq_add_neg, neg_zero, Complex.exp_add, Complex.exp_zero, mul_one]
  ring

private theorem dMag (a : ℝ) (j : Fin 2) :
    derivative a j = magneticKernel a (derivative a j 0) := by
  funext x y
  unfold derivative
  rw [congrFun (congrFun (kMag a) x) y]
  simp only [magneticKernel, coord_sub]
  have h : coord j 0 = 0 := by unfold coord; split <;> simp
  simp only [h]
  push_cast
  ring

private theorem ktrans (a : ℝ) (o x y : ℂ) :
    kernel a (o+x) (o+y) =
      exp (-I * (a : ℂ) * (wedge o (y-x) : ℂ)) * kernel a x y := by
  have h : wedge (o+x) (o+y) = wedge o (y-x) + wedge x y := by
    simp [wedge, mul_sub, add_mul, mul_add]
    ring
  rw [kernel, kernel, h, show o+x-(o+y) = x-y by abel]
  push_cast
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

private theorem dtrans (a : ℝ) (j : Fin 2) (o x y : ℂ) :
    derivative a j (o+x) (o+y) =
      exp (-I * (a : ℂ) * (wedge o (y-x) : ℂ)) * derivative a j x y := by
  have h : coord j (o+x) - coord j (o+y) = coord j x - coord j y := by
    unfold coord
    split <;> simp
  simp only [derivative, h, ktrans]
  ring

private theorem phase_mul (a : ℝ) (o x y z : ℂ) :
    exp (-I * (a : ℂ) * (wedge o (y-x) : ℂ)) *
      exp (-I * (a : ℂ) * (wedge o (z-y) : ℂ)) =
    exp (-I * (a : ℂ) * (wedge o (z-x) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast [wedge]
  simp only [wedge, sub_re, sub_im]
  push_cast
  ring

private theorem prodDeriv (a : ℝ) (x y w : ℂ) :
    derivative a 0 x y * derivative a 1 y w -
      derivative a 1 x y * derivative a 0 y w =
    -(wedge (x-y) (y-w) : ℂ) * (kernel a x y * kernel a y w) := by
  simp [derivative, coord, wedge, Complex.sub_re, Complex.sub_im]
  push_cast
  linear_combination
    ((x.re : ℂ) - y.re) * ((y.im : ℂ) - w.im) * kernel a x y * kernel a y w * Complex.I_sq -
    ((x.im : ℂ) - y.im) * ((y.re : ℂ) - w.re) * kernel a x y * kernel a y w * Complex.I_sq

private theorem deriv_at (a : ℝ) (j : Fin 2) (x y : ℂ) :
    HasDerivAt
      (fun t : ℝ => exp (-I * (t : ℂ) * (coord j x : ℂ)) * kernel a x y *
        exp (I * (t : ℂ) * (coord j y : ℂ))) (derivative a j x y) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    exact (hasDerivAt_id (0 : ℂ)).comp_ofReal (z := 0)
  have h := (((hc.const_mul (-I)).mul_const (coord j x : ℂ)).cexp.mul_const
    (kernel a x y)).mul (((hc.const_mul I).mul_const (coord j y : ℂ)).cexp)
  convert h using 1 <;> first
  | rfl
  | (simp only [derivative, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
        mul_one, ofReal_sub]; ring)

private theorem apply_deriv (a : ℝ) (j : Fin 2) (f : ℂ → ℂ) (x : ℂ)
    (h₁ : Integrable fun y => kernel a x y * f y)
    (h₂ : Integrable fun y => kernel a x y * ((coord j y : ℂ) * f y)) :
    applyKernel (derivative a j) f x =
      -I * ((coord j x : ℂ) * applyKernel (kernel a) f x -
        applyKernel (kernel a) (fun y => (coord j y : ℂ) * f y) x) := by
  unfold applyKernel
  rw [← integral_const_mul, ← integral_sub (h₁.const_mul _) h₂, ← integral_const_mul]
  congr 1
  funext y
  unfold derivative
  push_cast
  ring

private theorem diagonal_eq (a : ℝ) (o x y : ℂ) :
    diagonal a o (o+x) (o+y) =
      -((a / Real.pi : ℝ) : ℂ)^3 * (wedge x y : ℂ) *
        exp (-(a : ℂ) * ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) - x * (starRingEnd ℂ) y)) := by
  have hw : wedge (o+x-(o+y)) (o+y-o) = wedge x y := by
    rw [show o+x-(o+y) = x-y by abel, show o+y-o = y by abel]
    simp [wedge]
    ring
  have hp : wedge o (o+x) + wedge (o+x) (o+y) + wedge (o+y) o = wedge x y := by
    simp [wedge]
    ring
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hex :
      (-(a / 2 : ℝ) * (‖o-(o+x)‖ ^ 2 : ℝ) - I * (a : ℂ) * (wedge o (o+x) : ℂ)) +
      (-(a / 2 : ℝ) * (‖o+x-(o+y)‖ ^ 2 : ℝ) - I * (a : ℂ) * (wedge (o+x) (o+y) : ℂ)) +
      (-(a / 2 : ℝ) * (‖o+y-o‖ ^ 2 : ℝ) - I * (a : ℂ) * (wedge (o+y) o : ℂ)) =
      -(a : ℂ) * ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) - x * (starRingEnd ℂ) y) := by
    rw [show o-(o+x) = -x by abel, show o+x-(o+y) = x-y by abel,
      show o+y-o = y by abel, norm_neg]
    push_cast
    apply Complex.ext <;>
      simp [← ofReal_pow, hn, wedge, Complex.mul_re, Complex.mul_im] <;> ring
  unfold diagonal kernelPath
  rw [prodDeriv]
  rw [hw]
  simp only [kernel]
  rw [show ∀ (c d p q r : ℂ), c*p*(-d*(c*q*(c*r))) =
      -c^3*d*(p*q*r) by intros; ring, ← Complex.exp_add, ← Complex.exp_add, hex]

private theorem realCast_deriv (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
  exact (hasDerivAt_id ((t : ℝ) : ℂ)).comp_ofReal (z := t)

private theorem gaussInt {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ => Real.exp (-b * ‖z‖^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ℂ) (b := (b : ℂ)) (by simpa using hb) 0 0).norm
  simpa [Complex.norm_exp, Complex.mul_re, ← ofReal_pow] using h

private theorem polyGauss {b r : ℝ} (hb : 0 < b) :
    (1+r^2) * Real.exp (-(2*b) * r^2) ≤ (1+b⁻¹) * Real.exp (-b * r^2) := by
  have h₁ : 1 ≤ Real.exp (b*r^2) := Real.one_le_exp (by positivity)
  have h₂ : r^2 ≤ b⁻¹ * Real.exp (b*r^2) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hb]
    linarith [Real.add_one_le_exp (b*r^2)]
  calc
    _ ≤ ((1+b⁻¹) * Real.exp (b*r^2)) * Real.exp (-(2*b) * r^2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2 <;> ring

private theorem polyGaussInt {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ => (1+‖z‖^2) * Real.exp (-b * ‖z‖^2)) := by
  apply ((gaussInt (show 0 < b/2 by positivity)).const_mul (1+(b/2)⁻¹)).mono'
    (by fun_prop)
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [show 2*(b/2) = b by ring] using
    (polyGauss (b := b/2) (r := ‖z‖) (by positivity))

private theorem gaussMomentFourier {a : ℝ} (ha : 0 < a) (d : ℂ) :
    (∫ u : ℂ, (⟪d,u⟫_ℝ : ℂ) *
      exp (-(a : ℂ) * ‖u‖^2 + I * (-a : ℝ) * ⟪d,u⟫_ℝ)) =
    (-I * (‖d‖^2 : ℝ) / 2) * ((Real.pi : ℂ) / a) *
      exp (-(a : ℂ) * (‖d‖^2 : ℝ) / 4) := by
  let F (t : ℝ) (u : ℂ) : ℂ :=
    exp (-(a : ℂ) * ‖u‖^2 + I * (t : ℂ) * ⟪d,u⟫_ℝ)
  let F' (t : ℝ) (u : ℂ) : ℂ := I * ⟪d,u⟫_ℝ * F t u
  have hd (t : ℝ) (u : ℂ) : HasDerivAt (fun s : ℝ => F s u) (F' t u) t := by
    simpa only [F, F', mul_one, mul_comm (exp _)] using
      ((((realCast_deriv t).const_mul I).mul_const (⟪d,u⟫_ℝ : ℂ)).const_add
        (-(a : ℂ) * ‖u‖^2)).cexp
  have hb (t : ℝ) (u : ℂ) :
      ‖F' t u‖ ≤ ‖d‖ * ((1+‖u‖^2) * Real.exp (-a * ‖u‖^2)) := by
    simp only [F', F, norm_mul, norm_I, one_mul, Complex.norm_real,
      Complex.norm_exp, Complex.add_re]
    rw [show (-(a : ℂ) * (‖u‖ : ℂ)^2).re = -a * ‖u‖^2 by
      rw [← ofReal_pow, ← ofReal_neg, ← ofReal_mul, ofReal_re]]
    simp only [Complex.mul_re, Complex.mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, one_mul]
    rw [← mul_assoc, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (abs_real_inner_le_norm d u).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖u‖-1)]) (norm_nonneg d))
  have hF : ∀ t, Integrable (F t) := fun t =>
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (a : ℂ)) (by simpa using ha) (I * t) d
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℂ)) (F := F) (F' := F') (s := Set.univ)
    (x₀ := -a) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hF t).1) (hF (-a))
    (show AEStronglyMeasurable (F' (-a)) by unfold F' F; fun_prop)
    (Filter.Eventually.of_forall fun u t _ => hb t u)
    ((polyGaussInt ha).const_mul ‖d‖)
    (Filter.Eventually.of_forall fun u t _ => hd t u)).2
  let k : ℂ := -(‖d‖^2 : ℝ) / (4 * (a : ℂ))
  have hform (t : ℝ) : (∫ u, F t u) =
      ((Real.pi : ℂ) / a) * exp ((t : ℂ) * t * k) := by
    rw [show (∫ u, F t u) =
      (Real.pi / (a : ℂ)) ^ (Module.finrank ℝ ℂ / 2 : ℂ) *
        exp ((I * (t : ℂ))^2 * ‖d‖^2 / (4 * (a : ℂ))) from
      GaussianFourier.integral_cexp_neg_mul_sq_norm_add
        (by simpa using ha) (I * t) d]
    rw [Complex.finrank_real_complex, show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num,
      Complex.cpow_one]
    congr 2
    simp only [k, mul_pow, Complex.I_sq, ← ofReal_pow]
    push_cast
    ring
  have hclosed := ((((realCast_deriv (-a)).mul (realCast_deriv (-a))).mul_const k).cexp).const_mul
    ((Real.pi : ℂ) / a)
  simp_rw [hform] at hdiff
  have hval := hdiff.unique hclosed
  simp only [F', mul_assoc, integral_const_mul] at hval
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hk : ((-a : ℝ) : ℂ) * ((-a : ℝ) : ℂ) * k =
      -(a : ℂ) * (‖d‖^2 : ℝ) / 4 := by
    dsimp [k]
    push_cast
    field_simp
  have hk' : (1 * ((-a : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * 1) * k =
      (‖d‖^2 : ℝ) / (2 : ℂ) := by
    dsimp [k]
    push_cast
    field_simp
    <;> ring
  apply mul_left_cancel₀ Complex.I_ne_zero
  convert hval using 1
  simp only [Pi.mul_apply]
  rw [hk, hk']
  push_cast
  linear_combination
    -(‖d‖ : ℂ)^2 / 2 * ((Real.pi : ℂ) / a) *
      exp (-(a : ℂ) * (‖d‖ : ℂ)^2 / 4) * Complex.I_sq

private theorem gaussMoment {a : ℝ} (ha : 0 < a) :
    (∫ z : ℂ, (‖z‖^2 : ℝ) * Real.exp (-a * ‖z‖^2)) = Real.pi / a^2 := by
  let F (t : ℝ) (z : ℂ) := Real.exp (-t * ‖z‖^2)
  let F' (t : ℝ) (z : ℂ) := -‖z‖^2 * F t z
  have hd (t : ℝ) (z : ℂ) : HasDerivAt (fun s : ℝ => F s z) (F' t z) t := by
    simpa [F, F', mul_comm] using (((hasDerivAt_id t).neg).mul_const (‖z‖^2)).exp
  have hb (t : ℝ) (ht : t ∈ Set.Ioi (a/2)) (z : ℂ) :
      ‖F' t z‖ ≤ (1+‖z‖^2) * Real.exp (-(a/2) * ‖z‖^2) := by
    have ht' : a/2 ≤ t := le_of_lt ht
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (Real.exp_pos _).le)]
    change -(-‖z‖^2 * Real.exp (-t * ‖z‖^2)) ≤ _
    rw [neg_mul, neg_neg]
    gcongr
    linarith
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℂ)) (F := F) (F' := F') (s := Set.Ioi (a/2))
    (x₀ := a) (Ioi_mem_nhds (by linarith))
    (Filter.Eventually.of_forall fun t => (by unfold F; fun_prop)) (gaussInt ha)
    (show AEStronglyMeasurable (F' a) by unfold F' F; fun_prop)
    (Filter.Eventually.of_forall fun z t ht => hb t ht z)
    (polyGaussInt (show 0 < a/2 by positivity))
    (Filter.Eventually.of_forall fun z t _ => hd t z)).2
  have hf : (fun t => ∫ z, F t z) =ᶠ[𝓝 a] (fun t => Real.pi / t) := by
    filter_upwards [Ioi_mem_nhds ha] with t ht
    simpa [F, Complex.finrank_real_complex] using
      (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (b := t) ht)
  have hh : HasDerivAt (fun t : ℝ => Real.pi / t) (- (Real.pi / a^2)) a := by
    have h := (hasDerivAt_const a Real.pi).div (hasDerivAt_id a) ha.ne'
    convert h using 1 <;> first | rfl | (simp [id] <;> ring)
  have he := (hdiff.congr_of_eventuallyEq hf.symm).unique hh
  simp only [F', neg_mul, integral_neg, neg_inj] at he
  exact he

private theorem norm_kernel {a : ℝ} (ha : 0 < a) (x y : ℂ) :
    ‖kernel a x y‖ = (a / Real.pi) * Real.exp (-(a/2) * ‖x-y‖^2) := by
  rw [kernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos ha Real.pi_pos),
    Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im, ← ofReal_pow]

private theorem abs_coord (j : Fin 2) (z : ℂ) : |coord j z| ≤ ‖z‖ := by
  unfold coord
  split
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

private def massBound (a : ℝ) : ℝ := (a/Real.pi) * (1+(a/4)⁻¹)
private def majorant (a : ℝ) (z : ℂ) : ℝ :=
  massBound a * Real.exp (-(a/4) * ‖z‖^2)

private theorem massBound_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ massBound a := by
  unfold massBound
  positivity

private theorem majorantInt {a : ℝ} (ha : 0 < a) : Integrable (majorant a) :=
  (gaussInt (show 0 < a/4 by positivity)).const_mul _

private theorem majorantBound {a : ℝ} (ha : 0 < a) (z : ℂ) :
    majorant a z ≤ massBound a := by
  unfold majorant
  simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 ≤ a/4 by positivity))
      (sq_nonneg ‖z‖))) (massBound_nonneg ha)

private theorem majorize {a : ℝ} (ha : 0 < a) (x y : ℂ) :
    (1+‖x-y‖^2) * ‖kernel a x y‖ ≤ majorant a (x-y) := by
  rw [norm_kernel ha, majorant, massBound]
  rw [mul_left_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg ha.le Real.pi_pos.le)
  simpa only [show 2*(a/4) = a/2 by ring] using
    (polyGauss (b := a/4) (r := ‖x-y‖) (by positivity))

private theorem kernelBound {a : ℝ} (ha : 0 < a) (x y : ℂ) :
    ‖kernel a x y‖ ≤ majorant a (x-y) := by
  exact (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans (majorize ha x y)

private theorem derivativeBound {a : ℝ} (ha : 0 < a) (j : Fin 2) (x y : ℂ) :
    ‖derivative a j x y‖ ≤ majorant a (x-y) := by
  simp only [derivative, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, ← coord_sub]
  apply le_trans _ (majorize ha x y)
  gcongr
  exact (abs_coord j (x-y)).trans (by nlinarith [sq_nonneg (‖x-y‖-1)])

private theorem intRight {a : ℝ} (ha : 0 < a) {k : ℂ → ℂ → ℂ}
    (hk : Continuous (fun p : ℂ × ℂ => k p.1 p.2))
    (hb : ∀ x y, ‖k x y‖ ≤ majorant a (x-y)) (x : ℂ) :
    Integrable (k x) := by
  have h : Integrable (fun y => majorant a (x-y)) := by
    simpa [sub_eq_add_neg, add_comm] using ((majorantInt ha).comp_add_right x).comp_neg
  exact h.mono' (hk.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall (hb x))

private theorem boundedMulInt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) : Integrable (fun x => f x * g x) μ := by
  refine (hf.norm.const_mul B).mono' (hf.1.mul hg) ?_
  filter_upwards with x
  rw [norm_mul, mul_comm B]
  gcongr
  exact hB x

private theorem derivProdInt {a : ℝ} (ha : 0 < a) (j k : Fin 2) (x w : ℂ) :
    Integrable (fun z : ℂ => derivative a j x z * derivative a k z w) :=
  boundedMulInt (intRight ha (cont_derivative a j) (derivativeBound ha j) x)
    ((cont_derivative a k).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (fun z => (derivativeBound ha k z w).trans (majorantBound ha _))

private theorem commIntForm {a : ℝ} (ha : 0 < a) (x w : ℂ) :
    derivativeCommutator a x w = ∫ z : ℂ,
      (derivative a 0 x z * derivative a 1 z w - derivative a 1 x z * derivative a 0 z w) := by
  unfold derivativeCommutator kernelProduct
  exact (integral_sub (derivProdInt ha 0 1 x w) (derivProdInt ha 1 0 x w)).symm

private theorem commTrans {a : ℝ} (ha : 0 < a) (o x w : ℂ) :
    derivativeCommutator a (o+x) (o+w) =
      exp (-I * (a : ℂ) * (wedge o (w-x) : ℂ)) * derivativeCommutator a x w := by
  rw [commIntForm ha, commIntForm ha, ← integral_const_mul]
  conv_lhs =>
    rw [← integral_add_right_eq_self (μ := (volume : Measure ℂ)) _ o]
  apply integral_congr_ae
  filter_upwards with z
  rw [add_comm z o]
  simp only [dtrans]
  rw [show ∀ c d x y z w : ℂ, c*x*(d*y)-c*z*(d*w) = (c*d)*(x*y-z*w)
    by intros; ring, phase_mul]

private theorem commProfile {a : ℝ} (ha : 0 < a) (w : ℂ) :
    derivativeCommutator a 0 w = (I / 2) * (‖w‖^2 : ℝ) * kernel a 0 w := by
  let m : ℂ := (1/2 : ℂ) * w
  let d : ℂ := -I*w
  have hinner (u : ℂ) : ⟪d,u⟫_ℝ = wedge u w := by
    simp [d, wedge, Complex.mul_re, Complex.mul_im] <;> ring
  have hdn : ‖d‖ = ‖w‖ := by simp [d, norm_mul]
  have hmid (u : ℂ) : ‖u+m‖^2 + ‖u+m-w‖^2 = 2*‖u‖^2 + ‖w‖^2/2 := by
    simp [m, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      ← Complex.ofReal_div] <;> ring
  have hw (u : ℂ) : wedge (0-(u+m)) (u+m-w) = wedge u w := by
    dsimp [m]
    simp [wedge, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_div] <;> ring
  have hwp (u : ℂ) : wedge (u+m) w = wedge u w := by
    dsimp [m]
    simp [wedge, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_div] <;> ring
  rw [commIntForm ha, ← integral_add_right_eq_self (μ := (volume : Measure ℂ)) _ m]
  simp_rw [prodDeriv, hw]
  have hp (u : ℂ) :
      kernel a 0 (u+m) * kernel a (u+m) w =
        (((a/Real.pi : ℝ) : ℂ)^2 * exp (-(a : ℂ) * (‖w‖^2 : ℝ) / 4)) *
        exp (-(a : ℂ) * ‖u‖^2 + I * (-a : ℝ) * ⟪d,u⟫_ℝ) := by
    simp only [kernel, wz, ofReal_zero, mul_zero, sub_zero, zero_sub, norm_neg, hwp]
    rw [mul_mul_mul_comm, ← pow_two, mul_assoc (_^2), ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    have hmid' := congrArg (fun r : ℝ => (r : ℂ)) (hmid u)
    push_cast at hmid'
    rw [hinner]
    linear_combination -(a : ℂ) / 2 * hmid'
  have hEq (u : ℂ) :
      -(wedge u w : ℂ) * (kernel a 0 (u+m) * kernel a (u+m) w) =
        -(((a/Real.pi : ℝ) : ℂ)^2 * exp (-(a : ℂ) * (‖w‖^2 : ℝ) / 4)) *
          ((⟪d,u⟫_ℝ : ℂ) * exp (-(a : ℂ) * ‖u‖^2 + I * (-a : ℝ) * ⟪d,u⟫_ℝ)) := by
    rw [hp, hinner]
    ring
  simp_rw [hEq]
  rw [integral_const_mul, gaussMomentFourier ha d, hdn, kernel]
  simp only [wz, ofReal_zero, mul_zero, sub_zero, zero_sub, norm_neg]
  push_cast
  have he : exp (-(a : ℂ) * (‖w‖ : ℂ)^2 / 4) *
      exp (-(a : ℂ) * (‖w‖ : ℂ)^2 / 4) =
      exp (-(a / 2 : ℂ) * (‖w‖ : ℂ)^2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [show ∀ c e q v : ℂ, - (c * e) * (q * v * e) = -(c*q*v)*(e*e) by intros; ring, he]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hp' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  <;> ring

private theorem commFormula {a : ℝ} (ha : 0 < a) (x y : ℂ) :
    derivativeCommutator a x y = (I / 2) * (‖x-y‖^2 : ℝ) * kernel a x y := by
  have h := commTrans ha x 0 (y-x)
  rw [add_zero, show x+(y-x)=y by abel, sub_zero, commProfile ha] at h
  have hw : wedge x (y-x) = wedge x y := by simp [wedge]; ring
  rw [h, congrFun (congrFun (kMag a) x) y, magneticKernel, norm_sub_rev x y, hw]
  ring

private theorem commMag {a : ℝ} (ha : 0 < a) :
    derivativeCommutator a = magneticKernel a (derivativeCommutator a 0) := by
  funext x y
  have h := commTrans ha x 0 (y-x)
  have hw : wedge x (y-x) = wedge x y := by simp [wedge]; ring
  simpa only [add_zero, show x+(y-x)=y by abel, sub_zero, magneticKernel, hw] using h

private theorem cont_comm {a : ℝ} (ha : 0 < a) :
    Continuous (fun p : ℂ × ℂ => derivativeCommutator a p.1 p.2) := by
  simp_rw [commFormula ha]
  have h := cont_kernel a
  exact (continuous_const.mul (continuous_ofReal.comp ((continuous_fst.sub continuous_snd).norm.pow 2))).mul h

private theorem commBound {a : ℝ} (ha : 0 < a) (x y : ℂ) :
    ‖derivativeCommutator a x y‖ ≤ majorant a (x-y) := by
  rw [commFormula ha]
  simp only [norm_mul, norm_div, norm_I, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖x-y‖)]
  exact (mul_le_mul_of_nonneg_right
    (show 1/2 * ‖x-y‖^2 ≤ 1+‖x-y‖^2 by nlinarith [sq_nonneg ‖x-y‖]) (norm_nonneg _)).trans
    (majorize ha x y)


private theorem rowMass {a : ℝ} (ha : 0 < a) {k : ℂ → ℂ → ℂ}
    (hk : Continuous (fun p : ℂ × ℂ => k p.1 p.2))
    (hb : ∀ x y, ‖k x y‖ ≤ majorant a (x-y)) (x : ℂ) :
    (∫ y : ℂ, ‖k x y‖) ≤ ∫ z : ℂ, majorant a z := by
  have h : Integrable (fun y => majorant a (x-y)) := by
    simpa [sub_eq_add_neg, add_comm] using ((majorantInt ha).comp_add_right x).comp_neg
  calc
    _ ≤ ∫ y, majorant a (x-y) :=
      integral_mono (intRight ha hk hb x).norm h (hb x)
    _ = _ := by
      simp_rw [sub_eq_add_neg, add_comm x]
      rw [integral_neg_eq_self (f := fun y : ℂ => majorant a (y+x)),
        integral_add_right_eq_self]

private theorem intPair {a : ℝ} (ha : 0 < a) {k : ℂ → ℂ → ℂ}
    (hk : Continuous (fun p : ℂ × ℂ => k p.1 p.2))
    (hb : ∀ x y, ‖k x y‖ ≤ majorant a (x-y)) {f : ℂ → ℂ} (hf : Integrable f) :
    Integrable (fun p : ℂ × ℂ => f p.1 * k p.1 p.2) := by
  change Integrable _ ((volume : Measure ℂ).prod volume)
  have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => f p.1 * k p.1 p.2)
      ((volume : Measure ℂ).prod volume) :=
    hf.1.comp_fst.mul hk.aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨Filter.Eventually.of_forall fun x =>
    (intRight ha hk hb x).const_mul (f x), ?_⟩
  refine (hf.norm.const_mul (∫ z, majorant a z)).mono' hm.norm.integral_prod_right' ?_
  filter_upwards with x
  simp_rw [norm_mul, integral_const_mul]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)), mul_comm (∫ z, majorant a z)]
  exact mul_le_mul_of_nonneg_left (rowMass ha hk hb x) (norm_nonneg (f x))

private theorem applyAssoc {k l : ℂ → ℂ → ℂ} {f : ℂ → ℂ} {o : ℂ}
    (h : Integrable (fun p : ℂ × ℂ => (k o p.1 * l p.1 p.2) * f p.2)) :
    Integrable (fun w => kernelProduct k l o w * f w) ∧
      applyKernel (kernelProduct k l) f o = applyKernel k (applyKernel l f) o := by
  let H (x w : ℂ) := (k o x * l x w) * f w
  change Integrable (Function.uncurry H) ((volume : Measure ℂ).prod volume) at h
  have h₁ (w : ℂ) : kernelProduct k l o w * f w = ∫ x, H x w :=
    (integral_mul_const _ _).symm
  have h₂ (x : ℂ) : k o x * applyKernel l f x = ∫ w, H x w := by
    simp_rw [H, mul_assoc, integral_const_mul, applyKernel]
  exact ⟨by
      have hr := h.integral_prod_right
      change Integrable (fun w => ∫ x, H x w) at hr
      simpa only [← h₁] using hr,
    by
      simp only [applyKernel] at h₂
      change (∫ w, kernelProduct k l o w * f w) =
        ∫ x, k o x * (∫ y, l x y * f y)
      simp_rw [h₁, h₂]
      exact (integral_integral_swap h).symm⟩

private theorem weightedPair {a : ℝ} (ha : 0 < a) {k l : ℂ → ℂ → ℂ}
    (hk : Continuous (fun p : ℂ × ℂ => k p.1 p.2))
    (hl : Continuous (fun p : ℂ × ℂ => l p.1 p.2))
    (hkb : ∀ x y, ‖k x y‖ ≤ majorant a (x-y))
    (hlb : ∀ x y, ‖l x y‖ ≤ majorant a (x-y))
    {f : ℂ → ℂ} (hf : Measurable f) {B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ B) (o : ℂ) :
    Integrable (fun p : ℂ × ℂ => (k o p.1 * l p.1 p.2) * f p.2) :=
  boundedMulInt (intPair ha hl hlb (intRight ha hk hkb o))
    (hf.comp measurable_snd).aestronglyMeasurable (fun p => hfB p.2)

private theorem projectedApply {a : ℝ} (ha : 0 < a) (f : ℂ → ℂ) (hf : Measurable f)
    (hfb : ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) (o : ℂ) :
    applyKernel (projected a) f o =
      applyKernel (kernel a) (fun x =>
        applyKernel (derivative a 0) (applyKernel (derivative a 1) f) x -
        applyKernel (derivative a 1) (applyKernel (derivative a 0) f) x) o := by
  obtain ⟨B, hB⟩ := hfb
  rw [projected, (applyAssoc (weightedPair ha (cont_kernel a) (cont_comm ha)
    (kernelBound ha) (commBound ha) hf hB o)).2]
  have h (x : ℂ) :
      applyKernel (derivativeCommutator a) f x =
        applyKernel (derivative a 0) (applyKernel (derivative a 1) f) x -
        applyKernel (derivative a 1) (applyKernel (derivative a 0) f) x := by
    have h₀ := applyAssoc (weightedPair ha (cont_derivative a 0) (cont_derivative a 1)
      (derivativeBound ha 0) (derivativeBound ha 1) hf hB x)
    have h₁ := applyAssoc (weightedPair ha (cont_derivative a 1) (cont_derivative a 0)
      (derivativeBound ha 1) (derivativeBound ha 0) hf hB x)
    rw [← h₀.2, ← h₁.2]
    unfold derivativeCommutator applyKernel
    simp_rw [sub_mul]
    exact integral_sub h₀.1 h₁.1
  exact congrArg (fun q : ℂ → ℂ => applyKernel (kernel a) q o) (funext h)

private theorem projectedPath {a : ℝ} (ha : 0 < a) (o w : ℂ) :
    Integrable (fun p : ℂ × ℂ => kernelPath a o w p.1 p.2) ∧
      projected a o w = ∫ p : ℂ × ℂ, kernelPath a o w p.1 p.2 := by
  have h (j k : Fin 2) : Integrable (fun p : ℂ × ℂ =>
      (kernel a o p.1 * derivative a j p.1 p.2) * derivative a k p.2 w) :=
    weightedPair ha (cont_kernel a) (cont_derivative a j) (kernelBound ha)
      (derivativeBound ha j)
      ((cont_derivative a k).comp (continuous_id.prodMk continuous_const)).measurable
      (fun z => (derivativeBound ha k z w).trans (majorantBound ha _)) o
  have hp : Integrable (fun p : ℂ × ℂ => kernelPath a o w p.1 p.2) := by
    simpa only [kernelPath, mul_sub, mul_assoc] using (h 0 1).sub' (h 1 0)
  refine ⟨hp, ?_⟩
  change projected a o w = ∫ p : ℂ × ℂ, kernelPath a o w p.1 p.2
    ∂((volume : Measure ℂ).prod volume)
  rw [integral_prod _ hp]
  unfold projected kernelProduct
  congr 1
  funext x
  rw [commIntForm ha x w, ← integral_const_mul]
  rfl


private theorem rowL2 {a : ℝ} (ha : 0 < a) {k : ℂ → ℂ → ℂ}
    (hk : Continuous (fun p : ℂ × ℂ => k p.1 p.2))
    (hb : ∀ x y, ‖k x y‖ ≤ majorant a (x-y)) (x : ℂ) :
    MemLp (k x) 2 := by
  have h := intRight ha hk hb x
  refine (memLp_two_iff_integrable_sq_norm h.1).2 ?_
  refine (h.norm.const_mul (massBound a)).mono' (by fun_prop) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two, mul_comm (massBound a)]
  exact mul_le_mul_of_nonneg_left ((hb x y).trans (majorantBound ha _)) (norm_nonneg (k x y))

private theorem traceInner (f g : ℂ → ℂ) (hf : MemLp f 2) (hg : MemLp g 2) :
    tracePair f g = ⟪hf.toLp f, hg.toLp g⟫_ℂ := by
  unfold tracePair
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂]
  simp [RCLike.inner_apply, mul_comm]

private theorem traceProduct (a : ℝ) (f g : ℂ → ℂ) :
    tracePair f g = profileProduct a (profileAdjoint f) g 0 := by
  unfold tracePair profileProduct profileAdjoint
  simp only [wz, ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub]
  exact (integral_neg_eq_self (f := fun z : ℂ => star (f z) * g z)
    (μ := (volume : Measure ℂ))).symm

private theorem projectedProduct {a : ℝ} (ha : 0 < a) (w : ℂ) :
    projected a 0 w = profileProduct a (kernel a 0) (derivativeCommutator a 0) w := by
  unfold projected kernelProduct profileProduct
  apply integral_congr_ae
  filter_upwards with z
  rw [congrFun (congrFun (commMag ha) z) w, magneticKernel, wh w z]
  push_cast
  ring_nf

private theorem kernelZero (a : ℝ) (w : ℂ) :
    kernel a 0 w = ((a/Real.pi * Real.exp (-(a/2)*‖w‖^2) : ℝ) : ℂ) := by
  simp only [kernel, wz, ofReal_zero, mul_zero, sub_zero, zero_sub, norm_neg]
  push_cast
  ring_nf

private theorem projectedDiagonal {a : ℝ} (ha : 0 < a) (o : ℂ) :
    projected a o o = tracePair (kernel a 0) (derivativeCommutator a 0) := by
  unfold projected kernelProduct tracePair
  conv_lhs =>
    rw [← integral_add_right_eq_self (μ := (volume : Measure ℂ)) _ o]
  apply integral_congr_ae
  filter_upwards with z
  have hk := ktrans a o 0 z
  have hc := commTrans ha o z 0
  simp only [add_zero, sub_zero, zero_sub] at hk hc
  rw [add_comm z o, hk, hc, mul_mul_mul_comm]
  rw [show exp (-I * (a : ℂ) * (wedge o z : ℂ)) *
      exp (-I * (a : ℂ) * (wedge o (-z) : ℂ)) = 1 by
    simpa [wrz] using phase_mul a o 0 z 0]
  simp only [one_mul, commFormula ha, sub_zero, zero_sub, norm_neg, kstar a 0 z,
    kernelZero, Complex.star_def, Complex.conj_ofReal]

private theorem traceNormalize {a : ℝ} (ha : 0 < a) (s : Set ℂ)
    (hs : 0 < volume.real s) :
    (∫ o in s, projected a o o) / (volume.real s : ℂ) =
      tracePair (kernel a 0) (derivativeCommutator a 0) := by
  simp_rw [projectedDiagonal ha, integral_const]
  have hn : (volume.real s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [Complex.real_smul, show (volume.restrict s).real Set.univ = volume.real s by
    simp [Measure.real], mul_comm, mul_div_cancel_right₀ _ hn]

private theorem chernIntegral {a : ℝ} (ha : 0 < a) :
    chern a = (Real.pi : ℂ) * ((a / Real.pi : ℝ) : ℂ)^3 *
      ∫ p : ℂ × ℂ,
        exp (-(a : ℂ) * ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) -
          p.1 * (starRingEnd ℂ) p.2)) *
          (p.1 * (starRingEnd ℂ) p.2 - p.2 * (starRingEnd ℂ) p.1) := by
  rw [chern, ← projectedDiagonal ha 0, (projectedPath ha 0 0).2]
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  have h := diagonal_eq a 0 p.1 p.2
  simp only [zero_add, diagonal] at h
  rw [h]
  have hxy (x y : ℂ) : x * (starRingEnd ℂ) y - y * (starRingEnd ℂ) x =
      -2*I*(wedge x y : ℂ) := by
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, wedge] <;> ring
  rw [hxy]
  ring

private theorem chernValue {a : ℝ} (ha : 0 < a) : chern a = -1 := by
  have h (w : ℂ) : star (kernel a 0 w) * derivativeCommutator a 0 w =
      ((I / 2) * ((a/Real.pi : ℝ) : ℂ)^2) *
      ((‖w‖^2 * Real.exp (-a*‖w‖^2) : ℝ) : ℂ) := by
    rw [commProfile ha, kernelZero]
    simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast
    rw [show -(a : ℂ) * (‖w‖ : ℂ)^2 = -(a/2 : ℂ) * (‖w‖ : ℂ)^2 +
      -(a/2 : ℂ) * (‖w‖ : ℂ)^2 by ring, Complex.exp_add]
    ring
  rw [chern, tracePair]
  simp_rw [h]
  rw [integral_const_mul, integral_complex_ofReal, gaussMoment ha]
  push_cast
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hp' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  linear_combination Complex.I_sq

private abbrev PlaneL2 := Lp ℂ 2 (volume : Measure ℂ)

private theorem countableBasis {ι : Type} (b : HilbertBasis ι ℂ PlaneL2) : Countable ι := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  letI : SecondCountableTopology PlaneL2 := Lp.SecondCountableTopology
  have h : Pairwise (fun i j => Disjoint (Metric.ball (b i) (1/2)) (Metric.ball (b j) (1/2))) := by
    intro i j hij
    refine Set.disjoint_left.mpr (fun x hi hj => ?_)
    have hdist : dist (b i) (b j) < 1 := by
      have hi' := Metric.mem_ball.mp hi
      have hj' := Metric.mem_ball.mp hj
      linarith [dist_triangle (b i) x (b j), dist_comm (b i) x]
    have hnorm : ‖b i-b j‖^2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.inner_eq_zero hij,
        b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one]
      norm_num
    rw [dist_eq_norm] at hdist
    nlinarith [norm_nonneg (b i-b j)]
  exact h.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)

private theorem majorantL2 {a : ℝ} (ha : 0 < a) : MemLp (majorant a) 2 := by
  have h := majorantInt ha
  have hp (z : ℂ) : 0 ≤ majorant a z :=
    mul_nonneg (massBound_nonneg ha) (Real.exp_pos _).le
  refine (memLp_two_iff_integrable_sq_norm h.1).2 ?_
  refine (h.norm.const_mul (massBound a)).mono' (by fun_prop) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two, mul_comm (massBound a),
    Real.norm_of_nonneg (hp z)]
  exact mul_le_mul_of_nonneg_left (majorantBound ha z) (hp z)

private theorem rowLpNorm {a : ℝ} (ha : 0 < a) {g : ℂ → ℂ} (hg : MemLp g 2)
    (x : ℂ) (hb : ∀ y, ‖g y‖ ≤ majorant a (x-y)) :
    ‖hg.toLp g‖ ≤ (eLpNorm (majorant a) 2 volume).toReal := by
  have h := eLpNorm_mono_real (p := (2 : ℝ≥0∞)) (μ := (volume : Measure ℂ))
    (g := fun y => majorant a (y-x))
    (fun y => by simpa only [majorant, norm_sub_rev y x] using hb y)
  have he : eLpNorm (fun y => majorant a (y-x)) 2 volume = eLpNorm (majorant a) 2 volume := by
    have hm := eLpNorm_comp_measurePreserving (g := majorant a)
      (p := (2 : ℝ≥0∞)) (majorantL2 ha).1
      (measurePreserving_add_right (volume : Measure ℂ) (-x))
    change eLpNorm (fun y : ℂ => majorant a (y + -x)) 2 volume = _ at hm
    simpa only [sub_eq_add_neg] using hm
  rw [he] at h
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_mono (majorantL2 ha).2.ne h

private theorem besselENN {ι : Type} (b : HilbertBasis ι ℂ PlaneL2) (u : PlaneL2) :
    (∑' i, ENNReal.ofReal (‖⟪b i,u⟫_ℂ‖^2)) ≤ ENNReal.ofReal (‖u‖^2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
    (b.orthonormal.inner_products_summable u)]
  exact ENNReal.ofReal_le_ofReal (b.orthonormal.tsum_inner_products_le u)

private theorem windowFinite {ι : Type} [Countable ι] (s : Set ℂ) (hs : volume s ≠ ∞)
    (g : ι → ℂ → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hb : ∀ x, (∑' i, g i x) ≤ B) :
    (∑' i, ∫⁻ x in s, g i x) ≠ ∞ := by
  rw [← lintegral_tsum (fun i => (hg i).aemeasurable)]
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ _ in s, B := lintegral_mono hb
    _ < ∞ := by simpa only [lintegral_const, Measure.restrict_apply_univ] using
      ENNReal.mul_lt_top hB.lt_top hs.lt_top

set_option maxHeartbeats 1000000 in
private theorem windowEq {a : ℝ} (ha : 0 < a) (ι : Type)
    (b : HilbertBasis ι ℂ PlaneL2) (s : Set ℂ) (_hs : MeasurableSet s) (hfin : volume s ≠ ∞) :
    (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖applyKernel (kernel a) (b i) x‖ ^ 2)) ≠ ∞ ∧
    (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖applyKernel
      (fun x y => derivativeCommutator a y x) (fun y => star (b i y)) x‖ ^ 2)) ≠ ∞ ∧
    windowTrace a b s = (∫ o in s, projected a o o) ∧
    (0 < volume.real s → windowTrace a b s / (volume.real s : ℂ) =
      tracePair (kernel a 0) (derivativeCommutator a 0)) := by
  letI := countableBasis b
  let K (x y : ℂ) := kernel a y x
  let C (x y : ℂ) := derivativeCommutator a y x
  have hs : Continuous (Prod.swap : ℂ × ℂ → ℂ × ℂ) := continuous_swap
  have hK : Continuous (fun p : ℂ × ℂ => K p.1 p.2) := by
    change Continuous ((fun p : ℂ × ℂ => kernel a p.1 p.2) ∘ Prod.swap)
    exact (cont_kernel a).comp hs
  have hC : Continuous (fun p : ℂ × ℂ => C p.1 p.2) := by
    change Continuous ((fun p : ℂ × ℂ => derivativeCommutator a p.1 p.2) ∘ Prod.swap)
    exact (cont_comm ha).comp hs
  have hKb (x y : ℂ) : ‖K x y‖ ≤ majorant a (x-y) := by
    simpa only [K, majorant, norm_sub_rev y x] using kernelBound ha y x
  have hCb (x y : ℂ) : ‖C x y‖ ≤ majorant a (x-y) := by
    simpa only [C, majorant, norm_sub_rev y x] using commBound ha y x
  let L (x : ℂ) : PlaneL2 := (rowL2 ha hK hKb x).toLp (K x)
  let R (x : ℂ) : PlaneL2 := (rowL2 ha hC hCb x).toLp (C x)
  let A (i : ι) (x : ℂ) := applyKernel (kernel a) (b i) x
  let B (i : ι) (x : ℂ) := applyKernel C (fun y => star (b i y)) x
  have hA (i : ι) (x : ℂ) : A i x = ⟪L x, b i⟫_ℂ := by
    have h := traceInner (K x) (b i) (rowL2 ha hK hKb x) (Lp.memLp (b i))
    simpa [tracePair, K, L, A, applyKernel, kstar a x] using h
  have hB (i : ι) (x : ℂ) : B i x = ⟪b i, R x⟫_ℂ := by
    have h := traceInner (b i) (C x) (Lp.memLp (b i)) (rowL2 ha hC hCb x)
    simpa [tracePair, R, B, applyKernel, mul_comm] using h
  have hAB (i : ι) : Measurable (A i) ∧ Measurable (B i) := by
    have hm := (Lp.stronglyMeasurable (b i)).measurable.comp
      (measurable_snd : Measurable (Prod.snd : ℂ × ℂ → ℂ))
    exact ⟨((cont_kernel a).measurable.mul hm).stronglyMeasurable.integral_prod_right'.measurable,
      (hC.measurable.mul (continuous_star.measurable.comp hm)).stronglyMeasurable.integral_prod_right'.measurable⟩
  let T : ℝ := (eLpNorm (majorant a) 2 volume).toReal
  have hLA (x : ℂ) : ‖L x‖ ≤ T := rowLpNorm ha _ _ (hKb x)
  have hRB (x : ℂ) : ‖R x‖ ≤ T := rowLpNorm ha _ _ (hCb x)
  have htA (x : ℂ) : (∑' i, ENNReal.ofReal (‖A i x‖^2)) ≤ ENNReal.ofReal (T^2) := by
    have hn (i : ι) : ‖A i x‖ = ‖⟪b i, L x⟫_ℂ‖ := by
      rw [hA, ← inner_conj_symm (L x) (b i)]
      exact RCLike.norm_conj _
    simp_rw [hn]
    exact (besselENN b (L x)).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact hLA x))
  have htB (x : ℂ) : (∑' i, ENNReal.ofReal (‖B i x‖^2)) ≤ ENNReal.ofReal (T^2) := by
    simp_rw [hB]
    exact (besselENN b (R x)).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact hRB x))
  have hfa := windowFinite s hfin (fun i x => ENNReal.ofReal (‖A i x‖^2))
    (fun i => (hAB i).1.norm.pow_const 2 |>.ennreal_ofReal) ENNReal.ofReal_ne_top htA
  have hfb := windowFinite s hfin (fun i x => ENNReal.ofReal (‖B i x‖^2))
    (fun i => (hAB i).2.norm.pow_const 2 |>.ennreal_ofReal) ENNReal.ofReal_ne_top htB
  have hfAB : (∑' i, ∫⁻ x in s, ‖A i x * B i x‖ₑ) ≠ ∞ := by
    refine windowFinite s hfin (B := ENNReal.ofReal (T^2) + ENNReal.ofReal (T^2))
      (fun i x => ‖A i x * B i x‖ₑ) (fun i => ((hAB i).1.mul (hAB i).2).enorm)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) ?_
    intro x
    calc
      _ ≤ ∑' i, (ENNReal.ofReal (‖A i x‖^2) + ENNReal.ofReal (‖B i x‖^2)) := by
        apply ENNReal.tsum_le_tsum
        intro i
        rw [← ofReal_norm, norm_mul, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hsq := sq_nonneg (‖A i x‖ - ‖B i x‖)
        have hmul := mul_nonneg (norm_nonneg (A i x)) (norm_nonneg (B i x))
        nlinarith
      _ ≤ ENNReal.ofReal (T^2) + ENNReal.ofReal (T^2) := by
        rw [ENNReal.tsum_add]
        exact add_le_add (htA x) (htB x)
  have he : windowTrace a b s = ∫ x in s, projected a x x := by
    change (∑' i, ∫ x in s, A i x * B i x) = _
    rw [← integral_tsum (μ := volume.restrict s) (f := fun i x => A i x * B i x)
      (fun i => ((hAB i).1.mul (hAB i).2).aestronglyMeasurable) hfAB]
    apply integral_congr_ae
    filter_upwards with x
    simp_rw [hA, hB]
    rw [b.tsum_inner_mul_inner]
    change ⟪(rowL2 ha hK hKb x).toLp (K x), (rowL2 ha hC hCb x).toLp (C x)⟫_ℂ = _
    rw [← traceInner]
    simp [tracePair, K, C, kstar a x, projected, kernelProduct]
  exact ⟨hfa, hfb, he, fun hp => by rw [he]; exact traceNormalize ha s hp⟩


theorem OMA.solution : type_of% @OMA.S_mo_321067.main := by
  intro a ha
  refine ⟨deriv_at a, apply_deriv a, kdiag a, diagonal_eq a, projectedApply ha,
    projectedPath ha, ?_, ?_, projectedProduct ha, projectedDiagonal ha,
    traceNormalize ha, windowEq ha, chernIntegral ha, chernValue ha⟩
  · exact ⟨kMag a, dMag a, commMag ha,
      intRight ha (cont_kernel a) (kernelBound ha) 0,
      fun j => intRight ha (cont_derivative a j) (derivativeBound ha j) 0,
      intRight ha (cont_comm ha) (commBound ha) 0,
      rowL2 ha (cont_kernel a) (kernelBound ha) 0,
      rowL2 ha (cont_comm ha) (commBound ha) 0, kstar a⟩
  · exact fun f g hf hg => ⟨traceInner f g hf hg, traceProduct a f g⟩

end
