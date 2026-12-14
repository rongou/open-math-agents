import OMAStatements.S_mo_342097

open MeasureTheory Set
open scoped Real

-- Gaussian integrals of Hermite polynomials and their first moments.
private noncomputable def H (n : ℕ) : Polynomial ℤ := Polynomial.hermite n

private lemma H_deriv (n : ℕ) : (H (n + 1)).derivative = (n + 1 : ℕ) • H n := by
  change (Polynomial.hermite (n + 1)).derivative = _
  induction n with
  | zero => simp [H, Polynomial.hermite_zero]
  | succ n ih =>
    change (Polynomial.hermite (n + 1)).derivative = (n + 1 : ℕ) • Polynomial.hermite n at ih
    change (Polynomial.hermite (n + 1 + 1)).derivative =
      (n + 1 + 1 : ℕ) • Polynomial.hermite (n + 1)
    rw [Polynomial.hermite_succ (n + 1), Polynomial.derivative_sub,
      Polynomial.derivative_mul, ih, map_nsmul]
    have hm : Polynomial.X * ((n+1) • Polynomial.hermite n) =
        (n+1) • (Polynomial.X * Polynomial.hermite n) := by
      simp only [nsmul_eq_mul]
      ring
    rw [Polynomial.derivative_X, one_mul, add_sub_assoc, hm, ← nsmul_sub,
      ← Polynomial.hermite_succ n]
    simp only [add_nsmul, one_nsmul]
    abel

private noncomputable def herm (n : ℕ) (x : ℝ) : ℝ :=
  Polynomial.eval x ((H n).map (Int.castRingHom ℝ))
private noncomputable def weight (a : ℝ) (x : ℝ) : ℝ := Real.exp (-a * x^2)

private lemma integrable_poly_weight (a : ℝ) (ha : 0 < a) (p : Polynomial ℤ) :
    Integrable (fun x : ℝ ↦ Polynomial.aeval x p * weight a x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    apply (hp.add hq).congr
    filter_upwards with x
    simp [add_mul]
  | monomial n k =>
    have hm : Integrable (fun x : ℝ ↦ x ^ n * weight a x) := by
      simpa only [Real.rpow_natCast, weight] using
        integrable_rpow_mul_exp_neg_mul_sq ha (s := (n : ℝ))
          (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg n))
    simpa [weight, mul_assoc] using hm.const_mul (k : ℝ)

private lemma integrable_H (n : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun x ↦ herm n x * weight a x) :=
  by simpa [herm, Polynomial.aeval_def, Polynomial.eval_map] using integrable_poly_weight a ha (H n)

private lemma integrable_xH (n : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun x ↦ x * herm n x * weight a x) := by
  apply (integrable_poly_weight a ha (Polynomial.X * H n)).congr
  filter_upwards with x
  simp [herm, Polynomial.aeval_def, Polynomial.eval_map]

private noncomputable def L (n : ℕ) (a : ℝ) : ℝ := ∫ x, herm n x * weight a x
private noncomputable def K (n : ℕ) (a : ℝ) : ℝ := ∫ x, x * herm n x * weight a x

private lemma K_succ (n : ℕ) (a : ℝ) (ha : 0 < a) :
    K (n + 1) a = (n + 1 : ℝ) / (2*a) * L n a := by
  have hd (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ herm (n+1) y * weight a y)
        ((n+1 : ℝ) * (herm n x * weight a x) -
          (2*a) * (x * herm (n+1) x * weight a x)) x := by
    have hp : HasDerivAt (herm (n+1)) ((n+1 : ℝ) * herm n x) x := by
      unfold herm
      have he : Polynomial.eval x ((H (n+1)).map (Int.castRingHom ℝ)).derivative =
          (n+1 : ℝ) * Polynomial.eval x ((H n).map (Int.castRingHom ℝ)) := by
        simp [H_deriv, add_mul]
      rw [← he]
      exact ((H (n+1)).map (Int.castRingHom ℝ)).hasDerivAt x
    have hw : HasDerivAt (weight a) (weight a x * (-a * (2*x))) x := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y^2) (2*x) x := by
        have h := (hasDerivAt_id x).pow 2
        change HasDerivAt (fun y : ℝ ↦ y^2) (((2:ℕ):ℝ)*x^(2-1)*1) x at h
        norm_num at h
        exact h
      exact (hsq.const_mul (-a)).exp
    convert hp.mul hw using 1 <;> first | rfl | ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (((integrable_H n a ha).const_mul _).sub ((integrable_xH (n+1) a ha).const_mul _))
    (integrable_H (n+1) a ha)
  rw [integral_sub ((integrable_H n a ha).const_mul _)
    ((integrable_xH (n+1) a ha).const_mul _), integral_const_mul, integral_const_mul] at hz
  change (n+1 : ℝ) * L n a - 2*a * K (n+1) a = 0 at hz
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : 2*a ≠ 0)]
  linarith

private lemma L_succ_succ (n : ℕ) (a : ℝ) (ha : 0 < a) :
    L (n + 2) a = (-(n+1 : ℝ) * (1 - 1/(2*a))) * L n a := by
  unfold L
  have hh (x : ℝ) : herm (n+2) x = x * herm (n+1) x - (n+1 : ℝ) * herm n x := by
    unfold herm
    change Polynomial.eval x ((Polynomial.hermite (n+1+1)).map _) = _
    rw [Polynomial.hermite_succ (n+1)]
    change Polynomial.eval x ((Polynomial.X * H (n+1) - (H (n+1)).derivative).map _) = _
    simp [H_deriv, add_mul]
  simp_rw [hh, sub_mul, mul_assoc (n+1 : ℝ)]
  rw [integral_sub (integrable_xH (n+1) a ha) ((integrable_H n a ha).const_mul _),
    integral_const_mul]
  change K (n+1) a - (n+1 : ℝ) * L n a = (-(n+1 : ℝ) * (1 - 1/(2*a))) * L n a
  rw [K_succ n a ha]
  ring


private noncomputable def momentFactor : ℕ → ℝ
  | 0 => 1
  | m + 1 => (2*(m : ℝ)+1) * momentFactor m

private lemma momentFactor_pos (m : ℕ) : 0 < momentFactor m := by
  induction m with
  | zero => simp [momentFactor]
  | succ m ih => exact mul_pos (by positivity) ih

private lemma L_even (m : ℕ) (a : ℝ) (ha : 0 < a) :
    L (2*m) a = (-1 : ℝ)^m * momentFactor m * (1 - 1/(2*a))^m * Real.sqrt (Real.pi / a) := by
  induction m with
  | zero =>
    simpa [L, herm, H, weight, Polynomial.hermite_zero, momentFactor] using integral_gaussian a
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega, L_succ_succ (2*m) a ha, ih]
    push_cast
    simp only [momentFactor, pow_succ]
    ring

private lemma K_odd (m : ℕ) (a : ℝ) (ha : 0 < a) :
    K (2*m+1) a = (-1 : ℝ)^m * momentFactor (m+1) * (1-1/(2*a))^m *
      (Real.sqrt (Real.pi/a) / (2*a)) := by
  rw [K_succ (2*m) a ha, L_even m a ha]
  push_cast
  simp only [momentFactor]
  ring

private lemma K_zero (a : ℝ) (ha : 0 < a) : K 0 a = 0 := by
  have hd (x : ℝ) : HasDerivAt (fun y ↦ weight a y) ((-2*a) * (x * herm 0 x * weight a x)) x := by
    have hw := (((hasDerivAt_id x).pow 2).const_mul (-a)).exp
    convert hw using 1; all_goals simp [weight, herm, H, Polynomial.hermite_zero] <;> ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((integrable_xH 0 a ha).const_mul _) (integrable_exp_neg_mul_sq ha)
  rw [integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by linarith)

private lemma L_odd (m : ℕ) (a : ℝ) (ha : 0 < a) : L (2*m+1) a = 0 := by
  induction m with
  | zero =>
    have h : L 1 a = K 0 a := by
      simp [L, K, herm, H, Polynomial.hermite_zero]
    simpa only [mul_zero, zero_add, h] using K_zero a ha
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+2 by omega, L_succ_succ (2*m+1) a ha, ih, mul_zero]

private lemma K_even (m : ℕ) (a : ℝ) (ha : 0 < a) : K (2*m) a = 0 := by
  cases m with
  | zero => simpa using K_zero a ha
  | succ m =>
    rw [show 2*(m+1)=2*m+1+1 by omega, K_succ (2*m+1) a ha, L_odd m a ha, mul_zero]

private lemma sqrt_factorial_le (m : ℕ) :
    Real.sqrt ((2*m+1).factorial : ℝ) ≤ momentFactor (m+1) := by
  have h (k : ℕ) : ((2*k+1).factorial : ℝ) ≤ momentFactor (k+1)^2 := by
    induction k with
    | zero => norm_num [momentFactor]
    | succ k ih =>
      rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      rw [show momentFactor (k+1+1)= (2*((k+1:ℕ):ℝ)+1)*momentFactor (k+1) from rfl]
      have hk : (0:ℝ) ≤ k := by positivity
      have hm : 0 ≤ momentFactor (k+1)^2 := sq_nonneg _
      have h₁ : (2*(k:ℝ)+1+1+1) * (2*(k:ℝ)+1+1) ≤ (2*(k+1:ℕ)+1)^2 := by
        push_cast
        nlinarith
      calc
        _ = ((2*(k:ℝ)+1+1+1) * (2*(k:ℝ)+1+1)) *
          ((2*k+1).factorial : ℝ) := by ring
        _ ≤ ((2*(k:ℝ)+1+1+1) * (2*(k:ℝ)+1+1)) *
          momentFactor (k+1)^2 := mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right h₁ hm
  simpa [Real.sqrt_sq (momentFactor_pos (m+1)).le] using Real.sqrt_le_sqrt (h m)

private noncomputable def q (j : ℕ) : ℝ := (Real.pi * ((j : ℝ) + 1/2))^2

private lemma q_pos (j : ℕ) : 0 < q j := by
  unfold q
  positivity

private lemma summable_q_inv : Summable (fun j : ℕ ↦ 1 / q j) := by
  have h : Summable (fun j : ℕ ↦ 1 / ((j:ℝ)+1)^2) := by
    have h₀ : Summable (fun j : ℕ ↦ 1 / (j:ℝ)^2) :=
      (Real.summable_one_div_nat_pow).2 (by decide)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h₀
  apply Summable.of_nonneg_of_le (fun i ↦ by exact div_nonneg zero_le_one (q_pos i).le) _ (h.mul_left (4/Real.pi^2))
  intro j
  have hcast : (0:ℝ) ≤ j := by positivity
  unfold q
  have hp := Real.pi_pos
  rw [mul_pow]
  have hlow : (j:ℝ)+1 ≤ 2*((j:ℝ)+1/2) := by linarith
  have hsq : ((j:ℝ)+1)^2 ≤ (2*((j:ℝ)+1/2))^2 :=
    pow_le_pow_left₀ (by positivity) hlow _
  field_simp
  nlinarith [sq_pos_of_pos hp]

-- Evaluate the cotangent partial fractions at a half-integer real part.
private lemma tanh_series (x : ℝ) :
    Real.tanh x = 2 * ∑' j : ℕ, x / (x^2 + q j) := by
  let z : ℂ := (1/2 : ℂ) + (x : ℂ) * Complex.I / Real.pi
  have hzre : z.re = 1/2 := by
    simp [z, Complex.div_ofReal_re, Complex.mul_re]
  have hzim : z.im = x / Real.pi := by
    simp [z, Complex.div_ofReal_im, Complex.mul_im]
  have hz : z ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨k,hk⟩
    have hh := congrArg Complex.re hk
    rw [hzre, Complex.intCast_re] at hh
    have htwice : ((2*k : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact (show (2*k : ℤ) ≠ 1 by omega) (by exact_mod_cast htwice)
  have hcot : (↑Real.pi * Complex.cot (↑Real.pi * z)).im = -Real.pi * Real.tanh x := by
    have he : (↑Real.pi : ℂ) * z = (x : ℂ) * Complex.I + ↑Real.pi / 2 := by
      dsimp [z]
      field_simp [Real.pi_ne_zero]
      ring
    rw [he, Complex.cot, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two,
      Complex.sin_mul_I, Complex.cos_mul_I]
    rw [show -(Complex.sinh ↑x * Complex.I) / Complex.cosh ↑x = -Complex.tanh ↑x * Complex.I by
      rw [Complex.tanh_eq_sinh_div_cosh]; ring, ← Complex.ofReal_tanh]
    have hre := congrArg Complex.re (Complex.ofReal_tanh x).symm
    change (Complex.tanh (↑x)).re = _ at hre
    simp [Complex.mul_im, hre]
    rfl
  have hi (u : ℂ) (j : ℕ) (hu : u.im = x / Real.pi)
      (hur : u.re^2 = ((j:ℝ)+1/2)^2) :
      (1/u).im = -Real.pi * (x / (x^2 + q j)) := by
    rw [one_div, Complex.inv_im, Complex.normSq_apply, hu]
    rw [← sq u.re, ← sq (x / Real.pi), hur]
    unfold q
    have hden : 0 < ((j:ℝ)+1/2)^2 + (x/Real.pi)^2 := by positivity
    field_simp [Real.pi_ne_zero]
    ring
  let f : ℕ → ℝ := fun j ↦ x / (x^2 + q j)
  have hf : Summable f := by
    apply Summable.of_norm_bounded (summable_q_inv.mul_left |x|)
    intro j
    change ‖x / (x^2 + q j)‖ ≤ |x| * (1 / q j)
    have hq := q_pos j
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [sq_nonneg x] : 0 < x^2+q j)]
    have hmono : 1/(x^2+q j) ≤ 1/q j := one_div_le_one_div_of_le hq (by linarith [sq_nonneg x])
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hmono (abs_nonneg x)
  have h₀ : (1/z).im = -Real.pi * f 0 :=
    hi z 0 hzim (by rw [hzre]; norm_num)
  have hterm (j : ℕ) : (cotTerm z j).im = (-Real.pi * f j) + (-Real.pi * f (j+1)) := by
    rw [cotTerm, Complex.add_im,
      hi (z - (j+1)) j (by simp [hzim]) (by simp [hzre, Complex.sub_re]; ring),
      hi (z + (j+1)) (j+1) (by simp [hzim]) (by simp [hzre, Complex.add_re]; ring)]
  have h := congrArg Complex.im (cot_series_rep' hz)
  rw [Complex.sub_im, hcot, h₀, Complex.im_tsum (summable_cotTerm hz)] at h
  simp_rw [hterm] at h
  have hf' : Summable (fun j ↦ f (j+1)) := (summable_nat_add_iff 1).2 hf
  rw [(hf.mul_left (-Real.pi)).tsum_add (hf'.mul_left (-Real.pi)),
    hf.tsum_mul_left, hf'.tsum_mul_left] at h
  have hs := hf.tsum_eq_zero_add
  have hp := Real.pi_pos
  have he : -Real.pi * Real.tanh x = -Real.pi * (2 * ∑' j, f j) := by rw [hs] at h ⊢; linarith
  exact mul_left_cancel₀ (by linarith : -Real.pi ≠ 0) he

private noncomputable def J (n : ℕ) (a r : ℝ) : ℝ :=
  ∫ x : ℝ, (x * herm n x * weight a x) / (x^2+r)

private lemma J_integrand_integrable (n : ℕ) (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ (x * herm n x * weight a x) / (x^2+r)) := by
  apply ((integrable_xH n a ha).const_mul (1/r)).mono
  · apply Continuous.aestronglyMeasurable
    apply Continuous.div (by unfold herm weight; fun_prop) (by fun_prop)
    intro x
    linarith [sq_nonneg x]
  · filter_upwards with x
    have hp : 0 < x^2+r := by linarith [sq_nonneg x]
    have hbound : 1/(x^2+r) ≤ 1/r := one_div_le_one_div_of_le hr (by linarith [sq_nonneg x])
    rw [norm_div, norm_mul (1/r), Real.norm_eq_abs (x^2+r), abs_of_pos hp, Real.norm_eq_abs (1/r),
      abs_of_pos (by positivity : 0<1/r)]
    calc
      _ = ‖x * herm n x * weight a x‖ * (1/(x^2+r)) := by ring
      _ ≤ ‖x * herm n x * weight a x‖ * (1/r) :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ = _ := by ring

-- Use a Laplace integral for each resolvent and integrate the Hermite polynomial first.
private lemma J_eq (n : ℕ) (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    J n a r = ∫ t : ℝ in Ioi 0, Real.exp (-r*t) * K n (a+t) ∧
      IntegrableOn (fun t : ℝ ↦ Real.exp (-r*t) * K n (a+t)) (Ioi 0) := by
  let ν : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let f : ℝ → ℝ → ℝ := fun x t ↦ (x * herm n x * weight a x) * Real.exp (-(x^2+r)*t)
  have hf : Integrable (Function.uncurry f) (volume.prod ν) := by
    apply ((integrable_xH n a ha).mul_prod (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0)).mono
    · apply Continuous.aestronglyMeasurable
      unfold f herm weight Function.uncurry
      fun_prop
    · have he : ∀ᵐ z : ℝ × ℝ ∂(volume : Measure ℝ).prod ν, 0 ≤ z.2 := by
        apply (Measure.ae_prod_iff_ae_ae
          (measurableSet_Ici.preimage (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
            : MeasurableSet {z : ℝ × ℝ | 0 ≤ z.2})).2
        exact Filter.Eventually.of_forall fun _ ↦
          (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi (0:ℝ))
            measurableSet_Ioi).mono fun t ht ↦
              show 0 ≤ t from (show 0 < t from ht).le
      filter_upwards [he] with z hz
      simp only [Function.uncurry, f, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      gcongr
      nlinarith [mul_nonneg (sq_nonneg z.1) hz]
  have hleft (x : ℝ) : (∫ t, f x t ∂ν) = (x * herm n x * weight a x) / (x^2+r) := by
    have hq : -(x^2+r) < 0 := by linarith [sq_nonneg x]
    rw [show (∫ t, f x t ∂ν) = (x * herm n x * weight a x) *
        (∫ t, Real.exp (-(x^2+r)*t) ∂ν) from integral_const_mul _ _, integral_exp_mul_Ioi hq]
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq, ← div_eq_mul_one_div]
  have hright (t : ℝ) : (∫ x, f x t) = Real.exp (-r*t) * K n (a+t) := by
    rw [K, ← integral_const_mul]
    congr 1
    funext x
    have harg : -a*x^2 + (-(x^2+r)*t) = -r*t + (-(a+t)*x^2) := by ring
    dsimp only [f, weight]
    rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add, harg]
  constructor
  · simpa only [J, hleft, hright] using integral_integral_swap hf
  · apply hf.integral_prod_right.congr
    filter_upwards with t
    exact hright t

private lemma signed_K (m : ℕ) (a : ℝ) (ha : 0 < a) :
    (-1:ℝ)^m * K (2*m+1) a =
      momentFactor (m+1) * (1-1/(2*a))^m * (Real.sqrt (Real.pi/a)/(2*a)) := by
  rw [K_odd m a ha]
  calc
    _ = ((-1:ℝ)*(-1))^m *
        (momentFactor (m+1) * (1-1/(2*a))^m * (Real.sqrt (Real.pi/a)/(2*a))) := by
      rw [mul_pow]
      ring
    _ = _ := by norm_num

private lemma signed_J (m : ℕ) (a r : ℝ) (ha : 1/2 ≤ a) (hr : 0 < r) :
    0 ≤ (-1:ℝ)^m * J (2*m+1) a r := by
  rw [(J_eq (2*m+1) a r (by linarith) hr).1, ← integral_const_mul]
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hat : 0 < a+t := by linarith
  have hbase : 0 ≤ 1 - 1/(2*(a+t)) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : 0 < 2*(a+t))).2
    linarith
  rw [mul_left_comm, signed_K m (a+t) hat]
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg
    (momentFactor_pos _).le (pow_nonneg hbase _)) (by positivity))

private lemma moment_estimate (m : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    momentFactor (m+1) / 2 * Real.exp (-((m:ℝ)/u + 2*u)) ≤
      (-1:ℝ)^m * K (2*m+1) u := by
  have hup : 0 < u := by linarith
  have hbase : Real.exp (-1/u) ≤ 1 - 1/(2*u) := by
    rw [neg_div, Real.exp_neg]
    have he : 1+1/u ≤ Real.exp (1/u) := by
      simpa [add_comm] using Real.add_one_le_exp (1/u)
    have h := one_div_le_one_div_of_le (by positivity : 0 < 1+1/u) he
    rw [one_div] at h
    refine h.trans ?_
    field_simp
    nlinarith
  have hr : Real.exp (-((m:ℝ)/u)) ≤ (1-1/(2*u))^m := by
    rw [show -((m:ℝ)/u) = (m:ℝ)*(-1/u) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hbase _
  have hs : 1/u ≤ Real.sqrt (Real.pi/u) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity : 0 < u^2) hup]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg u), sq_nonneg (u-1)]
  have hexp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hden : Real.exp (-(2*u)) / 2 ≤ Real.sqrt (Real.pi/u)/(2*u) := by
    rw [Real.exp_neg, show Real.exp (2*u) = Real.exp u ^ (2:ℕ) by
      simpa only [Nat.cast_ofNat] using Real.exp_nat_mul u 2]
    have he2 : u^2 ≤ (Real.exp u)^2 := pow_le_pow_left₀ hup.le hexp _
    have hh := one_div_le_one_div_of_le (by positivity : 0 < u^2) he2
    calc
      _ ≤ (1/u^2)/2 := by simpa [one_div] using div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)
      _ = (1/u)/(2*u) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hs (by positivity)
  rw [signed_K m u hup, neg_add, Real.exp_add]
  calc
    _ = momentFactor (m+1) * (Real.exp (-((m:ℝ)/u)) * (Real.exp (-(2*u))/2)) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hr hden (by positivity)
        ((Real.exp_pos _).le.trans hr)) (momentFactor_pos _).le

-- Restrict the positive Laplace integrand to a unit interval at the square-root scale.
private lemma J_estimate (m : ℕ) (a r : ℝ) (ha : 1/2 ≤ a) (hr : 0 < r) :
    momentFactor (m+1) / 2 * Real.exp (-(2*r+2*a+5) * Real.sqrt (m+1)) ≤
      (-1:ℝ)^m * J (2*m+1) a r := by
  let v : ℝ := Real.sqrt (m+1)
  have hv : 1 ≤ v := by
    dsimp [v]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (le_add_of_nonneg_left (Nat.cast_nonneg m) : (1:ℝ) ≤ m+1)
  have hvm : v^2 = (m:ℝ)+1 := Real.sq_sqrt (by positivity)
  let g : ℝ → ℝ := fun t ↦ (-1:ℝ)^m * (Real.exp (-r*t) * K (2*m+1) (a+t))
  let c := momentFactor (m+1) / 2 * Real.exp (-(2*r+2*a+5)*v)
  have hJ := J_eq (2*m+1) a r (by linarith) hr
  have hgi : IntegrableOn g (Ioi 0) := hJ.2.const_mul _
  have hsub : Ioc v (v+1) ⊆ Ioi (0:ℝ) := by
    intro t ht
    exact (by linarith [ht.1] : 0<t)
  have hin (t : ℝ) (ht : t ∈ Ioc v (v+1)) : c ≤ g t := by
    have hvu : v ≤ a+t := by linarith [ht.1]
    have hu : 1 ≤ a+t := hv.trans hvu
    have hmv : (m:ℝ)/(a+t) ≤ v := by
      apply (div_le_iff₀ (by linarith : 0<a+t)).2
      nlinarith [mul_nonneg (show 0 ≤ v by linarith) (sub_nonneg.mpr hvu)]
    have hvu' : a+t ≤ (a+2)*v := by
      nlinarith [ht.2, mul_nonneg (show 0 ≤ a+1 by linarith) (sub_nonneg.mpr hv)]
    have hrt : r*t ≤ 2*r*v := by
      nlinarith [mul_nonneg hr.le (show 0 ≤ 2*v-t by linarith [ht.2])]
    have he : -(2*r+2*a+5)*v ≤ -r*t - ((m:ℝ)/(a+t)+2*(a+t)) := by
      linarith [hmv,hvu',hrt]
    have hmoment := moment_estimate m hu
    calc
      c ≤ momentFactor (m+1) / 2 * Real.exp (-r*t - ((m:ℝ)/(a+t)+2*(a+t))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by
          exact div_nonneg (momentFactor_pos _).le (by norm_num))
      _ = Real.exp (-r*t) * (momentFactor (m+1) / 2 *
          Real.exp (-((m:ℝ)/(a+t)+2*(a+t)))) := by rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ g t := by
        have hh := mul_le_mul_of_nonneg_left hmoment (Real.exp_pos (-r*t)).le
        simpa only [g, mul_left_comm (Real.exp (-r*t)) ((-1:ℝ)^m)] using hh
  have hgn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] g := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have ht' : 0 < t := ht
    have hat : 0 < a+t := by linarith
    have hbase : 0 ≤ 1 - 1/(2*(a+t)) := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (by positivity : 0 < 2*(a+t))).2
      linarith
    change 0 ≤ g t
    dsimp only [g]
    rw [mul_left_comm, signed_K m (a+t) hat]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg
      (momentFactor_pos _).le (pow_nonneg hbase _)) (by positivity))
  calc
    c = ∫ t in Ioc v (v+1), c := by simp
    _ ≤ ∫ t in Ioc v (v+1), g t :=
      setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
        (hgi.mono_set hsub) measurableSet_Ioc hin
    _ ≤ ∫ t in Ioi 0, g t :=
      integral_mono_measure (Measure.restrict_mono hsub le_rfl) hgn hgi
    _ = _ := by rw [hJ.1, ← integral_const_mul]

private noncomputable def T (n : ℕ) (a : ℝ) : ℝ :=
  ∫ x : ℝ, herm n x * weight a x * Real.tanh x

private lemma T_eq (n : ℕ) (a : ℝ) (ha : 0 < a) :
    T n a = 2 * ∑' j, J n a (q j) ∧ Summable (fun j ↦ J n a (q j)) := by
  let F : ℕ → ℝ → ℝ := fun j x ↦ (x * herm n x * weight a x) / (x^2+q j)
  have hi (j : ℕ) : Integrable (F j) := J_integrand_integrable n a (q j) ha (q_pos j)
  have hs : Summable (fun j ↦ ∫ x, ‖F j x‖) := by
    apply Summable.of_nonneg_of_le (fun j ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) _
      (summable_q_inv.mul_right (∫ x : ℝ, ‖x * herm n x * weight a x‖))
    intro j
    rw [← integral_const_mul]
    apply integral_mono (hi j).norm ((integrable_xH n a ha).norm.const_mul _)
    intro x
    have hq := q_pos j
    have hp : 0 < x^2+q j := by linarith [sq_nonneg x]
    have hh := one_div_le_one_div_of_le hq (show q j ≤ x^2+q j by linarith [sq_nonneg x])
    dsimp [F]
    rw [abs_div, abs_of_pos hp]
    calc
      _ = |x * herm n x * weight a x| * (1/(x^2+q j)) := by ring
      _ ≤ |x * herm n x * weight a x| * (1/q j) :=
        mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ = _ := by ring
  have hF (x : ℝ) : herm n x * weight a x * Real.tanh x = 2 * ∑' j, F j x := by
    have hsum : Summable (fun j : ℕ ↦ x/(x^2+q j)) := by
      apply Summable.of_norm_bounded (summable_q_inv.mul_left |x|)
      intro j
      have hq := q_pos j
      have hp : 0 < x^2+q j := by linarith [sq_nonneg x]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
      have hh := one_div_le_one_div_of_le hq (show q j ≤ x^2+q j by linarith [sq_nonneg x])
      simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hh (abs_nonneg x)
    rw [tanh_series, show (∑' j, F j x) = herm n x * weight a x * ∑' j, x/(x^2+q j) by
      rw [← hsum.tsum_mul_left]
      congr 1
      funext j
      simp only [F]
      ring]
    ring
  constructor
  · unfold T
    simp_rw [hF]
    rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hi hs]
    rfl
  · exact Summable.of_norm_bounded hs (fun j ↦ norm_integral_le_integral_norm (F j))

private lemma T_even (m : ℕ) (a : ℝ) (ha : 1/2 ≤ a) : T (2*m) a = 0 := by
  rw [(T_eq _ _ (by linarith : 0<a)).1]
  have hz (j : ℕ) : J (2*m) a (q j) = 0 := by
    rw [(J_eq _ _ _ (by linarith : 0<a) (q_pos j)).1]
    calc
      _ = ∫ _ : ℝ in Ioi 0, (0:ℝ) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
        change 0<t at ht
        rw [K_even m (a+t) (by linarith), mul_zero]
      _ = 0 := by simp
  simp [hz]

private lemma T_odd (m : ℕ) (a : ℝ) (ha : 1/2 ≤ a) :
    momentFactor (m+1) * Real.exp (-(2*q 0+2*a+5)*Real.sqrt (m+1)) ≤
      (-1:ℝ)^m * T (2*m+1) a := by
  have hT := T_eq (2*m+1) a (show 0<a by linarith)
  have hsum : Summable (fun j ↦ (-1:ℝ)^m * J (2*m+1) a (q j)) := hT.2.mul_left _
  have h0 := hsum.le_tsum 0 (fun j _ ↦ signed_J m a (q j) ha (q_pos j))
  rw [hT.2.tsum_mul_left] at h0
  have hq := J_estimate m a (q 0) ha (q_pos 0)
  rw [hT.1]
  linarith [hq.trans h0]

namespace OMA.S_mo_342097

private lemma coeff_eq (a : ℝ) (n : ℕ) :
    coefficient a n = T n a / (Real.sqrt (n.factorial : ℝ) * Real.sqrt (2*Real.pi)) := by
  simp [coefficient, T, herm, H, weight, Polynomial.eval_map, Polynomial.aeval_def]

private lemma bound (a : ℝ) (ha : 1/2 ≤ a) :
    ∃ c d : ℝ, 0<c ∧ 0<d ∧ (∀ m : ℕ, coefficient a (2*m)=0) ∧
      ∀ m : ℕ, c * Real.exp (-d*Real.sqrt ((2*m+1:ℕ):ℝ)) ≤ |coefficient a (2*m+1)| := by
  refine ⟨1/Real.sqrt (2*Real.pi), 2*q 0+2*a+5, by positivity, ?_, ?_, ?_⟩
  · linarith [q_pos 0]
  · intro m
    rw [coeff_eq, T_even m a ha, zero_div]
  · intro m
    have hpi : 0 < Real.sqrt (2*Real.pi) := by positivity
    have hf : 0 < Real.sqrt ((2*m+1).factorial : ℝ) := by positivity
    have hcoef : 0 < 2*q 0+2*a+5 := by linarith [q_pos 0]
    have hroot : Real.sqrt (m+1) ≤ Real.sqrt ((2*m+1:ℕ):ℝ) := by
      apply Real.sqrt_le_sqrt
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hroot (neg_nonpos.mpr hcoef.le))
    have hh := T_odd m a ha
    rw [coeff_eq, abs_div, abs_of_pos (mul_pos hf hpi), le_div_iff₀ (mul_pos hf hpi)]
    calc
      _ = Real.sqrt ((2*m+1).factorial : ℝ) * Real.exp (-(2*q 0+2*a+5)*Real.sqrt ((2*m+1:ℕ):ℝ)) := by
        field_simp
      _ ≤ momentFactor (m+1) * Real.exp (-(2*q 0+2*a+5)*Real.sqrt (m+1)) :=
        mul_le_mul (sqrt_factorial_le m) he (Real.exp_pos _).le (momentFactor_pos _).le
      _ ≤ (-1:ℝ)^m * T (2*m+1) a := hh
      _ ≤ _ := by
        have habs : |(-1:ℝ)^m| = 1 := by simp [abs_pow]
        simpa [abs_mul, habs] using le_abs_self ((-1:ℝ)^m*T (2*m+1) a)

end OMA.S_mo_342097

open OMA.S_mo_342097 in
theorem OMA.solution : type_of% @OMA.S_mo_342097.main := by
  intro a ha
  obtain ⟨c,d,hc,hd,heven,hodd⟩ := bound a ha
  refine ⟨c,d,hc,hd,heven,hodd,?_⟩
  intro ε hε n
  constructor
  · intro hn
    rcases Nat.even_or_odd n with ⟨m,hm⟩ | h
    · have hn' : n = 2*m := by omega
      rw [hn', heven, abs_zero] at hn
      exact (not_le_of_gt (mul_pos hc (Real.exp_pos _)) hn).elim
    · exact h
  · rintro ⟨m,hm⟩
    have hn : n = 2*m+1 := by omega
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hp : Real.sqrt (n:ℝ) ≤ (n:ℝ) ^ (1/2+ε) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hlower := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr hd.le))) hc.le
    exact hlower.trans (by simpa only [hn] using hodd m)
