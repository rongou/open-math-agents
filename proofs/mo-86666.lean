import OMAStatements.S_mo_86666

-- Crux: there exists a function H : ℝ × ℝ → ℝ, continuous on Ici 0 ×ˢ univ
-- and smooth on Ioi 0 ×ˢ univ, such that (∀ x : ℝ, H (0, x) = 0),
-- (∃ t : ℝ, 0 < t ∧ ∃ x : ℝ, H (t, x) ≠ 0),
-- (∀ t x : ℝ, 0 < t → deriv (fun s => H (s, x)) t =
--   deriv (fun y => deriv (fun z => H (t, z)) y) x),
-- and (∀ t : ℝ, 0 ≤ t → Integrable (fun x : ℝ => H (t, x)) ∧
--   ∃ C : ℝ, ∀ x : ℝ, ‖H (t, x)‖ ≤ C).

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology Interval
open OMA.S_mo_86666

namespace OMA.HeatCounterexample

noncomputable section

private def ray (a : ℝ) : ℂ := 1 + (a : ℂ) * Complex.I

private def kernel (b : ℝ) (m : ℕ) (t x : ℝ) (z : ℂ) : ℂ :=
  z ^ m * Complex.exp ((t : ℂ) * z ^ 4 + (x : ℂ) * z ^ 2 - (b : ℂ) * z ^ 3)

private def rayIntegrand (b : ℝ) (m : ℕ) (a t x r : ℝ) : ℂ :=
  ray a * kernel b m t x ((r : ℂ) * ray a)

private def rayIntegral (b : ℝ) (m : ℕ) (a t x : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), rayIntegrand b m a t x r

private lemma ray_sq_re (a : ℝ) : (ray a ^ 2).re = 1 - a ^ 2 := by
  simp [ray, pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

private lemma ray_cube_re (a : ℝ) : (ray a ^ 3).re = 1 - 3 * a ^ 2 := by
  simp [ray, pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  ring

private lemma ray_fourth_re (a : ℝ) : (ray a ^ 4).re = 1 - 6 * a ^ 2 + a ^ 4 := by
  simp [ray, pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  ring

private lemma kernel_norm_ray (b : ℝ) (m : ℕ) (a t x r : ℝ) (hr : 0 ≤ r) :
    ‖kernel b m t x ((r : ℂ) * ray a)‖ =
      r ^ m * ‖ray a‖ ^ m * Real.exp
        (t * r ^ 4 * (1 - 6 * a ^ 2 + a ^ 4) + x * r ^ 2 * (1 - a ^ 2) -
          b * r ^ 3 * (1 - 3 * a ^ 2)) := by
  simp only [kernel, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    Complex.norm_exp, mul_pow, Complex.add_re, Complex.sub_re, ← mul_assoc,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
    ray_sq_re, ray_cube_re, ray_fourth_re]

private lemma quartic_bound {A B C : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ D : ℝ, ∀ r : ℝ, 0 ≤ r →
      -A * r ^ 4 + B * r ^ 3 + C * r ^ 2 ≤ D - r ^ 2 := by
  let R : ℝ := max 1 ((B + C + 1) / A)
  have hR : 1 ≤ R := le_max_left _ _
  have hD : 0 ≤ B * R ^ 3 + (C + 1) * R ^ 2 := by positivity
  refine ⟨B * R ^ 3 + (C + 1) * R ^ 2, fun r hr => ?_⟩
  by_cases h : r ≤ R
  · have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h 2) (by positivity : 0 ≤ C + 1)
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h 3) hB
    have h₄ : 0 ≤ A * r ^ 4 := by positivity
    linarith
  · have hRr : R ≤ r := le_of_not_ge h
    have h₁ : 1 ≤ r := hR.trans hRr
    have h₂ : r ^ 2 ≤ r ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg r)]
    have h₃ : B + C + 1 ≤ A * r := by
      have hh : (B + C + 1) / A ≤ r := (le_max_right _ _).trans hRr
      linarith [(div_le_iff₀ hA).mp hh]
    have h₄ := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ r ^ 3)
    have h₅ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C + 1)
    nlinarith only [h₄, h₅, hD]

private lemma cubic_bound {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ D : ℝ, ∀ r : ℝ, 0 ≤ r → -A * r ^ 3 + B * r ^ 2 ≤ D - r ^ 2 := by
  let R : ℝ := (B + 1) / A
  have hR : 0 ≤ R := by positivity
  have hD : 0 ≤ (B + 1) * R ^ 2 := by positivity
  refine ⟨(B + 1) * R ^ 2, fun r hr => ?_⟩
  by_cases h : r ≤ R
  · have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h 2) (by positivity : 0 ≤ B + 1)
    have h₃ : 0 ≤ A * r ^ 3 := by positivity
    linarith
  · have h₁ : B + 1 ≤ r * A := (div_le_iff₀ hA).mp (le_of_not_ge h)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg r)
    nlinarith only [h₂, hD]

private lemma integrable_gaussian_power (m : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ m * Real.exp (-r ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (s := (m : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m] : -1 < (m : ℝ))
  simpa only [Real.rpow_natCast, neg_one_mul] using h

private def phase (b a t x r : ℝ) : ℝ :=
  t * r ^ 4 * (1 - 6 * a ^ 2 + a ^ 4) + x * r ^ 2 * (1 - a ^ 2) -
    b * r ^ 3 * (1 - 3 * a ^ 2)

private lemma ray_norm_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3 / 2) :
    ‖ray a‖ ≤ 3 := by
  calc
    ‖ray a‖ ≤ ‖(1 : ℂ)‖ + ‖(a : ℂ) * Complex.I‖ := norm_add_le _ _
    _ ≤ 3 := by simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]; linarith

private lemma phase_bound_pos {T B X : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (hX : 0 ≤ X) :
    ∃ D : ℝ, ∀ {b a t x r : ℝ}, |b| ≤ B → 1 / 2 ≤ a → a ≤ 3 / 2 →
      T ≤ t → |x| ≤ X → 0 ≤ r → phase b a t x r ≤ D - r ^ 2 := by
  obtain ⟨D, hD⟩ := quartic_bound (A := 7 / 16 * T) (B := 8 * B) (C := 3 * X)
    (by positivity) (by positivity) (by positivity)
  refine ⟨D, fun {b a t x r} hb ha ha' ht hx hr => ?_⟩
  have ha₀ : 0 ≤ a := by linarith
  have ha₂ : 1 / 4 ≤ a ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a + 1 / 2 by positivity)]
  have ha₂' : a ^ 2 ≤ 9 / 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 3 / 2 + a by positivity)]
  have h₄ : 1 - 6 * a ^ 2 + a ^ 4 ≤ -(7 / 16) := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha₂)
      (show a ^ 2 - 23 / 4 ≤ 0 by linarith)]
  have h₂ : |1 - a ^ 2| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have h₃ : |1 - 3 * a ^ 2| ≤ 8 := by rw [abs_le]; constructor <;> linarith
  have ht₀ : 0 ≤ t := hT.le.trans ht
  have ht' : -(7 / 16) * t ≤ -(7 / 16) * T := by linarith
  have h₄' := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ t * r ^ 4)
  have ht'' := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ r ^ 4)
  have hx' : x * (1 - a ^ 2) ≤ 3 * X := calc
    _ ≤ |x * (1 - a ^ 2)| := le_abs_self _
    _ ≤ X * 3 := by rw [abs_mul]; exact mul_le_mul hx h₂ (abs_nonneg _) hX
    _ = _ := mul_comm _ _
  have hb' : -(b * (1 - 3 * a ^ 2)) ≤ 8 * B := calc
    _ ≤ |b * (1 - 3 * a ^ 2)| := neg_le_abs _
    _ ≤ B * 8 := by rw [abs_mul]; exact mul_le_mul hb h₃ (abs_nonneg _) hB
    _ = _ := mul_comm _ _
  have hx'' := mul_le_mul_of_nonneg_right hx' (sq_nonneg r)
  have hb'' := mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ r ^ 3)
  unfold phase
  nlinarith only [hD r hr, h₄', ht'', hx'', hb'']

private lemma phase_bound_zero {b X : ℝ} (hb : 0 < b) (hX : 0 ≤ X) :
    ∃ D : ℝ, ∀ {a x r : ℝ}, 0 ≤ a → a ≤ 1 / 2 → |x| ≤ X → 0 ≤ r →
      phase b a 0 x r ≤ D - r ^ 2 := by
  obtain ⟨D, hD⟩ := cubic_bound (A := b / 4) (B := X) (by positivity) hX
  refine ⟨D, fun {a x r} ha ha' hx hr => ?_⟩
  have ha₂ : a ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 1 / 2 + a by positivity)]
  have h₂ : |1 - a ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have h₃ : 1 / 4 ≤ 1 - 3 * a ^ 2 := by linarith
  have hx' : x * (1 - a ^ 2) ≤ X := calc
    _ ≤ |x * (1 - a ^ 2)| := le_abs_self _
    _ ≤ X * 1 := by rw [abs_mul]; exact mul_le_mul hx h₂ (abs_nonneg _) hX
    _ = _ := mul_one _
  have hx'' := mul_le_mul_of_nonneg_right hx' (sq_nonneg r)
  have h₃' := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ b * r ^ 3)
  unfold phase
  nlinarith only [hD r hr, hx'', h₃']

private lemma phase_bound_initial {b X : ℝ} (hb : 0 < b) (hX : 0 ≤ X) :
    ∃ D : ℝ, ∀ {t x r : ℝ}, 0 ≤ t → |x| ≤ X → 0 ≤ r →
      phase b (1 / 2) t x r ≤ D - r ^ 2 := by
  obtain ⟨D, hD⟩ := phase_bound_zero hb hX
  refine ⟨D, fun {t x r} ht hx hr => ?_⟩
  have h := hD (a := 1 / 2) (by norm_num) le_rfl hx hr
  have ht' : 0 ≤ t * r ^ 4 := by positivity
  norm_num [phase] at h ⊢
  nlinarith only [h, ht']

private lemma kernel_bound {b a t x r D : ℝ} (m : ℕ) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (ha' : a ≤ 3 / 2) (hphase : phase b a t x r ≤ D - r ^ 2) :
    ‖kernel b m t x ((r : ℂ) * ray a)‖ ≤
      3 ^ m * Real.exp D * (r ^ m * Real.exp (-r ^ 2)) := by
  rw [kernel_norm_ray b m a t x r hr]
  change r ^ m * ‖ray a‖ ^ m * Real.exp (phase b a t x r) ≤ _
  calc
    _ ≤ r ^ m * 3 ^ m * Real.exp (D - r ^ 2) := by
      gcongr
      exact ray_norm_le ha ha'
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

private lemma rayIntegrand_bound {b a t x r D : ℝ} (m : ℕ) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (ha' : a ≤ 3 / 2) (hphase : phase b a t x r ≤ D - r ^ 2) :
    ‖rayIntegrand b m a t x r‖ ≤
      3 ^ (m + 1) * Real.exp D * (r ^ m * Real.exp (-r ^ 2)) := by
  rw [rayIntegrand, norm_mul]
  calc
    _ ≤ 3 * (3 ^ m * Real.exp D * (r ^ m * Real.exp (-r ^ 2))) :=
      mul_le_mul (ray_norm_le ha ha') (kernel_bound m hr ha ha' hphase) (norm_nonneg _) (by norm_num)
    _ = _ := by rw [pow_succ]; ring

private lemma integrable_ray {b a t x D : ℝ} (m : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 3 / 2)
    (hD : ∀ r : ℝ, 0 ≤ r → phase b a t x r ≤ D - r ^ 2) :
    IntegrableOn (rayIntegrand b m a t x) (Ioi 0) := by
  refine ((integrable_gaussian_power m).const_mul ((3 : ℝ) ^ (m + 1) * Real.exp D)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold rayIntegrand kernel
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact rayIntegrand_bound m hr.le ha ha' (hD r hr.le)

private lemma integrable_ray_pos {b a t x : ℝ} (m : ℕ) (ha : 1 / 2 ≤ a)
    (ha' : a ≤ 3 / 2) (ht : 0 < t) :
    IntegrableOn (rayIntegrand b m a t x) (Ioi 0) := by
  obtain ⟨D, hD⟩ := phase_bound_pos ht (abs_nonneg b) (abs_nonneg x)
  exact integrable_ray m (by linarith) ha' (fun r hr => hD le_rfl ha ha' le_rfl le_rfl hr)

private lemma integrable_ray_initial {b t x : ℝ} (m : ℕ) (hb : 0 < b) (ht : 0 ≤ t) :
    IntegrableOn (rayIntegrand b m (1 / 2) t x) (Ioi 0) := by
  obtain ⟨D, hD⟩ := phase_bound_initial hb (abs_nonneg x)
  exact integrable_ray m (by norm_num) (by norm_num) (fun r hr => hD ht le_rfl hr)

private lemma kernel_holomorphic (b : ℝ) (m : ℕ) (t x : ℝ) :
    Differentiable ℂ (kernel b m t x) := by
  unfold kernel
  fun_prop

private lemma line_integral_eq {f P : ℂ → ℂ} (hf : Continuous f)
    (hP : ∀ z, HasDerivAt P (f z) z)
    (z v : ℂ) (a c : ℝ) :
    (∫ y in a..c, v * f ((y : ℂ) * v + z)) =
      P ((c : ℂ) * v + z) - P ((a : ℂ) * v + z) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y _
    have h : HasDerivAt (fun w : ℂ => w * v + z) v (y : ℂ) := by
      simpa using (((hasDerivAt_id (y : ℂ)).mul_const v).add_const z)
    have h' := ((hP ((y : ℂ) * v + z)).comp (y : ℂ) h).comp_ofReal
    rw [mul_comm v]
    exact h'
  · exact (continuous_const.mul (hf.comp (by fun_prop))).intervalIntegrable _ _

private def verticalIntegral (b : ℝ) (m : ℕ) (t x a c R : ℝ) : ℂ :=
  ∫ y in a * R..c * R, Complex.I * kernel b m t x ((y : ℂ) * Complex.I + (R : ℂ))

private lemma finite_contour (b : ℝ) (m : ℕ) (t x a c R : ℝ) :
    (∫ r in 0..R, rayIntegrand b m c t x r) -
      (∫ r in 0..R, rayIntegrand b m a t x r) = verticalIntegral b m t x a c R := by
  obtain ⟨P, hP⟩ := (kernel_holomorphic b m t x).isExactOn_univ
  have h (z : ℂ) := hP z (mem_univ z)
  have hc := (kernel_holomorphic b m t x).continuous
  have hray (d : ℝ) :
      (∫ r in 0..R, rayIntegrand b m d t x r) = P ((R : ℂ) * ray d) - P 0 := by
    simpa only [rayIntegrand, add_zero, Complex.ofReal_zero, zero_mul] using
      line_integral_eq hc h 0 (ray d) 0 R
  rw [hray, hray, verticalIntegral, line_integral_eq hc h]
  have hEnd (d : ℝ) : (↑(d * R) : ℂ) * Complex.I + (R : ℂ) = (R : ℂ) * ray d := by
    push_cast
    unfold ray
    ring
  simp only [hEnd]
  abel

private lemma vertical_tendsto_zero {b t x a c D : ℝ} (m : ℕ) (ha : 0 ≤ a)
    (hac : a ≤ c) (hc : c ≤ 3 / 2)
    (hD : ∀ {d R : ℝ}, a ≤ d → d ≤ c → 0 ≤ R → phase b d t x R ≤ D - R ^ 2) :
    Tendsto (verticalIntegral b m t x a c) atTop (𝓝 0) := by
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).const_mul
    ((3 : ℝ) ^ m * Real.exp D * (c - a))
  rw [mul_zero] at hlim
  apply squeeze_zero_norm' (f := verticalIntegral b m t x a c) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hR₀ : 0 < R := by linarith
  have hEnds := mul_le_mul_of_nonneg_right hac hR₀.le
  have hC : ‖verticalIntegral b m t x a c R‖ ≤
      (3 : ℝ) ^ m * Real.exp D * (R ^ m * Real.exp (-R ^ 2)) * |c * R - a * R| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le hEnds] at hy
    have had : a ≤ y / R := (le_div_iff₀ hR₀).2 hy.1.le
    have hdc : y / R ≤ c := (div_le_iff₀ hR₀).2 hy.2
    have hz : (y : ℂ) * Complex.I + (R : ℂ) = (R : ℂ) * ray (y / R) := by
      have hyR : R * (y / R) = y := by field_simp
      calc
        _ = (↑(R * (y / R)) : ℂ) * Complex.I + (R : ℂ) := by rw [hyR]
        _ = _ := by rw [Complex.ofReal_mul, ray]; ring
    rw [norm_mul, Complex.norm_I, one_mul, hz]
    exact kernel_bound m hR₀.le (ha.trans had) (hdc.trans hc) (hD had hdc hR₀.le)
  refine hC.trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hEnds)]
  calc
    _ = 3 ^ m * Real.exp D * (c - a) * (R ^ (m + 1) * Real.exp (-R ^ 2)) := by
      rw [pow_succ]
      ring
    _ ≤ _ := by
      have hc' : 0 ≤ c - a := sub_nonneg.mpr hac
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.mpr hR) hR₀.le]

private lemma contour_rotate {b t x a c : ℝ} (m : ℕ) (ht : 0 < t)
    (ha : 1 / 2 ≤ a) (hac : a ≤ c) (hc : c ≤ 3 / 2) :
    rayIntegral b m c t x = rayIntegral b m a t x := by
  have ha' := integrable_ray_pos (b := b) (x := x) m ha (hac.trans hc) ht
  have hc' := integrable_ray_pos (b := b) (x := x) m (ha.trans hac) hc ht
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hc' tendsto_id).sub
    (intervalIntegral_tendsto_integral_Ioi 0 ha' tendsto_id)
  obtain ⟨D, hD⟩ := phase_bound_pos ht (abs_nonneg b) (abs_nonneg x)
  have hzero := vertical_tendsto_zero (b := b) (t := t) (x := x) (D := D) m
    (by linarith : 0 ≤ a) hac hc
    (fun had hdc hR => hD le_rfl (ha.trans had) (hdc.trans hc) le_rfl le_rfl hR)
  have heq : rayIntegral b m c t x - rayIntegral b m a t x = 0 :=
    tendsto_nhds_unique h (hzero.congr fun R => (finite_contour b m t x a c R).symm)
  exact sub_eq_zero.mp heq


private lemma initial_im_zero {b : ℝ} (hb : 0 < b) (m : ℕ) (x : ℝ) :
    (rayIntegral b m (1 / 2) 0 x).im = 0 := by
  obtain ⟨D, hD⟩ := phase_bound_zero hb (abs_nonneg x)
  have h₀ := integrable_ray m (a := 0) (t := 0) (by norm_num) (by norm_num)
    (fun r hr => hD le_rfl (by norm_num) le_rfl hr)
  have h₁ := integrable_ray_initial (x := x) m hb le_rfl
  have hl := (intervalIntegral_tendsto_integral_Ioi 0 h₁ tendsto_id).sub
    (intervalIntegral_tendsto_integral_Ioi 0 h₀ tendsto_id)
  have hzero := vertical_tendsto_zero (b := b) (t := 0) (x := x) (D := D) m
    (show 0 ≤ (0 : ℝ) from le_rfl) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 3 / 2 by norm_num)
    (fun had hdc hR => hD had hdc le_rfl hR)
  have heq : rayIntegral b m (1 / 2) 0 x = rayIntegral b m 0 0 x :=
    sub_eq_zero.mp (tendsto_nhds_unique hl
      (hzero.congr fun R => (finite_contour b m 0 x 0 (1 / 2) R).symm))
  rw [heq]
  change Complex.imCLM (∫ r in Ioi (0 : ℝ), rayIntegrand b m 0 0 x r) = 0
  rw [← Complex.imCLM.integral_comp_comm h₀]
  have hReal (r : ℝ) : rayIntegrand b m 0 0 x r =
      ((r ^ m * Real.exp (x * r ^ 2 - b * r ^ 3) : ℝ) : ℂ) := by
    push_cast
    simp [rayIntegrand, kernel, ray]
  have hIm (r : ℝ) : Complex.imCLM (rayIntegrand b m 0 0 x r) = 0 := by
    rw [hReal]
    rfl
  simp only [hIm, integral_zero]

private lemma continuousWithinAt_rayParam {P : Type*} [PseudoMetricSpace P] {S : Set P}
    {p : P} {b t x : P → ℝ} (hb : ContinuousWithinAt b S p) (ht : ContinuousWithinAt t S p)
    (hx : ContinuousWithinAt x S p) (m : ℕ) {a D : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3 / 2)
    (hD : ∀ᶠ q in 𝓝[S] p, ∀ r : ℝ, 0 ≤ r → phase (b q) a (t q) (x q) r ≤ D - r ^ 2) :
    ContinuousWithinAt (fun q => rayIntegral (b q) m a (t q) (x q)) S p := by
  unfold ContinuousWithinAt rayIntegral
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r : ℝ => 3 ^ (m + 1) * Real.exp D * (r ^ m * Real.exp (-r ^ 2))) ?_ ?_ ?_ ?_
  · apply Eventually.of_forall
    intro q
    apply Continuous.aestronglyMeasurable
    unfold rayIntegrand kernel
    fun_prop
  · filter_upwards [hD] with q hq
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact rayIntegrand_bound m hr.le ha ha' (hq r hr.le)
  · exact (integrable_gaussian_power m).const_mul _
  · apply Eventually.of_forall
    intro r
    change ContinuousWithinAt (fun q => rayIntegrand (b q) m a (t q) (x q) r) S p
    unfold rayIntegrand kernel
    fun_prop

set_option maxHeartbeats 1000000 in
private lemma continuousOn_rayInitial {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => rayIntegral b m (1 / 2) p.1 p.2) (Ici 0 ×ˢ univ) := by
  intro p hp
  obtain ⟨D, hD⟩ := phase_bound_initial hb (show 0 ≤ |p.2| + 1 by positivity)
  apply continuousWithinAt_rayParam (S := Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) (p := p)
    (b := fun _ => b) (t := Prod.fst) (x := Prod.snd) continuousWithinAt_const
    continuous_fst.continuousWithinAt continuous_snd.continuousWithinAt m
    (by norm_num) (by norm_num) (D := D)
  have hX : {q : ℝ × ℝ | |q.2| < |p.2| + 1} ∈ 𝓝 p :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds (by simp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hX] with q hq hqX
  exact fun r hr => hD hq.1 (le_of_lt hqX) hr

private def timeDerivMap : ℂ →L[ℝ] (ℝ × ℝ →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)

private def spaceDerivMap : ℂ →L[ℝ] (ℝ × ℝ →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def rayParameterDeriv (b : ℝ) (m : ℕ) (a : ℝ) (p : ℝ × ℝ) (r : ℝ) :
    ℝ × ℝ →L[ℝ] ℂ :=
  timeDerivMap (rayIntegrand b (m + 4) a p.1 p.2 r) +
    spaceDerivMap (rayIntegrand b (m + 2) a p.1 p.2 r)

private lemma hasFDerivAt_rayIntegrand (b : ℝ) (m : ℕ) (a : ℝ) (p : ℝ × ℝ) (r : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => rayIntegrand b m a q.1 q.2 r)
      (rayParameterDeriv b m a p r) p := by
  let z : ℂ := (r : ℂ) * ray a
  have h₁ := (Complex.ofRealCLM.hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).mul_const (z ^ 4)
  have h₂ := (Complex.ofRealCLM.hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).mul_const (z ^ 2)
  have h := ((h₁.add h₂).sub_const ((b : ℂ) * z ^ 3))
  have hExp := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp p h
  have hFinal := hExp.const_mul (ray a * z ^ m)
  have hfun : (fun q : ℝ × ℝ => (ray a * z ^ m) *
      Complex.exp ((q.1 : ℂ) * z ^ 4 + (q.2 : ℂ) * z ^ 2 - (b : ℂ) * z ^ 3)) =
      (fun q => rayIntegrand b m a q.1 q.2 r) := by
    funext q
    simp only [rayIntegrand, kernel, z, mul_assoc]
  have key {L : ℝ × ℝ →L[ℝ] ℂ} (hFinal' : HasFDerivAt
      (fun q : ℝ × ℝ => (ray a * z ^ m) *
        Complex.exp ((q.1 : ℂ) * z ^ 4 + (q.2 : ℂ) * z ^ 2 - (b : ℂ) * z ^ 3)) L p)
      (hL : L = rayParameterDeriv b m a p r) :
      HasFDerivAt (fun q : ℝ × ℝ => rayIntegrand b m a q.1 q.2 r)
        (rayParameterDeriv b m a p r) p := by
    rw [hfun, hL] at hFinal'
    exact hFinal'
  refine key hFinal ?_
  apply ContinuousLinearMap.ext
  intro q
  simp [rayParameterDeriv, rayIntegrand, kernel, timeDerivMap, spaceDerivMap,
    Complex.real_smul, pow_add, z, Pi.add_apply]
  ring

private lemma continuous_rayParameterDeriv (b : ℝ) (m : ℕ) (a : ℝ) (p : ℝ × ℝ) :
    Continuous (rayParameterDeriv b m a p) := by
  unfold rayParameterDeriv
  apply Continuous.add
  · apply timeDerivMap.continuous.comp
    unfold rayIntegrand kernel
    fun_prop
  · apply spaceDerivMap.continuous.comp
    unfold rayIntegrand kernel
    fun_prop

set_option maxHeartbeats 1000000 in
private lemma hasFDerivAt_rayIntegral (b : ℝ) (m : ℕ) {a : ℝ} (ha : 1 / 2 ≤ a)
    (ha' : a ≤ 3 / 2) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasFDerivAt (fun q : ℝ × ℝ => rayIntegral b m a q.1 q.2)
      (timeDerivMap (rayIntegral b (m + 4) a p.1 p.2) +
        spaceDerivMap (rayIntegral b (m + 2) a p.1 p.2)) p := by
  let S : Set (ℝ × ℝ) := {q | p.1 / 2 ≤ q.1 ∧ |q.2| ≤ |p.2| + 1}
  have hSt : {q : ℝ × ℝ | p.1 / 2 ≤ q.1} ∈ 𝓝 p :=
    continuous_fst.tendsto p (Ici_mem_nhds (by linarith : p.1 / 2 < p.1))
  have hSx : {q : ℝ × ℝ | |q.2| ≤ |p.2| + 1} ∈ 𝓝 p :=
    (continuous_abs.comp continuous_snd).tendsto p
      (Iic_mem_nhds (by linarith : |p.2| < |p.2| + 1))
  have hS : S ∈ 𝓝 p := Filter.inter_mem hSt hSx
  obtain ⟨D, hD⟩ := phase_bound_pos (show 0 < p.1 / 2 by positivity) (abs_nonneg b)
    (show 0 ≤ |p.2| + 1 by positivity)
  let bound (j : ℕ) (r : ℝ) := 3 ^ (j + 1) * Real.exp D * (r ^ j * Real.exp (-r ^ 2))
  have hbound (j : ℕ) : IntegrableOn (bound j) (Ioi 0) :=
    (integrable_gaussian_power j).const_mul _
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (x₀ := p) (s := S)
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun (q : ℝ × ℝ) r => rayIntegrand b m a q.1 q.2 r)
    (F' := rayParameterDeriv b m a)
    (bound := fun r => ‖timeDerivMap‖ * bound (m + 4) r + ‖spaceDerivMap‖ * bound (m + 2) r)
    hS ?_ (integrable_ray_pos m ha ha' hp)
    (continuous_rayParameterDeriv b m a p).aestronglyMeasurable ?_
    (((hbound (m + 4)).const_mul _).add ((hbound (m + 2)).const_mul _))
    (Eventually.of_forall fun r q _ => hasFDerivAt_rayIntegrand b m a q r)
  · have ht := timeDerivMap.integrable_comp (integrable_ray_pos (b := b) (x := p.2) (m + 4) ha ha' hp)
    have hx := spaceDerivMap.integrable_comp (integrable_ray_pos (b := b) (x := p.2) (m + 2) ha ha' hp)
    simp only [rayParameterDeriv, rayIntegral] at h ⊢
    rw [integral_add ht hx, timeDerivMap.integral_comp_comm (integrable_ray_pos (m + 4) ha ha' hp),
      spaceDerivMap.integral_comp_comm (integrable_ray_pos (m + 2) ha ha' hp)] at h
    exact h
  · apply Eventually.of_forall
    intro q
    apply Continuous.aestronglyMeasurable
    unfold rayIntegrand kernel
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr q hq
    have hPhase := hD le_rfl ha ha' hq.1 hq.2 hr.le
    calc
      _ ≤ ‖timeDerivMap (rayIntegrand b (m + 4) a q.1 q.2 r)‖ +
          ‖spaceDerivMap (rayIntegrand b (m + 2) a q.1 q.2 r)‖ := norm_add_le _ _
      _ ≤ ‖timeDerivMap‖ * ‖rayIntegrand b (m + 4) a q.1 q.2 r‖ +
          ‖spaceDerivMap‖ * ‖rayIntegrand b (m + 2) a q.1 q.2 r‖ :=
        add_le_add (timeDerivMap.le_opNorm _) (spaceDerivMap.le_opNorm _)
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (rayIntegrand_bound _ hr.le (by linarith) ha' hPhase)
          (norm_nonneg timeDerivMap))
        (mul_le_mul_of_nonneg_left (rayIntegrand_bound _ hr.le (by linarith) ha' hPhase)
          (norm_nonneg spaceDerivMap))

private lemma nonzero_ray_perturbation :
    ∃ b : ℝ, 0 < b ∧ (rayIntegral b 5 (1 / 2) 1 0).im ≠ 0 := by
  have hbCont : ContinuousAt (fun b : ℝ => rayIntegral b 5 1 1 0) 0 := by
    rw [← continuousWithinAt_univ]
    obtain ⟨D, hD⟩ := phase_bound_pos (T := 1) (B := 1) (X := 0)
      (by norm_num) zero_le_one le_rfl
    apply continuousWithinAt_rayParam (P := ℝ) (S := univ) (p := 0)
      (b := id) (t := fun _ => 1) (x := fun _ => 0)
      continuousWithinAt_id continuousWithinAt_const continuousWithinAt_const 5
      (by norm_num) (by norm_num) (D := D)
    have hb : {b : ℝ | |b| ≤ 1} ∈ 𝓝 (0 : ℝ) :=
      continuous_abs.continuousAt (Iic_mem_nhds (by norm_num))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hb] with b hb r hr
    exact hD hb (by norm_num) (by norm_num) le_rfl (by norm_num) hr
  have hr₄ : ray 1 ^ 4 = -4 := by
    apply Complex.ext <;> norm_num [ray, pow_succ, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im]
  have hr₆ : ray 1 ^ 6 = -8 * Complex.I := by
    apply Complex.ext <;> norm_num [ray, pow_succ, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im]
  let g (r : ℝ) := r ^ 5 * Real.exp (-4 * r ^ 4)
  have hIm (r : ℝ) : Complex.imCLM (rayIntegrand 0 5 1 1 0 r) = -8 * g r := by
    have hpow : ray 1 * ((r : ℂ) * ray 1) ^ 5 = (-8 * Complex.I) * (r : ℂ) ^ 5 := by
      rw [mul_pow]
      calc
        _ = (ray 1 * ray 1 ^ 5) * (r : ℂ) ^ 5 := by ring
        _ = _ := by rw [← pow_succ' (ray 1) 5, hr₆]
    have hexp : Complex.exp (((r : ℂ) * ray 1) ^ 4) =
        (Real.exp (-4 * r ^ 4) : ℂ) := by
      rw [mul_pow, hr₄]
      push_cast
      congr 1
      ring
    have hInt : rayIntegrand 0 5 1 1 0 r = (-8 * Complex.I) * (g r : ℂ) := by
      simp only [rayIntegrand, kernel, Complex.ofReal_one, Complex.ofReal_zero, one_mul,
        zero_mul, add_zero, sub_zero, ← mul_assoc, hpow, hexp]
      dsimp [g]
      push_cast
      ring
    rw [hInt]
    norm_num [Complex.mul_im]
  have hgInt : IntegrableOn g (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := ((4 : ℕ) : ℝ)) (s := ((5 : ℕ) : ℝ))
      (b := (4 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simpa only [g, Real.rpow_natCast] using h
  have hgPos : 0 < ∫ r in Ioi 0, g r := by
    refine (integral_pos_iff_support_of_nonneg_ae ?_ hgInt).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact show 0 ≤ g r from mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support g := by
        intro r hr
        exact ne_of_gt (mul_pos (pow_pos hr _) (Real.exp_pos _))
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      simp [Measure.restrict_apply, measurableSet_Ioi]
  have hNeg : (rayIntegral 0 5 1 1 0).im < 0 := by
    change Complex.imCLM (∫ r in Ioi (0 : ℝ), rayIntegrand 0 5 1 1 0 r) < 0
    rw [← Complex.imCLM.integral_comp_comm
      (integrable_ray_pos (b := 0) (x := 0) 5 (by norm_num) (by norm_num) zero_lt_one)]
    simp only [hIm, integral_const_mul]
    linarith
  have hNear : ∀ᶠ b : ℝ in 𝓝 0, (rayIntegral b 5 1 1 0).im < 0 :=
    (Complex.continuous_im.continuousAt.comp hbCont) (Iio_mem_nhds hNeg)
  obtain ⟨b, hb, hbn⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually hNear).exists
  refine ⟨b, hb, ?_⟩
  rw [← contour_rotate (b := b) (t := 1) (x := 0) (a := 1 / 2) (c := 1)
    5 zero_lt_one le_rfl (by norm_num) (by norm_num)]
  exact ne_of_lt hbn

private lemma contDiffOn_rayIntegral (b : ℝ) {a : ℝ} (ha : 1 / 2 ≤ a) (ha' : a ≤ 3 / 2)
    (m : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => rayIntegral b m a p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have hOpen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  rw [contDiffOn_infty]
  intro n
  induction n generalizing m with
  | zero =>
      apply contDiffOn_zero.mpr
      intro p hp
      exact (hasFDerivAt_rayIntegral b m ha ha' p hp.1).continuousAt.continuousWithinAt
  | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hOpen]
      refine ⟨fun p hp => (hasFDerivAt_rayIntegral b m ha ha' p hp.1).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have h := (timeDerivMap.contDiff.comp_contDiffOn (ih (m + 4))).add
        (spaceDerivMap.contDiff.comp_contDiffOn (ih (m + 2)))
      exact h.congr fun p hp => (hasFDerivAt_rayIntegral b m ha ha' p hp.1).fderiv

private def heatProfile (b : ℝ) (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  (rayIntegral b m (1 / 2) p.1 p.2).im

private lemma hasDerivAt_heatProfile_time (b : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s : ℝ => heatProfile b m (s, x)) (heatProfile b (m + 4) (t, x)) t := by
  have h := hasFDerivAt_rayIntegral b m (a := 1 / 2) le_rfl (by norm_num) (t, x) ht
  have h' := h.comp_hasDerivAt t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasDerivAt
  have h'' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h'
  simpa [Function.comp_def, timeDerivMap, spaceDerivMap, heatProfile] using h''

private lemma hasDerivAt_heatProfile_space (b : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => heatProfile b m (t, y)) (heatProfile b (m + 2) (t, x)) x := by
  have h := hasFDerivAt_rayIntegral b m (a := 1 / 2) le_rfl (by norm_num) (t, x) ht
  have h' := h.comp_hasDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).hasDerivAt
  have h'' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h'
  simpa [Function.comp_def, timeDerivMap, spaceDerivMap, heatProfile] using h''

private lemma gaussian_slice_weight (x r : ℝ) (hr : 0 ≤ r) :
    (r ^ 5 * Real.exp (-(|x| * r ^ 2 / 2))) * (1 + x ^ 2) ≤ r ^ 5 + 16 * r := by
  let y : ℝ := |x| * r ^ 2 / 2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy₂ : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have hyExp : y ^ 2 ≤ 4 * Real.exp y := calc
    _ = 4 * (y / 2) ^ 2 := by ring
    _ ≤ 4 * (Real.exp (y / 2)) ^ 2 := by gcongr
    _ = _ := by rw [pow_two, ← Real.exp_add, add_halves]
  have hySq : y ^ 2 = x ^ 2 * r ^ 4 / 4 := by
    dsimp [y]
    rw [div_pow, mul_pow, sq_abs]
    ring
  have hBound := mul_le_mul_of_nonneg_right hyExp (Real.exp_pos (-y)).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hBound
  have hWeighted : x ^ 2 * r ^ 4 * Real.exp (-y) ≤ 16 := by
    rw [hySq] at hBound
    linarith only [hBound]
  change r ^ 5 * Real.exp (-y) * (1 + x ^ 2) ≤ _
  calc
    _ = r ^ 5 * Real.exp (-y) + r * (x ^ 2 * r ^ 4 * Real.exp (-y)) := by ring
    _ ≤ r ^ 5 * 1 + r * 16 := add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)) (by positivity))
      (mul_le_mul_of_nonneg_left hWeighted hr)
    _ = _ := by ring

private lemma rayIntegrand_decay {b t x r a D : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (ha' : a ≤ 3 / 2)
    (hD : phase b a t 0 r ≤ D - r ^ 2) (hx : x * (1 - a ^ 2) ≤ -|x| / 2) :
    ‖rayIntegrand b 5 a t x r‖ ≤
      ((1 + x ^ 2)⁻¹) * (3 ^ 6 * Real.exp D * ((r ^ 5 + 16 * r) * Real.exp (-r ^ 2))) := by
  have hnorm : ‖rayIntegrand b 5 a t x r‖ =
      ‖rayIntegrand b 5 a t 0 r‖ * Real.exp (x * (1 - a ^ 2) * r ^ 2) := by
    simp only [rayIntegrand, norm_mul, kernel_norm_ray b 5 a t x r hr,
      kernel_norm_ray b 5 a t 0 r hr]
    rw [← mul_assoc, ← mul_assoc]
    have he : t * r ^ 4 * (1 - 6 * a ^ 2 + a ^ 4) + x * r ^ 2 * (1 - a ^ 2) -
        b * r ^ 3 * (1 - 3 * a ^ 2) =
        (t * r ^ 4 * (1 - 6 * a ^ 2 + a ^ 4) + 0 * r ^ 2 * (1 - a ^ 2) -
          b * r ^ 3 * (1 - 3 * a ^ 2)) + (x * (1 - a ^ 2) * r ^ 2) := by ring
    rw [he, Real.exp_add]
    ring
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 1 + x ^ 2), hnorm]
  have hExp : Real.exp (x * (1 - a ^ 2) * r ^ 2) ≤ Real.exp (-(|x| * r ^ 2 / 2)) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg r)]
  calc
    _ ≤ (3 ^ 6 * Real.exp D * (r ^ 5 * Real.exp (-r ^ 2))) *
        Real.exp (-(|x| * r ^ 2 / 2)) * (1 + x ^ 2) := by
      gcongr
      exact rayIntegrand_bound 5 hr ha ha' hD
    _ = (3 ^ 6 * Real.exp D * Real.exp (-r ^ 2)) *
        ((r ^ 5 * Real.exp (-(|x| * r ^ 2 / 2))) * (1 + x ^ 2)) := by ring
    _ ≤ (3 ^ 6 * Real.exp D * Real.exp (-r ^ 2)) * (r ^ 5 + 16 * r) := by
      gcongr
      exact gaussian_slice_weight x r hr
    _ = _ := by ring

private lemma rayIntegral_decay (b : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖rayIntegral b 5 (1 / 2) t x‖ ≤ C * (1 + x ^ 2)⁻¹ := by
  obtain ⟨D, hD⟩ := phase_bound_pos ht (abs_nonneg b) (X := 0) le_rfl
  let G (r : ℝ) := 3 ^ 6 * Real.exp D * ((r ^ 5 + 16 * r) * Real.exp (-r ^ 2))
  have hG : IntegrableOn G (Ioi 0) := by
    have h := ((integrable_gaussian_power 5).add ((integrable_gaussian_power 1).const_mul 16)).const_mul
      ((3 : ℝ) ^ 6 * Real.exp D)
    have hEq : G = fun r => 3 ^ 6 * Real.exp D *
        (r ^ 5 * Real.exp (-r ^ 2) + 16 * (r ^ 1 * Real.exp (-r ^ 2))) := by
      funext r
      simp only [G, pow_one]
      ring
    rw [hEq]
    exact h
  refine ⟨∫ r in Ioi 0, G r, integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 ≤ r := hr.le
    dsimp [G]
    positivity), ?_⟩
  intro x
  let a : ℝ := if 0 ≤ x then 3 / 2 else 1 / 2
  have ha : 1 / 2 ≤ a := by dsimp [a]; split <;> norm_num
  have ha' : a ≤ 3 / 2 := by dsimp [a]; split <;> norm_num
  have hx : x * (1 - a ^ 2) ≤ -|x| / 2 := by
    dsimp [a]
    split
    · rename_i hx
      rw [abs_of_nonneg hx]
      norm_num
      linarith
    · rename_i hx
      have hx' : x ≤ 0 := le_of_not_ge hx
      rw [abs_of_nonpos hx']
      norm_num
      linarith
  rw [← contour_rotate (b := b) (x := x) 5 ht le_rfl ha ha']
  have hJ := integrable_ray_pos (b := b) (x := x) 5 ha ha' ht
  have hNorm : ‖rayIntegral b 5 a t x‖ ≤ ∫ r in Ioi 0, (1 + x ^ 2)⁻¹ * G r := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hJ.norm
      (hG.const_mul _) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact rayIntegrand_decay hr.le (by linarith) ha' (hD le_rfl ha ha' le_rfl (by simp) hr.le) hx
  rw [integral_const_mul, mul_comm] at hNorm
  exact hNorm

private theorem flat_heat_profile :
    ∃ H : ℝ × ℝ → ℝ,
      ContinuousOn H (Ici 0 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ H (Ioi 0 ×ˢ univ) ∧
      (∀ x : ℝ, H (0, x) = 0) ∧
      (∃ t : ℝ, 0 < t ∧ ∃ x : ℝ, H (t, x) ≠ 0) ∧
      (∀ t x : ℝ, 0 < t → deriv (fun s => H (s, x)) t =
        deriv (fun y => deriv (fun z => H (t, z)) y) x) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (fun x : ℝ => H (t, x)) ∧
        ∃ C : ℝ, ∀ x : ℝ, ‖H (t, x)‖ ≤ C) := by
  obtain ⟨b, hb, hNonzero⟩ := nonzero_ray_perturbation
  refine ⟨heatProfile b 5, ?_, ?_, initial_im_zero hb 5, ⟨1, zero_lt_one, 0, hNonzero⟩, ?_, ?_⟩
  · exact Complex.continuous_im.comp_continuousOn (continuousOn_rayInitial hb 5)
  · exact Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_rayIntegral b le_rfl (by norm_num) 5)
  · intro t x ht
    rw [(hasDerivAt_heatProfile_time b 5 ht x).deriv]
    have hx : (fun y => deriv (fun z => heatProfile b 5 (t, z)) y) =
        (fun y => heatProfile b 7 (t, y)) := by
      funext y
      exact (hasDerivAt_heatProfile_space b 5 ht y).deriv
    rw [hx, (hasDerivAt_heatProfile_space b 7 ht x).deriv]
  · intro t ht
    rcases lt_or_eq_of_le ht with ht | rfl
    · obtain ⟨C, hC, hBound⟩ := rayIntegral_decay b ht
      have hNorm (x : ℝ) : ‖heatProfile b 5 (t, x)‖ ≤ C * (1 + x ^ 2)⁻¹ :=
        (Complex.abs_im_le_norm _).trans (hBound x)
      have hCont : Continuous (fun x => heatProfile b 5 (t, x)) :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatProfile_space b 5 ht x).continuousAt
      refine ⟨(integrable_inv_one_add_sq.const_mul C).mono' hCont.aestronglyMeasurable
        (Eventually.of_forall hNorm), C, fun x => (hNorm x).trans ?_⟩
      calc
        _ ≤ C * 1 := by
          gcongr
          exact (inv_le_one₀ (by positivity : 0 < 1 + x ^ 2)).2 (by linarith [sq_nonneg x])
        _ = C := mul_one _
    · simp only [heatProfile, initial_im_zero hb 5, norm_zero]
      exact ⟨integrable_zero _ _ _, 0, fun _ => le_rfl⟩

end

end OMA.HeatCounterexample

namespace LiftedHeat
noncomputable section

universe u v w
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
abbrev X := Model 1
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
abbrev I := SmoothModel 1
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
abbrev B := ULift.{u} X
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
local instance : ChartedSpace (Model 1) (Model 1) := chartedSpaceSelf _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def baseHomeo : B ≃ₜ X := Homeomorph.ulift
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def baseChart : OpenPartialHomeomorph B X := baseHomeo.toOpenPartialHomeomorph

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
local instance : ChartedSpace X B := baseChart.singletonChartedSpace rfl
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
local instance : IsManifold I ω B := baseChart.isManifold_singleton rfl
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
local instance : SecondCountableTopology B :=
  baseHomeo.isEmbedding.secondCountableTopology
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
abbrev T := Tangent 1 B.{u}

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma baseChart_eq (x : B) : chartAt X x = baseChart :=
  baseChart.singletonChartedSpace_chartAt_eq rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma baseExt (x : B) : extChartAt I x = baseHomeo.toEquiv.toPartialEquiv := by
  rw [extChartAt, baseChart_eq]
  simp [baseChart, mfld_simps] <;> rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma baseChart_source (x : B) : (chartAt X x).source = univ := by
  rw [baseChart_eq]
  rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma baseExt_source (x : B) : (extChartAt I x).source = univ := by rw [baseExt]; rfl
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma baseExt_target (x : B) : (extChartAt I x).target = univ := by rw [baseExt]; rfl
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma baseExt_apply (x y : B) : extChartAt I x y = y.down := by rw [baseExt]; rfl
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma baseExt_symm_apply (x : B) (y : X) : (extChartAt I x).symm y = ULift.up y := by
  rw [baseExt]; rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma smooth_down {k : ℕ∞ω} : ContMDiff I I k (ULift.down : B → X) := by
  intro x
  exact contMDiffAt_extChartAt (I := I) (n := k) (x := x)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma smooth_up {k : ℕ∞ω} : ContMDiff I I k (ULift.up : X → B) := by
  intro x
  have h := contMDiffOn_extChartAt_symm (I := I) (n := k) (ULift.up x : B)
  rw [baseExt_target] at h
  exact contMDiffOn_univ.mp h x

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma deriv_down (x : B.{u}) :
    (mfderiv I I (ULift.down : B.{u} → X) x : X →L[ℝ] X) = (1 : X →L[ℝ] X) := by
  have hd : MDifferentiableAt I I (ULift.down : B.{u} → X) x :=
    smooth_down.mdifferentiableAt (by simp : (1 : ℕ∞ω) ≠ 0)
  unfold mfderiv
  erw [if_pos hd, I.range_eq_univ]
  change fderivWithin ℝ id univ x.down = _
  exact fderivWithin_id uniqueDiffWithinAt_univ

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma deriv_up (x : X) :
    (mfderiv I I (ULift.up : X → B.{u}) x : X →L[ℝ] X) = (1 : X →L[ℝ] X) := by
  have hd : MDifferentiableAt I I (ULift.up : X → B.{u}) x :=
    smooth_up.mdifferentiableAt (by simp : (1 : ℕ∞ω) ≠ 0)
  unfold mfderiv
  erw [if_pos hd, I.range_eq_univ]
  change fderivWithin ℝ id univ x = _
  exact fderivWithin_id uniqueDiffWithinAt_univ

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma tangentCoord (x y z : B) :
    tangentCoordChange I x y z = (1 : X →L[ℝ] X) := by
  rw [tangentCoordChange_def, I.range_eq_univ]
  change fderivWithin ℝ id univ z.down = _
  exact fderivWithin_id uniqueDiffWithinAt_univ

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma tangentTriv (x : B.{u}) (z : TotalSpace X T.{u}) :
    trivializationAt X T.{u} x z = (z.1, (z.2 : X)) := by
  have h := congrArg (fun L : X →L[ℝ] X => L (z.2 : X)) (tangentCoord z.1 x z.1)
  exact Prod.ext rfl h

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma tangentBase (x : B) : (trivializationAt X T x).baseSet = univ := by
  rw [TangentBundle.trivializationAt_baseSet, baseChart_source]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma tangentLin (x y : B) :
    (trivializationAt X T x).continuousLinearMapAt ℝ y = (1 : X →L[ℝ] X) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core]
  · exact tangentCoord y x y
  · rw [baseChart_source]; exact mem_univ _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma tangentSymm (x y : B) :
    (trivializationAt X T x).symmL ℝ y = (1 : X →L[ℝ] X) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core]
  · exact tangentCoord x y y
  · rw [baseChart_source]; exact mem_univ _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def metric : ContMDiffRiemannianMetric I ω X (T : B → Type) where
  inner _ := innerSL ℝ (E := X)
  symm _ a b := real_inner_comm ((id : X → X) b) ((id : X → X) a)
  pos _ v hv := by
    change 0 < inner ℝ ((id : X → X) v) ((id : X → X) v)
    exact real_inner_self_pos.mpr (show (id : X → X) v ≠ 0 from hv)
  isVonNBounded _ := (riemannianMetricVectorSpace X).isVonNBounded 0
  contMDiff x := by
    erw [contMDiffAt_section]
    have h (y : B) :
        ((trivializationAt (X →L[ℝ] X →L[ℝ] ℝ) (fun b : B => T b →L[ℝ] T b →L[ℝ] ℝ) x)
          (TotalSpace.mk' (X →L[ℝ] X →L[ℝ] ℝ) y (innerSL ℝ (E := X)))).2 =
          innerSL ℝ (E := X) := by
      ext a b
      simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, tangentLin, tangentSymm,
        tangentBase, ContinuousLinearMap.one_def, Trivialization.linearMapAt_apply,
        hom_trivializationAt_baseSet, baseChart, baseHomeo] <;> rfl
    simp_rw [h]
    exact contMDiffAt_const

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
local instance : RiemannianBundle (T : B → Type) := ⟨metric.toRiemannianMetric⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma tangentNorm (x : B) (v : T x) : ‖v‖ = ‖(id : X → X) v‖ := by
  rw [norm_eq_sqrt_real_inner v, norm_eq_sqrt_real_inner ((id : X → X) v)]
  rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma tangentInner (x : B) (v w : T x) : inner ℝ v w =
    inner ℝ ((id : X → X) v) ((id : X → X) w) := rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma tangentEnorm (x : B) (v : T x) : ‖v‖ₑ = ‖(id : X → X) v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, tangentNorm]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
local instance : IsRiemannianManifold I B := by
  constructor
  intro x y
  have hDown (γ : Path x y) (hγ : ContMDiff (𝓡∂ 1) I 1 γ) (t : unitInterval) :
      (mfderiv (𝓡∂ 1) I (γ.map baseHomeo.continuous) t : X →L[ℝ] X) =
        (mfderiv (𝓡∂ 1) I γ t : X →L[ℝ] X) := by
    rw [Path.map_coe]
    change (mfderiv (𝓡∂ 1) I (ULift.down ∘ ⇑γ) t : X →L[ℝ] X) = _
    have h := mfderiv_comp t ((smooth_down (k := 1)).mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp))
    rw [deriv_down] at h
    exact h.trans (by rfl)
  change edist x.down y.down = riemannianEDist I x y
  rw [IsRiemannianManifold.out (I := I) x.down y.down]
  apply le_antisymm
  · conv_rhs => rw [riemannianEDist]
    refine le_iInf fun γ => le_iInf fun hγ => ?_
    let δ := γ.map baseHomeo.continuous
    have hδ : ContMDiff (𝓡∂ 1) I 1 δ := smooth_down.comp hγ
    have h : riemannianEDist I x.down y.down ≤ ∫⁻ t, ‖mfderiv (𝓡∂ 1) I δ t 1‖ₑ := by
      rw [riemannianEDist]
      exact (iInf_le _ δ).trans (iInf_le _ hδ)
    refine h.trans_eq (lintegral_congr fun t => ?_)
    rw [enorm_tangentSpace_vectorSpace (x := δ t), tangentEnorm (γ t)]
    let d : TangentSpace (𝓡∂ 1) t := 1
    exact congrArg (fun L : X →L[ℝ] X => ‖L d‖ₑ) (hDown γ hγ t)
  · conv_rhs => rw [riemannianEDist]
    refine le_iInf fun γ => le_iInf fun hγ => ?_
    let δ : Path x y := γ.map baseHomeo.symm.continuous
    have hδ : ContMDiff (𝓡∂ 1) I 1 δ := smooth_up.comp hγ
    have h : riemannianEDist I x y ≤ ∫⁻ t, ‖mfderiv (𝓡∂ 1) I δ t 1‖ₑ := by
      rw [riemannianEDist]
      exact (iInf_le _ δ).trans (iInf_le _ hδ)
    refine h.trans_eq (lintegral_congr fun t => ?_)
    have hEq : (mfderiv (𝓡∂ 1) I δ t : X →L[ℝ] X) = mfderiv (𝓡∂ 1) I γ t := by
      change (mfderiv (𝓡∂ 1) I (ULift.up ∘ ⇑γ) t : X →L[ℝ] X) = _
      have h := mfderiv_comp t ((smooth_up (k := 1)).mdifferentiableAt (by simp))
        (hγ.mdifferentiableAt (by simp))
      rw [deriv_up] at h
      exact h.trans (by rfl)
    rw [tangentEnorm, enorm_tangentSpace_vectorSpace, hEq]
    rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def baseMeasure : Measure B := Measure.map (ULift.up : X → B) volume

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma baseMeasure_preserving : MeasurePreserving (ULift.down : B → X) baseMeasure volume := by
  refine ⟨baseHomeo.continuous.measurable, ?_⟩
  change Measure.map (baseHomeo : B → X) (Measure.map (baseHomeo.symm : X → B) volume) = volume
  rw [Measure.map_map baseHomeo.continuous.measurable baseHomeo.symm.continuous.measurable]
  exact Measure.map_id

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma baseVolume : IsRiemannianVolume (n := 1) (baseMeasure : Measure B) := by
  intro a
  change Measure.map (extChartAt I a) (baseMeasure.restrict (extChartAt I a).source) =
    (volume.restrict (extChartAt I a).target).withDensity (volumeDensity a)
  have h : volumeDensity (n := 1) a = 1 := by
    funext y
    unfold volumeDensity
    change ENNReal.ofReal (Real.sqrt (Matrix.det (fun i j =>
      inner ℝ (mfderiv I I (ULift.up : X → B) y (EuclideanSpace.basisFun (Fin 1) ℝ i))
        (mfderiv I I (ULift.up : X → B) y (EuclideanSpace.basisFun (Fin 1) ℝ j)) :
      Matrix (Fin 1) (Fin 1) ℝ))) = 1
    erw [Matrix.det_fin_one]
    change ENNReal.ofReal (Real.sqrt (inner ℝ
      (mfderiv I I (ULift.up : X → B) y (EuclideanSpace.basisFun (Fin 1) ℝ 0))
      (mfderiv I I (ULift.up : X → B) y (EuclideanSpace.basisFun (Fin 1) ℝ 0)))) = 1
    rw [tangentInner]
    let a₀ := EuclideanSpace.basisFun (Fin 1) ℝ 0
    change ENNReal.ofReal (Real.sqrt (inner ℝ
      ((show X →L[ℝ] X from mfderiv I I (ULift.up : X → B) y) a₀)
      ((show X →L[ℝ] X from mfderiv I I (ULift.up : X → B) y) a₀))) = 1
    rw [deriv_up]
    change ENNReal.ofReal (Real.sqrt (inner ℝ a₀ a₀)) = 1
    rw [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow,
      Real.sqrt_one, ENNReal.ofReal_one]
  simp only [baseExt_source, baseExt_target, Measure.restrict_univ, h, withDensity_one,
    baseExt_apply]
  exact baseMeasure_preserving.map_eq


set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
abbrev F := ULift.{v} ℝ
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
abbrev V := ULift.{w} ℝ
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
abbrev Line (B : Type u) := fun _ : B => V.{w}

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
local instance liftInner {k : Type*} [RCLike k] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace k W] :
    InnerProductSpace k (ULift W) where
  inner x y := inner k x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y r := InnerProductSpace.smul_left x.down y.down r

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def fiberDown : V.{w} ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def modelDown : F.{v} ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
local instance : FiniteDimensional ℝ F.{v} :=
  modelDown.symm.toLinearEquiv.finiteDimensional

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def changeFiber : V.{w} ≃L[ℝ] F.{v} := fiberDown.trans modelDown.symm

section Bundle
variable {B : Type u} [TopologicalSpace B]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def lineEquiv : TotalSpace F.{v} (Line.{u,w} B) ≃ B × F.{v} where
  toFun z := (z.1, changeFiber.{v,w} z.2)
  invFun z := ⟨z.1, changeFiber.{v,w}.symm z.2⟩
  left_inv := by rintro ⟨b, z⟩; simp
  right_inv := by rintro ⟨b, z⟩; simp

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def linePretriv : Pretrivialization F.{v} (π F.{v} (Line.{u,w} B)) where
  toPartialEquiv := lineEquiv.toPartialEquiv
  baseSet := univ
  open_baseSet := isOpen_univ
  open_target := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun := fun _ _ => rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def linePrebundle : VectorPrebundle ℝ F.{v} (Line.{u,w} B) where
  pretrivializationAtlas := {linePretriv}
  pretrivializationAt _ := linePretriv
  pretrivialization_linear' := by
    rintro e (rfl : e = linePretriv)
    refine ⟨fun b hb => ⟨fun x y => ?_, fun a x => ?_⟩⟩
    · exact map_add changeFiber.{v,w} x y
    · exact map_smul changeFiber.{v,w} a x
  mem_base_pretrivializationAt _ := mem_univ _
  pretrivialization_mem_atlas _ := mem_singleton _
  exists_coordChange := by
    rintro e (rfl : e = linePretriv) e' (rfl : e' = linePretriv)
    refine ⟨fun _ => 1, continuousOn_const, fun b hb z => ?_⟩
    rw [linePretriv.mk_symm hb.1]
    change z = changeFiber.{v,w} (changeFiber.{v,w}.symm z)
    exact (changeFiber.{v,w}.apply_symm_apply z).symm
  totalSpaceMk_isInducing b :=
    (isInducing_prodMkRight b).comp changeFiber.{v,w}.toHomeomorph.isEmbedding.isInducing

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
instance : TopologicalSpace (TotalSpace F.{v} (Line.{u,w} B)) := linePrebundle.totalSpaceTopology
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
instance : FiberBundle F.{v} (Line.{u,w} B) := linePrebundle.toFiberBundle
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
instance : VectorBundle ℝ F.{v} (Line.{u,w} B) := linePrebundle.toVectorBundle

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma lineTriv (x y : B) (z : Line.{u,w} B y) :
    (trivializationAt F.{v} (Line.{u,w} B) x (TotalSpace.mk' F.{v} y z)).2 = changeFiber.{v,w} z := rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma lineBase (x : B) : (trivializationAt F.{v} (Line.{u,w} B) x).baseSet = univ := rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma lineAtlas (e : Trivialization F.{v} (π F.{v} (Line.{u,w} B))) [h : MemTrivializationAtlas e] (x : B) :
    e = trivializationAt F.{v} (Line.{u,w} B) x := by
  obtain ⟨p, hp, rfl⟩ := h.out
  have he : p = linePretriv := hp
  subst p
  rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ChartedSpace X B]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
instance (k : ℕ∞ω) : ContMDiffVectorBundle k F.{v} (Line.{u,w} B) 𝓘(ℝ, X) := by
  constructor
  intro e e' he he'
  by_cases hn : Nonempty B
  · let x := Classical.choice hn
    obtain rfl := lineAtlas e x
    obtain rfl := lineAtlas e' x
    have h (b : B) : ((trivializationAt F.{v} (Line.{u,w} B) x).coordChangeL ℝ
        (trivializationAt F.{v} (Line.{u,w} B) x) b : F.{v} →L[ℝ] F.{v}) = 1 := by
      have hb : b ∈ (trivializationAt F.{v} (Line.{u,w} B) x).baseSet := by
        rw [lineBase]; exact mem_univ _
      apply ContinuousLinearMap.ext
      intro z
      change (trivializationAt F.{v} (Line.{u,w} B) x).coordChangeL ℝ
          (trivializationAt F.{v} (Line.{u,w} B) x) b z = z
      rw [Trivialization.coordChangeL_apply _ _ ⟨hb, hb⟩, Trivialization.apply_mk_symm _ hb]
    simp_rw [h]
    exact contMDiffOn_const
  · intro b hb
    exact (hn ⟨b⟩).elim

end Bundle


section ConstantCoordinates
variable {G : Type v} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : B.{u} → Type w} [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
structure ConstantCoordinates where
  coord (x : B.{u}) : W x ≃L[ℝ] G
  triv (x y : B.{u}) (v : W y) :
    (trivializationAt G W x (TotalSpace.mk' G y v)).2 = coord y v
  base (x : B.{u}) : (trivializationAt G W x).baseSet = univ

variable (C : ConstantCoordinates (G := G) (W := W))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma coordLin (x y : B.{u}) :
    (trivializationAt G W x).continuousLinearMapAt ℝ y = C.coord y := by
  ext v
  rw [Trivialization.continuousLinearMapAt_apply_of_mem]
  · exact C.triv x y v
  · rw [C.base]; exact mem_univ _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma coordSymm (x y : B.{u}) :
    (trivializationAt G W x).symmL ℝ y = (C.coord y).symm := by
  have hy : y ∈ (trivializationAt G W x).baseSet := by rw [C.base]; exact mem_univ _
  ext z
  apply (C.coord y).injective
  change (C.coord y) ((trivializationAt G W x).symmL ℝ y z) =
    (C.coord y) ((C.coord y).symm z)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [← C.triv x y, Trivialization.symmL_apply _ hy, Trivialization.apply_mk_symm _ hy]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma coordExtend {x : B.{u}} (v : W x) (y : B.{u}) :
    C.coord y (FiberBundle.extend G v y) = C.coord x v := by
  have hy : y ∈ (trivializationAt G W x).baseSet := by rw [C.base]; exact mem_univ _
  rw [FiberBundle.extend, C.triv, ← Trivialization.symmL_apply (R := ℝ) _ hy, coordSymm]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma sectionDifferentiable {s : (x : B.{u}) → W x} {x : B.{u}}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, G)) (fun y => TotalSpace.mk' G y (s y)) x) :
    DifferentiableAt ℝ (fun y : X => C.coord (ULift.up y) (s (ULift.up y))) x.down := by
  rw [mdifferentiableAt_section] at hs
  simp_rw [C.triv] at hs
  exact mdifferentiableAt_iff_differentiableAt.mp
    (hs.comp x.down (smooth_up.mdifferentiableAt (by simp : (1 : ℕ∞ω) ≠ 0)))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma scalarDeriv {g : B.{u} → ℝ} {x : B.{u}} (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) :
    (mfderiv I 𝓘(ℝ, ℝ) g x : X →L[ℝ] ℝ) = fderiv ℝ (g ∘ ULift.up) x.down := by
  have h := mfderiv_comp x.down hg
    (smooth_up.mdifferentiableAt (by simp : (1 : ℕ∞ω) ≠ 0))
  change (mfderiv I 𝓘(ℝ, ℝ) (g ∘ ULift.up) x.down : X →L[ℝ] ℝ) =
    (mfderiv I 𝓘(ℝ, ℝ) g x).comp (mfderiv I I (ULift.up : X → B.{u}) x.down) at h
  rw [deriv_up, mfderiv_eq_fderiv] at h
  exact (h.trans (by rfl)).symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def flatConnection : CovariantDerivative I G W where
  toFun s x := (C.coord x).symm.toContinuousLinearMap.comp
    (fderiv ℝ (fun y : X => C.coord (ULift.up y) (s (ULift.up y))) x.down)
  isCovariantDerivativeOnUniv := by
    constructor
    · intro s t x hs ht _
      have h := ((sectionDifferentiable C hs).hasFDerivAt.add
        (sectionDifferentiable C ht).hasFDerivAt).fderiv
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ← map_add]
      apply congrArg ((C.coord x).symm : G → W x)
      have hEq : (fun y : X => C.coord (ULift.up y) ((s + t) (ULift.up y))) =
          (fun y => C.coord (ULift.up y) (s (ULift.up y))) +
          (fun y => C.coord (ULift.up y) (t (ULift.up y))) := by
        funext y; exact map_add _ _ _
      rw [hEq]
      exact congrArg (fun L : X →L[ℝ] G => L ((id : X → X) v)) h
    · intro s g x hs hg _
      have hg' : DifferentiableAt ℝ (g ∘ ULift.up) x.down :=
        mdifferentiableAt_iff_differentiableAt.mp
          (hg.comp x.down (smooth_up.mdifferentiableAt (by simp : (1 : ℕ∞ω) ≠ 0)))
      have h := (hg'.hasFDerivAt.smul (sectionDifferentiable C hs).hasFDerivAt).fderiv
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, ← map_smul, ← map_add]
      have hEq : (fun y : X => C.coord (ULift.up y) ((g • s) (ULift.up y))) =
          (g ∘ ULift.up) • (fun y => C.coord (ULift.up y) (s (ULift.up y))) := by
        funext y; exact map_smul _ _ _
      rw [hEq]
      replace h := congrArg (fun L : X →L[ℝ] G => L ((id : X → X) v)) h
      erw [h]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, ContinuousLinearMap.map_smul]
      have hscalar := congrArg (fun L : X →L[ℝ] ℝ => L v) (scalarDeriv hg).symm
      have he : (C.coord x).symm (C.coord x (s x)) = s x := (C.coord x).symm_apply_apply _
      exact congrArg₂ (fun (a : ℝ) (z : W x) => g x • (C.coord x).symm
        (fderiv ℝ (fun y : X => C.coord (ULift.up y) (s (ULift.up y))) x.down v) + a • z) hscalar he

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma flat_apply (s : (x : B.{u}) → W x) (x : B.{u}) (v : T x) :
    flatConnection C s x v = (C.coord x).symm
      (fderiv ℝ (fun y : X => C.coord (ULift.up y) (s (ULift.up y))) x.down v) := rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma flat_smooth : (flatConnection C).ContMDiffCovariantDerivative ∞ := by
  refine ⟨⟨?_⟩⟩
  intro s hs x hx
  have hs' : ContMDiff I 𝓘(ℝ, G) ∞ (fun y : B.{u} => C.coord y (s y)) := by
    have h := contMDiffOn_univ.mp
      (hs.of_le (show (∞ : ℕ∞ω) ≤ (∞ : ℕ∞ω) + 1 by simp))
    intro y
    have hy := (contMDiffAt_section y).mp (h y)
    simpa only [C.triv] using hy
  have hd : ContDiff ℝ ∞ (fun y : X => C.coord (ULift.up y) (s (ULift.up y))) :=
    contMDiff_iff_contDiff.mp (hs'.comp smooth_up)
  have hM : ContMDiff I 𝓘(ℝ, X →L[ℝ] G) ∞
      (fun y : B.{u} => fderiv ℝ (fun z : X => C.coord (ULift.up z) (s (ULift.up z))) y.down) :=
    (contMDiff_iff_contDiff.mpr (hd.fderiv_right (by simp))).comp smooth_down
  apply Bundle.contMDiffWithinAt_totalSpace.mpr
  refine ⟨contMDiffWithinAt_id, ?_⟩
  have h (y : B.{u}) :
      (trivializationAt (X →L[ℝ] G) (fun b : B.{u} => T b →L[ℝ] W b) x
        (TotalSpace.mk' (X →L[ℝ] G) y (flatConnection C s y))).2 =
        fderiv ℝ (fun z : X => C.coord (ULift.up z) (s (ULift.up z))) y.down := by
    ext a
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, tangentSymm, coordLin C, ContinuousLinearMap.one_apply]
    exact (C.coord y).apply_symm_apply _
  simpa only [h] using hM.contMDiffOn x hx

end ConstantCoordinates

section ConstantMetric
variable {G : Type v} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {W : B.{u} → Type w} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I]

variable (C : ConstantCoordinates (G := G) (W := W))
  (hInner : ∀ (x : B.{u}) (v w : W x), inner ℝ v w = inner ℝ (C.coord x v) (C.coord x w))

include C hInner

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma constant_metric_smooth : IsContMDiffRiemannianBundle I ∞ G W := by
  refine ⟨fun x => innerSL ℝ (E := W x), fun x => ?_, fun x v w => rfl⟩
  rw [contMDiffAt_section]
  have h (y : B.{u}) :
      (trivializationAt (G →L[ℝ] G →L[ℝ] ℝ) (fun b : B.{u} => W b →L[ℝ] W b →L[ℝ] ℝ) x
        (TotalSpace.mk' (G →L[ℝ] G →L[ℝ] ℝ) y (innerSL ℝ (E := W y)))).2 =
        innerSL ℝ (E := G) := by
    ext a b
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, coordSymm C, coordLin C,
      C.base, Trivialization.linearMapAt_apply, hom_trivializationAt_baseSet]
    change inner ℝ ((C.coord y).symm a) ((C.coord y).symm b) = inner ℝ a b
    rw [hInner y, (C.coord y).apply_symm_apply a, (C.coord y).apply_symm_apply b]
  simp_rw [h]
  exact contMDiffAt_const

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma flat_metric [IsContMDiffRiemannianBundle I 1 G W] :
    (flatConnection C).IsMetricCompatible := by
  unfold CovariantDerivative.IsMetricCompatible
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro z
  change (flatConnection C).derivMetricTensor x v w z = 0
  rw [CovariantDerivative.derivMetricTensor_apply_eq_extend]
  have h (y : B.{u}) :
      inner ℝ (FiberBundle.extend G v y) (FiberBundle.extend G w y) =
        inner ℝ (C.coord x v) (C.coord x w) := by
    rw [hInner, coordExtend, coordExtend]
  have hZ (v : W x) : flatConnection C (FiberBundle.extend G v) x z = 0 := by
    simp only [flat_apply, coordExtend, fderiv_const_apply]
    change (C.coord x).symm (0 : G) = 0
    exact map_zero _
  simp only [hZ, inner_zero_left, inner_zero_right, sub_zero]
  simp_rw [h]
  exact congrArg (fun L : X →L[ℝ] ℝ => L z) mfderiv_const

end ConstantMetric

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def axisEmbedding : ℝ →ₗᵢ[ℝ] X where
  toLinearMap := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  norm_map' r := by simp [norm_smul, OrthonormalBasis.norm_eq_one]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def axis : X ≃ₗᵢ[ℝ] ℝ :=
  (axisEmbedding.toLinearIsometryEquiv (by simp [X])).symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private lemma bounded_integrable_memLp {g : ℝ → ℝ} (hg : Integrable g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    MemLp (fun x => ‖g x‖) p volume := by
  by_cases hp' : p = (∞ : ℝ≥0∞)
  · subst p
    exact memLp_top_of_bound hg.norm.aestronglyMeasurable C
      (Eventually.of_forall fun x => by simpa only [norm_norm] using hC x)
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hq : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_mono hp' hp)
  have hPow : Integrable (fun x => ‖g x‖ ^ p.toReal) := by
    refine (hg.norm.const_mul ((max C 1) ^ (p.toReal - 1))).mono' ?_ ?_
    · exact (Real.continuous_rpow_const (zero_le_one.trans hq)).comp_aestronglyMeasurable
        hg.aestronglyMeasurable.norm
    · filter_upwards [] with x
      have hA : 0 ≤ ‖g x‖ := norm_nonneg _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hA _)]
      calc
        ‖g x‖ ^ p.toReal = ‖g x‖ ^ (1 + (p.toReal - 1)) := by ring_nf
        _ ≤ _ := by
          rw [Real.rpow_add' hA (by linarith), Real.rpow_one, mul_comm]
          gcongr
          exact (hC x).trans (le_max_left _ _)
  have hM := memLp_one_iff_integrable.mpr hPow
  rw [← ENNReal.div_self hp0 hp'] at hM
  exact ((memLp_norm_rpow_iff hg.aestronglyMeasurable hp0 hp').mp hM).norm


set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def tangentCoordinates : ConstantCoordinates (G := X) (W := T.{u}) where
  coord _ := ContinuousLinearEquiv.refl ℝ X
  triv x y z := congrArg Prod.snd (tangentTriv x (TotalSpace.mk' X y z))
  base := tangentBase

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def lineCoordinates : ConstantCoordinates (G := F.{v}) (W := Line.{u,w} B.{u}) where
  coord _ := changeFiber
  triv := lineTriv
  base := lineBase

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma lineInner (x : B.{u}) (a b : Line.{u,w} B.{u} x) :
    inner ℝ a b = inner ℝ (lineCoordinates.{u,v,w}.coord x a) (lineCoordinates.{u,v,w}.coord x b) :=
  rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
local instance : IsContMDiffRiemannianBundle I ∞ X T.{u} :=
  constant_metric_smooth tangentCoordinates tangentInner

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
local instance : IsContMDiffRiemannianBundle I ∞ F.{v} (Line.{u,w} B.{u}) :=
  constant_metric_smooth lineCoordinates.{u,v,w} lineInner.{u,v,w}

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
abbrev flatTangent := flatConnection tangentCoordinates.{u}
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
abbrev flatLine := flatConnection lineCoordinates.{u,v,w}

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
local instance : flatTangent.{u}.ContMDiffCovariantDerivative ∞ :=
  flat_smooth tangentCoordinates

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
local instance : flatLine.{u,v,w}.ContMDiffCovariantDerivative ∞ :=
  flat_smooth lineCoordinates

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma flatTangent_metric : flatTangent.{u}.IsMetricCompatible :=
  flat_metric tangentCoordinates tangentInner

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma flatLine_metric : flatLine.{u,v,w}.IsMetricCompatible :=
  flat_metric lineCoordinates.{u,v,w} lineInner.{u,v,w}

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
def bundleProfile (H : ℝ × ℝ → ℝ) (t : Time) (x : B.{u}) : Line.{u,w} B.{u} x :=
  fiberDown.symm (H (t, axis x.down))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private lemma bundleProfile_nonneg (H : ℝ × ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : B.{u}) :
    sectionAtTime (bundleProfile.{u,w} H) t x =
      fiberDown.symm (H (t, axis x.down)) := by
  unfold sectionAtTime
  rw [dif_pos ht]
  rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private lemma bundleProfile_memLp (H : ℝ × ℝ → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → Integrable (fun x : ℝ => H (t, x)) ∧
        ∃ C : ℝ, ∀ x : ℝ, ‖H (t, x)‖ ≤ C)
    (t : Time) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    MemLp (fun x => ‖bundleProfile.{u,w} H t x‖) p (baseMeasure : Measure B.{u}) := by
  obtain ⟨hi, C, hC⟩ := h t t.property
  exact (bounded_integrable_memLp hi hp hC).comp_measurePreserving
    (axis.measurePreserving.comp baseMeasure_preserving)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private lemma bundleProfile_continuousOn (H : ℝ × ℝ → ℝ)
    (h : ContinuousOn H ((Ici 0) ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × B.{u} => TotalSpace.mk' F.{v} z.2
      (sectionAtTime (bundleProfile.{u,w} H) z.1 z.2)) (Ici 0 ×ˢ univ) := by
  intro z hz
  apply (FiberBundle.continuousWithinAt_totalSpace F.{v} _).mpr
  refine ⟨continuous_snd.continuousWithinAt, ?_⟩
  simp only [lineTriv]
  have hComp := h.comp
    (continuous_fst.prodMk (axis.continuous.comp (baseHomeo.continuous.comp continuous_snd))).continuousOn
    (show MapsTo (fun z : ℝ × B.{u} => (z.1, axis z.2.down)) (Ici 0 ×ˢ univ) (Ici 0 ×ˢ univ) from
      fun y hy => ⟨hy.1, mem_univ _⟩)
  refine (modelDown.symm.continuous.comp_continuousOn hComp z hz).congr ?_ ?_
  · intro y hy
    rw [bundleProfile_nonneg H hy.1]
    rfl
  · rw [bundleProfile_nonneg H hz.1]
    rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private lemma bundleProfile_contMDiffOn (H : ℝ × ℝ → ℝ)
    (h : ContDiffOn ℝ ∞ H (Ioi 0 ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F.{v})) ∞
    (fun z : ℝ × B.{u} => TotalSpace.mk' F.{v} z.2
      (sectionAtTime (bundleProfile.{u,w} H) z.1 z.2)) (Ioi 0 ×ˢ univ) := by
  intro z hz
  apply Bundle.contMDiffWithinAt_totalSpace.mpr
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  simp only [lineTriv]
  have hMap : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × B.{u} => (z.1, axis z.2.down)) :=
    contMDiff_fst.prodMk_space ((contMDiff_iff_contDiff.mpr axis.toContinuousLinearEquiv.contDiff).comp
      (smooth_down.comp contMDiff_snd))
  have hComp := (contMDiffOn_iff_contDiffOn.mpr h).comp hMap.contMDiffOn
    (show MapsTo (fun z : ℝ × B.{u} => (z.1, axis z.2.down)) (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ univ) from
      fun y hy => ⟨hy.1, mem_univ _⟩)
  have hSmooth := (contMDiff_iff_contDiff.mpr modelDown.symm.contDiff).comp_contMDiffOn hComp
  refine (hSmooth z hz).congr ?_ ?_
  · intro y hy
    rw [bundleProfile_nonneg H hy.1.le]
    rfl
  · rw [bundleProfile_nonneg H hz.1.le]
    rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private lemma axis_fderiv_apply {g : ℝ → ℝ} (x v : X)
    (hg : DifferentiableAt ℝ g (axis x)) :
    fderiv ℝ (fun y : X => modelDown.{w}.symm (g (axis y))) x v =
      modelDown.{w}.symm (deriv g (axis x) * axis v) := by
  have hi := (hg.hasDerivAt.comp_hasFDerivAt x axis.toContinuousLinearEquiv.hasFDerivAt)
  have ho := modelDown.{w}.symm.hasFDerivAt.comp x hi
  have hF : HasFDerivAt (fun y : X => modelDown.{w}.symm (g (axis y))) _ x := ho
  rw [hF.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv, smul_eq_mul]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private lemma axis_fderiv_twice {g : ℝ → ℝ} (x v : X) (hg : ContDiff ℝ ∞ g) :
    fderiv ℝ (fun y : X => fderiv ℝ (fun z : X => modelDown.{w}.symm (g (axis z))) y v) x v =
      modelDown.{w}.symm (deriv (deriv g) (axis x) * (axis v) ^ 2) := by
  have hFirst : (fun y : X => fderiv ℝ (fun z : X => modelDown.{w}.symm (g (axis z))) y v) =
      (fun y : X => modelDown.{w}.symm ((fun r : ℝ => deriv g r * axis v) (axis y))) := by
    funext y
    exact axis_fderiv_apply y v (hg.differentiable (by simp) _)
  have hd : Differentiable ℝ (deriv g) :=
    (ContDiff.deriv' (n := ∞) (by simpa using hg)).differentiable (by simp)
  rw [hFirst, axis_fderiv_apply x v ((hd _).mul_const _)]
  rw [((hd (axis x)).hasDerivAt.mul_const (axis v)).deriv]
  ring_nf

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private lemma flatTangent_torsion : flatTangent.{u}.torsion = 0 := by
  funext x
  ext v w
  change flatTangent.{u}.torsion x v w = 0
  by_cases hv : (id : X → X) v = 0
  · have hv' : v = 0 := hv
    simp [hv']
  have ha : axis ((id : X → X) v) ≠ 0 := by
    intro h
    apply hv
    exact axis.injective (h.trans (map_zero axis).symm)
  have hw : w = (axis ((id : X → X) w) / axis ((id : X → X) v)) • v := by
    apply axis.injective
    change axis ((id : X → X) w) = axis
      ((axis ((id : X → X) w) / axis ((id : X → X) v)) • (id : X → X) v)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ha]
  rw [hw, map_smul, CovariantDerivative.torsion_self, smul_zero]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private lemma flat_hessian (H : ℝ × ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : B.{u}) (a : T x)
    (hSpace : ContDiff ℝ ∞ (fun r : ℝ => H (t, r))) :
    hessianDiagonal flatTangent.{u} flatLine.{u,v,w} (sectionAtTime (bundleProfile H) t) x a =
      fiberDown.symm (deriv (fun y => deriv (fun z => H (t, z)) y) (axis x.down) *
        (axis ((id : X → X) a)) ^ 2) := by
  have hExt (y : B.{u}) : (id : X → X) (FiberBundle.extend X a y) = (id : X → X) a :=
    coordExtend tangentCoordinates a y
  have hD : flatTangent.{u} (FiberBundle.extend X a) x a = 0 := by
    simp only [flat_apply, coordExtend, fderiv_const_apply]
    change (tangentCoordinates.coord x).symm (0 : X) = 0
    exact map_zero _
  have hS (y : X) :
      lineCoordinates.{u,v,w}.coord (ULift.up y)
        (sectionAtTime (bundleProfile.{u,w} H) t (ULift.up y)) =
        modelDown.symm (H (t, axis y)) := by
    rw [bundleProfile_nonneg H ht]
    rfl
  have hCC (y : B.{u}) (b : T y) (s : (z : B.{u}) → Line.{u,w} B.{u} z) :
      lineCoordinates.{u,v,w}.coord y (flatLine.{u,v,w} s y b) =
        fderiv ℝ (fun z : X => lineCoordinates.{u,v,w}.coord (ULift.up z) (s (ULift.up z)))
          y.down ((id : X → X) b) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  unfold hessianDiagonal
  dsimp only
  rw [hD, ContinuousLinearMap.map_zero, sub_zero]
  apply (lineCoordinates.{u,v,w}.coord x).injective
  rw [hCC]
  simp_rw [hCC, hS, hExt]
  exact axis_fderiv_twice x.down a hSpace

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private lemma flat_solves (H : ℝ × ℝ → ℝ)
    (hContinuous : ContinuousOn H (Ici 0 ×ˢ univ))
    (hSmooth : ContDiffOn ℝ ∞ H (Ioi 0 ×ˢ univ))
    (hInitial : ∀ x : ℝ, H (0, x) = 0)
    (hEquation : ∀ t x : ℝ, 0 < t → deriv (fun s => H (s, x)) t =
        deriv (fun y => deriv (fun z => H (t, z)) y) x)
    (hSlices : ∀ t : ℝ, 0 ≤ t → Integrable (fun x : ℝ => H (t, x)) ∧
        ∃ C : ℝ, ∀ x : ℝ, ‖H (t, x)‖ ≤ C) :
    SolvesHeat (baseMeasure : Measure B.{u}) flatTangent.{u} flatLine.{u,v,w} (fun _ => 0)
      (fun _ => 0) (bundleProfile.{u,w} H) := by
  refine ⟨?_, bundleProfile_continuousOn H hContinuous, bundleProfile_contMDiffOn H hSmooth,
    ?_, bundleProfile_memLp.{u,w} H hSlices⟩
  · funext x
    change fiberDown.symm (H (0, axis x.down)) = (0 : V.{w})
    rw [hInitial, map_zero]
  intro t ht x b
  have hDom : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hPair := (hSmooth (t, axis x.down) ⟨ht, mem_univ _⟩).contDiffAt
    (hDom.mem_nhds ⟨ht, mem_univ _⟩)
  have hTime : DifferentiableAt ℝ (fun r : ℝ => H (r, axis x.down)) t :=
    (hPair.comp t (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
  have he : (fun r : ℝ => sectionAtTime (bundleProfile.{u,w} H) r x) =ᶠ[𝓝 t]
      (fun r : ℝ => fiberDown.symm (H (r, axis x.down))) := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact bundleProfile_nonneg H (le_of_lt hr) x
  have hdF : HasDerivAt (fun r : ℝ => fiberDown.symm (H (r, axis x.down)))
      (fiberDown.symm (deriv (fun r : ℝ => H (r, axis x.down)) t)) t :=
    fiberDown.symm.hasFDerivAt.comp_hasDerivAt t hTime.hasDerivAt
  have hSpace : ContDiff ℝ ∞ (fun r : ℝ => H (t, r)) :=
    hSmooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun r => ⟨ht, mem_univ _⟩)
  have hn : |axis ((id : X → X) (b 0))| = 1 := by
    change ‖axis ((id : X → X) (b 0))‖ = 1
    rw [LinearIsometryEquiv.norm_map, ← tangentNorm x (b 0)]
    exact b.norm_eq_one 0
  have hsq : (axis ((id : X → X) (b 0))) ^ 2 = 1 := by
    calc
      _ = |axis ((id : X → X) (b 0))| ^ 2 := (sq_abs _).symm
      _ = 1 := by rw [hn, one_pow]
  rw [he.deriv_eq, hdF.deriv]
  simp only [Fin.sum_univ_one, ContinuousLinearMap.zero_apply, add_zero]
  rw [flat_hessian H ht.le x (b 0) hSpace, hsq, mul_one, hEquation t (axis x.down) ht]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private lemma flat_nonunique
    (hMain : type_of% @OMA.S_mo_86666.main.{u, v, w})
    (H : ℝ × ℝ → ℝ)
    (hContinuous : ContinuousOn H (Ici 0 ×ˢ univ))
    (hSmooth : ContDiffOn ℝ ∞ H (Ioi 0 ×ˢ univ))
    (hInitial : ∀ x : ℝ, H (0, x) = 0)
    (hNonzero : ∃ t : ℝ, 0 < t ∧ ∃ x : ℝ, H (t, x) ≠ 0)
    (hEquation : ∀ t x : ℝ, 0 < t → deriv (fun s => H (s, x)) t =
        deriv (fun y => deriv (fun z => H (t, z)) y) x)
    (hSlices : ∀ t : ℝ, 0 ≤ t → Integrable (fun x : ℝ => H (t, x)) ∧
        ∃ C : ℝ, ∀ x : ℝ, ‖H (t, x)‖ ≤ C) : False := by
  have hK : ContMDiff I (I.prod 𝓘(ℝ, F.{v} →L[ℝ] F.{v})) ∞
      (fun x : B.{u} => TotalSpace.mk' (F.{v} →L[ℝ] F.{v}) x (0 : Line.{u,w} B.{u} x →L[ℝ] Line.{u,w} B.{u} x)) :=
    Bundle.contMDiff_zeroSection ℝ _
  have h0 : ContMDiff I (I.prod 𝓘(ℝ, F.{v})) ∞
      (fun x : B.{u} => TotalSpace.mk' F.{v} x (0 : Line.{u,w} B.{u} x)) :=
    Bundle.contMDiff_zeroSection ℝ _
  have hc : IsCompact (closure {x : B.{u} | (0 : Line.{u,w} B.{u} x) ≠ 0}) := by simp
  obtain ⟨u, hu, hUnique⟩ := hMain (n := 1) (M := B.{u}) baseMeasure baseVolume (F := F.{v}) (E := Line.{u,w} B.{u})
    flatTangent flatTangent_metric flatTangent_torsion flatLine flatLine_metric (fun _ => 0) hK (fun _ => 0) h0 hc
  have hH := flat_solves.{u,v,w} H hContinuous hSmooth hInitial hEquation hSlices
  have hZ := flat_solves.{u,v,w} (fun _ => 0) continuousOn_const contDiffOn_const (by simp)
    (by simp) (by intro t ht; exact ⟨integrable_zero _ _ _, 0, by simp⟩)
  have hEq := (hUnique _ hH).trans (hUnique _ hZ).symm
  obtain ⟨t, ht, x, hx⟩ := hNonzero
  have hEval := congrFun (congrFun hEq ⟨t, ht.le⟩) (ULift.up (axis.symm x))
  apply hx
  change fiberDown.symm (H (t, axis (axis.symm x))) = fiberDown.symm 0 at hEval
  simpa using fiberDown.symm.injective hEval

end
end LiftedHeat

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86666.main) := by
  intro hMain
  obtain ⟨H, hContinuous, hSmooth, hInitial, hNonzero, hEquation, hSlices⟩ :=
    OMA.HeatCounterexample.flat_heat_profile
  exact LiftedHeat.flat_nonunique hMain H hContinuous hSmooth hInitial hNonzero hEquation hSlices

