import OMAReductions.R_mo_507347_R1_H1_R1

-- Step mo-507347.R1.H1.R1.H1: hypothesis H1 of reduction mo-507347.R1.H1.R1
-- Credit: @longvvy for the merged proof of mo-507347.R1.H1; extracted for this step by @markbentzjr

namespace OMA.P_mo_507347_R1_H1

open MeasureTheory ProbabilityTheory Complex Filter Topology Set
open scoped BigOperators NNReal Real

/-! ### Section 1: Hermite polynomials and Gaussian moments -/

lemma gaussianPDFReal_std (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal, sub_zero, div_eq_mul_inv, mul_comm, mul_left_comm]

lemma abs_pow_mul_exp_neg_sq_le {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    |x| ^ n * Real.exp (-a * x ^ 2) ≤
      (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ)) * Real.exp (-(a / 2) * x ^ 2) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have h1 : |x| ^ n ≤ 1 + (x ^ 2) ^ n := by
    by_cases hx : |x| ≤ 1
    · have : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      linarith [pow_nonneg (sq_nonneg x) n]
    · push Not at hx
      have hsq : |x| ^ n ≤ (|x| ^ 2) ^ n := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hx.le (by omega)
      rw [sq_abs] at hsq
      linarith
  have h2 : (x ^ 2) ^ n ≤ (a / 2)⁻¹ ^ n * (n.factorial : ℝ) * Real.exp ((a / 2) * x ^ 2) := by
    have hu : 0 ≤ (a / 2) * x ^ 2 := mul_nonneg ha2.le (sq_nonneg x)
    have hexp := Real.pow_div_factorial_le_exp ((a / 2) * x ^ 2) hu n
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hmul : ((a / 2) * x ^ 2) ^ n ≤ (n.factorial : ℝ) * Real.exp ((a / 2) * x ^ 2) := by
      rw [div_le_iff₀ hfac] at hexp
      linarith
    rw [mul_pow] at hmul
    have hinv : (x ^ 2) ^ n = (a / 2)⁻¹ ^ n * ((a / 2) ^ n * (x ^ 2) ^ n) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha2.ne', one_pow, one_mul]
    rw [hinv]
    calc (a / 2)⁻¹ ^ n * ((a / 2) ^ n * (x ^ 2) ^ n)
        ≤ (a / 2)⁻¹ ^ n * ((n.factorial : ℝ) * Real.exp ((a / 2) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (a / 2)⁻¹ ^ n * (n.factorial : ℝ) * Real.exp ((a / 2) * x ^ 2) := by ring
  have h3 : |x| ^ n ≤ (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ)) * Real.exp ((a / 2) * x ^ 2) := by
    have he1 : (1 : ℝ) ≤ Real.exp ((a / 2) * x ^ 2) :=
      Real.one_le_exp (mul_nonneg ha2.le (sq_nonneg x))
    nlinarith [h1, h2, he1]
  calc |x| ^ n * Real.exp (-a * x ^ 2)
      ≤ ((1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ)) * Real.exp ((a / 2) * x ^ 2)) *
          Real.exp (-a * x ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ)) *
          (Real.exp ((a / 2) * x ^ 2) * Real.exp (-a * x ^ 2)) := by ring
    _ = (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ)) * Real.exp (-(a / 2) * x ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

lemma integrable_abs_pow_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-a * x ^ 2)) volume := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul
      (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ))) ?_ ?_
  · exact (continuous_abs.pow n |>.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) n) (Real.exp_pos _).le)]
    exact abs_pow_mul_exp_neg_sq_le ha n x

lemma tendsto_exp_neg_mul_sq_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.exp (-a * x ^ 2)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have h2 : Tendsto (fun x : ℝ => -(a * x ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop ha)
  have h3 : Tendsto (fun x : ℝ => -a * x ^ 2) atTop atBot := by
    simpa only [neg_mul] using h2
  exact Real.tendsto_exp_atBot.comp h3

lemma tendsto_exp_neg_mul_sq_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.exp (-a * x ^ 2)) atBot (nhds 0) := by
  have h := (tendsto_exp_neg_mul_sq_atTop ha).comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def, neg_sq] using h

lemma tendsto_abs_pow_mul_exp_neg_sq_atTop {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun x : ℝ => |x| ^ n * Real.exp (-a * x ^ 2)) atTop (nhds 0) := by
  refine squeeze_zero (fun x => mul_nonneg (pow_nonneg (abs_nonneg x) n) (Real.exp_pos _).le)
    (abs_pow_mul_exp_neg_sq_le ha n) ?_
  simpa using (tendsto_exp_neg_mul_sq_atTop (half_pos ha)).const_mul
    (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ))

lemma tendsto_abs_pow_mul_exp_neg_sq_atBot {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun x : ℝ => |x| ^ n * Real.exp (-a * x ^ 2)) atBot (nhds 0) := by
  refine squeeze_zero (fun x => mul_nonneg (pow_nonneg (abs_nonneg x) n) (Real.exp_pos _).le)
    (abs_pow_mul_exp_neg_sq_le ha n) ?_
  simpa using (tendsto_exp_neg_mul_sq_atBot (half_pos ha)).const_mul
    (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ))

lemma derivative_hermite_eq (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite n) =
      match n with
      | 0 => 0
      | m + 1 => ((m + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite m := by
  induction n with
  | zero => simp [Polynomial.hermite_zero]
  | succ m ih =>
    rw [Polynomial.hermite_succ]
    simp only [map_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
    cases m with
    | zero => simp [Polynomial.hermite_zero]
    | succ k =>
      rw [ih]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add]
      rw [Polynomial.hermite_succ]
      push_cast
      ring

lemma hermite_succ_succ (n : ℕ) :
    Polynomial.hermite (n + 2) =
      Polynomial.X * Polynomial.hermite (n + 1) -
        ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n := by
  rw [Polynomial.hermite_succ, derivative_hermite_eq]

lemma aeval_hermite_neg (n : ℕ) (z : ℂ) :
    Polynomial.aeval (-z) (Polynomial.hermite n) =
      (-1 : ℂ) ^ n * Polynomial.aeval z (Polynomial.hermite n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [Polynomial.hermite_zero]
    | 1 => simp
    | m + 2 =>
      rw [hermite_succ_succ]
      simp only [map_sub, map_mul, Polynomial.aeval_X, map_natCast]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

lemma aeval_hermite_even_neg (k : ℕ) (z : ℂ) :
    Polynomial.aeval (-z) (Polynomial.hermite (2 * k)) =
      Polynomial.aeval z (Polynomial.hermite (2 * k)) := by
  rw [aeval_hermite_neg, pow_mul]
  norm_num

lemma aeval_int_poly_continuous (p : Polynomial ℤ) :
    Continuous (fun x : ℝ => (Polynomial.aeval x p : ℝ)) := by
  have h : (fun x : ℝ => (Polynomial.aeval x p : ℝ)) =
      fun x => (Polynomial.map (Int.castRingHom ℝ) p).eval x := by
    funext x; simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [h]
  exact (Polynomial.map (Int.castRingHom ℝ) p).continuous

lemma aeval_int_poly_bound (p : Polynomial ℤ) :
    ∃ C : ℝ, ∀ x : ℝ, |(Polynomial.aeval x p : ℝ)| ≤ C * (1 + |x| ^ p.natDegree) := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|, fun x => ?_⟩
  rw [Polynomial.aeval_eq_sum_range]
  simp only [zsmul_eq_mul]
  calc |∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℝ) * x ^ i|
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ) * x ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)| * |x| ^ i := by
        simp_rw [abs_mul, abs_pow]
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)| * (1 + |x| ^ p.natDegree) := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hil : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hx : |x| ≤ 1
        · linarith [pow_le_one₀ (abs_nonneg x) hx (n := i), pow_nonneg (abs_nonneg x) p.natDegree]
        · push Not at hx
          linarith [pow_le_pow_right₀ hx.le hil]
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|) * (1 + |x| ^ p.natDegree) := by
        rw [← Finset.sum_mul]

lemma integrable_poly_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (p : Polynomial ℤ) :
    Integrable (fun x : ℝ => (Polynomial.aeval x p : ℝ) * Real.exp (-a * x ^ 2)) volume := by
  obtain ⟨C, hC⟩ := aeval_int_poly_bound p
  have hint : Integrable (fun x : ℝ =>
      C * (Real.exp (-a * x ^ 2) + |x| ^ p.natDegree * Real.exp (-a * x ^ 2))) volume :=
    ((integrable_exp_neg_mul_sq ha).add (integrable_abs_pow_mul_exp_neg_sq ha p.natDegree)).const_mul C
  refine hint.mono' ?_ ?_
  · exact ((aeval_int_poly_continuous p).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |(Polynomial.aeval x p : ℝ)| * Real.exp (-a * x ^ 2)
        ≤ C * (1 + |x| ^ p.natDegree) * Real.exp (-a * x ^ 2) :=
          mul_le_mul_of_nonneg_right (hC x) (Real.exp_pos _).le
      _ = C * (Real.exp (-a * x ^ 2) + |x| ^ p.natDegree * Real.exp (-a * x ^ 2)) := by ring

lemma integral_hermite_succ_gaussianReal (m : ℕ) :
    ∫ x : ℝ, (Polynomial.aeval x (Polynomial.hermite (m + 1)) : ℝ) ∂(gaussianReal 0 1) = 0 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [gaussianPDFReal_std, smul_eq_mul, mul_assoc, integral_const_mul]
  suffices h : ∫ x : ℝ, Real.exp (-x ^ 2 / 2) *
      (Polynomial.aeval x (Polynomial.hermite (m + 1)) : ℝ) = 0 by
    rw [h, mul_zero]
  let g : ℝ → ℝ := fun x => -(Polynomial.aeval x (Polynomial.hermite m) : ℝ) * Real.exp (-x ^ 2 / 2)
  have hderiv : ∀ x : ℝ, HasDerivAt g
      (Real.exp (-x ^ 2 / 2) * (Polynomial.aeval x (Polynomial.hermite (m + 1)) : ℝ)) x := by
    intro x
    have hp : HasDerivAt (fun t : ℝ => (Polynomial.aeval t (Polynomial.hermite m) : ℝ))
        (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite m)) : ℝ) x := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
        (Polynomial.map (Int.castRingHom ℝ) (Polynomial.hermite m)).hasDerivAt x
    have he : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
      have hsq : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
        have h2 := (hasDerivAt_pow 2 x).neg.div_const 2
        refine h2.congr_deriv ?_
        norm_num
        ring
      simpa [mul_comm] using hsq.exp
    have hmul : HasDerivAt g
        (-(Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite m)) : ℝ) * Real.exp (-x ^ 2 / 2) +
          (-(Polynomial.aeval x (Polynomial.hermite m) : ℝ)) * (-x * Real.exp (-x ^ 2 / 2))) x :=
      hp.neg.mul he
    refine hmul.congr_deriv ?_
    rw [Polynomial.hermite_succ]
    simp only [map_sub, map_mul, Polynomial.aeval_X]
    ring
  obtain ⟨C, hC⟩ := aeval_int_poly_bound (Polynomial.hermite m)
  have hdeg : (Polynomial.hermite m).natDegree = m := Polynomial.natDegree_hermite
  rw [hdeg] at hC
  have hgnorm : ∀ x : ℝ, ‖g x‖ ≤
      C * (Real.exp (-(1 / 2 : ℝ) * x ^ 2) + |x| ^ m * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    intro x
    dsimp [g]
    rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hre : -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
    rw [hre]
    calc |(Polynomial.aeval x (Polynomial.hermite m) : ℝ)| * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
        ≤ C * (1 + |x| ^ m) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
          mul_le_mul_of_nonneg_right (hC x) (Real.exp_pos _).le
      _ = C * (Real.exp (-(1 / 2 : ℝ) * x ^ 2) + |x| ^ m * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by ring
  have hgt0 : Tendsto g atTop (nhds 0) :=
    squeeze_zero_norm hgnorm (by
      simpa using ((tendsto_exp_neg_mul_sq_atTop (by positivity : (0 : ℝ) < 1 / 2)).add
        (tendsto_abs_pow_mul_exp_neg_sq_atTop (by positivity : (0 : ℝ) < 1 / 2) m)).const_mul C)
  have hgb0 : Tendsto g atBot (nhds 0) :=
    squeeze_zero_norm hgnorm (by
      simpa using ((tendsto_exp_neg_mul_sq_atBot (by positivity : (0 : ℝ) < 1 / 2)).add
        (tendsto_abs_pow_mul_exp_neg_sq_atBot (by positivity : (0 : ℝ) < 1 / 2) m)).const_mul C)
  have hint : Integrable (fun x : ℝ =>
      Real.exp (-x ^ 2 / 2) * (Polynomial.aeval x (Polynomial.hermite (m + 1)) : ℝ)) volume := by
    have h0 := integrable_poly_mul_exp_neg_sq (by positivity : (0 : ℝ) < 1 / 2)
      (Polynomial.hermite (m + 1))
    refine h0.congr ?_
    filter_upwards with x
    have : -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 := by ring
    rw [this, mul_comm]
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hgb0 hgt0, sub_self]

lemma norm_add_I_mul_pow_le (x y : ℝ) (n : ℕ) :
    ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ n ≤ (|x| + 1) ^ n * 2 ^ n * (1 + |y| ^ n) := by
  have hxy : ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ≤ (|x| + 1) * (1 + |y|) := by
    calc ‖(x : ℂ) + Complex.I * (y : ℂ)‖
        ≤ ‖(x : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
      _ = |x| + |y| := by simp [Complex.norm_real]
      _ ≤ (|x| + 1) * (1 + |y|) := by nlinarith [abs_nonneg x, abs_nonneg y]
  have hpow_le : (1 + |y|) ^ n ≤ 2 ^ n * (1 + |y| ^ n) := by
    have hmax : 1 + |y| ≤ 2 * max 1 |y| := by
      have := le_max_left (1 : ℝ) |y|
      have := le_max_right (1 : ℝ) |y|
      linarith
    calc (1 + |y|) ^ n ≤ (2 * max 1 |y|) ^ n := pow_le_pow_left₀ (by positivity) hmax n
      _ = 2 ^ n * (max 1 |y|) ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (1 + |y| ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total 1 |y| with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg y) n]
  calc ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ n
      ≤ ((|x| + 1) * (1 + |y|)) ^ n := pow_le_pow_left₀ (norm_nonneg _) hxy n
    _ = (|x| + 1) ^ n * (1 + |y|) ^ n := mul_pow _ _ _
    _ ≤ (|x| + 1) ^ n * (2 ^ n * (1 + |y| ^ n)) := by gcongr
    _ = (|x| + 1) ^ n * 2 ^ n * (1 + |y| ^ n) := by ring

lemma continuous_gaussianPDFReal_std : Continuous (gaussianPDFReal 0 1) := by
  have h : gaussianPDFReal 0 1 = fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
    funext gaussianPDFReal_std
  rw [h]
  exact continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))

lemma integrable_gaussianReal_iff_mul_pdf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    Integrable f (gaussianReal 0 1) ↔
      Integrable (fun y : ℝ => gaussianPDFReal 0 1 y • f y) volume := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hmeas : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  have htop : ∀ᵐ x ∂volume, gaussianPDF 0 1 x < ⊤ := ae_of_all _ (fun _ => gaussianPDF_lt_top)
  rw [integrable_withDensity_iff_integrable_smul' hmeas htop]
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)]

lemma hermite_aeval_eq_integral (m : ℕ) (x : ℝ) :
    ((Polynomial.aeval x (Polynomial.hermite m) : ℝ) : ℂ) =
      ∫ y : ℝ, ((x : ℂ) + Complex.I * (y : ℂ)) ^ m ∂(gaussianReal 0 1) := by
  have hint_pow : ∀ n : ℕ, Integrable
      (fun y : ℝ => ((x : ℂ) + Complex.I * (y : ℂ)) ^ n) (gaussianReal 0 1) := by
    intro n
    rw [integrable_gaussianReal_iff_mul_pdf]
    have hdom := ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).add
      (integrable_abs_pow_mul_exp_neg_sq (by positivity : (0 : ℝ) < 1 / 2) n)).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ * ((|x| + 1) ^ n * 2 ^ n))
    refine hdom.mono' ?_ ?_
    · exact (continuous_gaussianPDFReal_std.smul
        ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).pow n)).aestronglyMeasurable
    · filter_upwards with y
      rw [norm_smul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 y), gaussianPDFReal_std, norm_pow]
      have hre : -y ^ 2 / 2 = -(1 / 2 : ℝ) * y ^ 2 := by ring
      rw [hre]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * y ^ 2) *
            ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ n
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * y ^ 2) *
            ((|x| + 1) ^ n * 2 ^ n * (1 + |y| ^ n)) := by
            gcongr; exact norm_add_I_mul_pow_le x y n
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((|x| + 1) ^ n * 2 ^ n) *
            (Real.exp (-(1 / 2 : ℝ) * y ^ 2) + |y| ^ n * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
            ring
  have hIBP : ∀ n : ℕ, ∫ y : ℝ, (y : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ (n + 1) ∂(gaussianReal 0 1) =
      ((n + 1 : ℕ) : ℂ) * Complex.I *
        ∫ y : ℝ, ((x : ℂ) + Complex.I * (y : ℂ)) ^ n ∂(gaussianReal 0 1) := by
    intro n
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [gaussianPDFReal_std, Complex.real_smul, Complex.ofReal_mul, mul_assoc,
      integral_const_mul]
    rw [← mul_assoc ((n + 1 : ℕ) : ℂ), mul_comm (((n + 1 : ℕ) : ℂ) * Complex.I), mul_assoc]
    congr 1
    rw [mul_comm _ (((n + 1 : ℕ) : ℂ) * Complex.I), ← integral_const_mul]
    have hint1 : Integrable (fun y : ℝ => (Real.exp (-y ^ 2 / 2) : ℂ) *
        ((y : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ (n + 1))) volume := by
      have hdom := ((integrable_abs_pow_mul_exp_neg_sq (by positivity : (0 : ℝ) < 1 / 2) 1).add
        (integrable_abs_pow_mul_exp_neg_sq (by positivity : (0 : ℝ) < 1 / 2) (n + 2))).const_mul
        ((|x| + 1) ^ (n + 1) * 2 ^ (n + 1))
      refine hdom.mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_pow 2 |>.neg.div_const 2))).mul
          (Complex.continuous_ofReal.mul ((continuous_const.add
            (continuous_const.mul Complex.continuous_ofReal)).pow (n + 1)))).aestronglyMeasurable
      · filter_upwards with y
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, norm_pow]
        have hre : -y ^ 2 / 2 = -(1 / 2 : ℝ) * y ^ 2 := by ring
        rw [hre]
        calc Real.exp (-(1 / 2 : ℝ) * y ^ 2) * (|y| * ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ (n + 1))
            ≤ Real.exp (-(1 / 2 : ℝ) * y ^ 2) *
              (|y| * ((|x| + 1) ^ (n + 1) * 2 ^ (n + 1) * (1 + |y| ^ (n + 1)))) := by
              gcongr; exact norm_add_I_mul_pow_le x y (n + 1)
          _ = (|x| + 1) ^ (n + 1) * 2 ^ (n + 1) *
              (|y| ^ 1 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) +
               |y| ^ (n + 2) * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
              rw [pow_one, show |y| ^ (n + 2) = |y| * |y| ^ (n + 1) by rw [pow_succ']]
              ring
    have hint2 : Integrable (fun y : ℝ => ((n + 1 : ℕ) : ℂ) * Complex.I *
        ((Real.exp (-y ^ 2 / 2) : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ n)) volume := by
      have hdom := ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).add
        (integrable_abs_pow_mul_exp_neg_sq (by positivity : (0 : ℝ) < 1 / 2) n)).const_mul
        (((n + 1 : ℕ) : ℝ) * ((|x| + 1) ^ n * 2 ^ n))
      refine hdom.mono' ?_ ?_
      · exact (continuous_const.mul ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_pow 2 |>.neg.div_const 2))).mul ((continuous_const.add
            (continuous_const.mul Complex.continuous_ofReal)).pow n))).aestronglyMeasurable
      · filter_upwards with y
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow]
        have hre : -y ^ 2 / 2 = -(1 / 2 : ℝ) * y ^ 2 := by ring
        rw [hre]
        calc ((n + 1 : ℕ) : ℝ) * (Real.exp (-(1 / 2 : ℝ) * y ^ 2) *
              ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ n)
            ≤ ((n + 1 : ℕ) : ℝ) * (Real.exp (-(1 / 2 : ℝ) * y ^ 2) *
              ((|x| + 1) ^ n * 2 ^ n * (1 + |y| ^ n))) := by
              gcongr; exact norm_add_I_mul_pow_le x y n
          _ = ((n + 1 : ℕ) : ℝ) * ((|x| + 1) ^ n * 2 ^ n) *
              (Real.exp (-(1 / 2 : ℝ) * y ^ 2) + |y| ^ n * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
              ring
    suffices h0 : ∫ y : ℝ, ((Real.exp (-y ^ 2 / 2) : ℂ) * ((y : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ (n + 1)) -
        ((n + 1 : ℕ) : ℂ) * Complex.I * ((Real.exp (-y ^ 2 / 2) : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ n)) = 0 by
      rw [integral_sub hint1 hint2, sub_eq_zero] at h0
      exact h0
    let F : ℝ → ℂ := fun y => -((Real.exp (-y ^ 2 / 2) : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ (n + 1))
    have hFderiv : ∀ y : ℝ, HasDerivAt F
        ((Real.exp (-y ^ 2 / 2) : ℂ) * ((y : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ (n + 1)) -
          ((n + 1 : ℕ) : ℂ) * Complex.I * ((Real.exp (-y ^ 2 / 2) : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ n)) y := by
      intro y
      have he : HasDerivAt (fun t : ℝ => (Real.exp (-t ^ 2 / 2) : ℂ))
          (((-y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ)) y := by
        have hre : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (-y * Real.exp (-y ^ 2 / 2)) y := by
          have hsq : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-y) y := by
            have h2 := (hasDerivAt_pow 2 y).neg.div_const 2
            refine h2.congr_deriv ?_; norm_num; ring
          simpa [mul_comm] using hsq.exp
        exact hre.ofReal_comp
      have hp : HasDerivAt (fun t : ℝ => ((x : ℂ) + Complex.I * (t : ℂ)) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ n * Complex.I) y := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
        have hlin : HasDerivAt (fun t : ℝ => (x : ℂ) + Complex.I * (t : ℂ)) Complex.I y :=
          ((hasDerivAt_const y (x : ℂ)).add (h1.const_mul Complex.I)).congr_deriv (by ring)
        exact (hlin.pow (n + 1)).congr_deriv (by simp)
      have hmul : HasDerivAt F _ y := (he.mul hp).neg
      refine hmul.congr_deriv ?_
      push_cast
      ring
    have hF_norm : ∀ y : ℝ, ‖F y‖ ≤ (|x| + 1) ^ (n + 1) * 2 ^ (n + 1) *
        (Real.exp (-(1 / 2 : ℝ) * y ^ 2) + |y| ^ (n + 1) * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
      intro y
      dsimp [F]
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow]
      have hre : -y ^ 2 / 2 = -(1 / 2 : ℝ) * y ^ 2 := by ring
      rw [hre]
      calc Real.exp (-(1 / 2 : ℝ) * y ^ 2) * ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ (n + 1)
          ≤ Real.exp (-(1 / 2 : ℝ) * y ^ 2) *
            ((|x| + 1) ^ (n + 1) * 2 ^ (n + 1) * (1 + |y| ^ (n + 1))) := by
            gcongr; exact norm_add_I_mul_pow_le x y (n + 1)
        _ = (|x| + 1) ^ (n + 1) * 2 ^ (n + 1) *
            (Real.exp (-(1 / 2 : ℝ) * y ^ 2) + |y| ^ (n + 1) * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
            ring
    have hFt : Tendsto F atTop (nhds 0) :=
      squeeze_zero_norm hF_norm (by
        simpa using ((tendsto_exp_neg_mul_sq_atTop (by positivity : (0 : ℝ) < 1 / 2)).add
          (tendsto_abs_pow_mul_exp_neg_sq_atTop (by positivity : (0 : ℝ) < 1 / 2) (n + 1))).const_mul
          ((|x| + 1) ^ (n + 1) * 2 ^ (n + 1)))
    have hFb : Tendsto F atBot (nhds 0) :=
      squeeze_zero_norm hF_norm (by
        simpa using ((tendsto_exp_neg_mul_sq_atBot (by positivity : (0 : ℝ) < 1 / 2)).add
          (tendsto_abs_pow_mul_exp_neg_sq_atBot (by positivity : (0 : ℝ) < 1 / 2) (n + 1))).const_mul
          ((|x| + 1) ^ (n + 1) * 2 ^ (n + 1)))
    rw [integral_of_hasDerivAt_of_tendsto hFderiv (hint1.sub hint2) hFb hFt, sub_self]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [Polynomial.hermite_zero]
    | 1 =>
      simp only [Polynomial.hermite_one, Polynomial.aeval_X, pow_one]
      have hint_id : Integrable (fun y : ℝ => y) (gaussianReal 0 1) := by
        rw [integrable_gaussianReal_iff_mul_pdf]
        refine ((integrable_abs_pow_mul_exp_neg_sq (by positivity : (0 : ℝ) < 1 / 2) 1).const_mul
          (Real.sqrt (2 * Real.pi))⁻¹).mono' ?_ ?_
        · exact (continuous_gaussianPDFReal_std.smul continuous_id).aestronglyMeasurable
        · filter_upwards with y
          rw [norm_smul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 y), gaussianPDFReal_std,
            Real.norm_eq_abs, pow_one]
          have hre : -y ^ 2 / 2 = -(1 / 2 : ℝ) * y ^ 2 := by ring
          rw [hre]; exact le_of_eq (by ring)
      have h0 : ∫ y : ℝ, (y : ℂ) ∂(gaussianReal 0 1) = 0 := by
        have hreal : ∫ y : ℝ, y ∂(gaussianReal 0 1) = 0 := by
          simp
        have hc := Complex.ofRealCLM.integral_comp_comm hint_id
        change ∫ y : ℝ, (y : ℂ) ∂(gaussianReal 0 1) = ((∫ y : ℝ, y ∂(gaussianReal 0 1) : ℝ) : ℂ) at hc
        rw [hc, hreal, Complex.ofReal_zero]
      have hint_iy : Integrable (fun y : ℝ => Complex.I * (y : ℂ)) (gaussianReal 0 1) := by
        have h := (hint_pow 1).sub (integrable_const (x : ℂ))
        refine h.congr ?_
        filter_upwards with y
        simp only [Pi.sub_apply, pow_one]; ring
      rw [integral_add (integrable_const (x : ℂ)) hint_iy,
        integral_const, probReal_univ, one_smul, integral_const_mul, h0, mul_zero, add_zero]
    | n + 2 =>
      rw [hermite_succ_succ]
      simp only [map_sub, map_mul, Polynomial.aeval_X, map_natCast, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_natCast]
      rw [ih (n + 1) (by omega), ih n (by omega)]
      have hsplit : (fun y : ℝ => ((x : ℂ) + Complex.I * (y : ℂ)) ^ (n + 2)) =
          fun y : ℝ => (x : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ (n + 1) +
            Complex.I * ((y : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ (n + 1)) := by
        funext y; ring
      rw [hsplit]
      have hint_term1 : Integrable (fun y : ℝ => (x : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ (n + 1))
          (gaussianReal 0 1) := (hint_pow (n + 1)).const_mul _
      have hint_term2 : Integrable (fun y : ℝ => Complex.I * ((y : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ (n + 1)))
          (gaussianReal 0 1) := by
        have h := (hint_pow (n + 2)).sub hint_term1
        refine h.congr ?_
        filter_upwards with y
        simp only [Pi.sub_apply]; ring
      rw [integral_add hint_term1 hint_term2, integral_const_mul, integral_const_mul, hIBP n]
      ring_nf
      simp [Complex.I_sq]
      ring

/-- Exact polar radial Gaussian integral: `∫ r in Ioi 0, r^(2N+1) * exp(-r^2 / 2) = 2^N * N!`. -/
lemma integral_Ioi_pow_mul_exp_neg_half_sq (N : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * N + 1) * Real.exp (-r ^ 2 / 2) = 2 ^ N * (N.factorial : ℝ) := by
  induction N with
  | zero =>
    have hderiv : ∀ r ∈ Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (r ^ 1 * Real.exp (-r ^ 2 / 2)) r := by
      intro r _
      have hsq : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-r) r := by
        have h2 := (hasDerivAt_pow 2 r).neg.div_const 2
        refine h2.congr_deriv ?_; norm_num; ring
      have := hsq.exp.neg
      refine this.congr_deriv ?_
      ring
    have hcont : ContinuousWithinAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (Ici 0) 0 :=
      (Real.continuous_exp.comp (continuous_pow 2 |>.neg.div_const 2)).neg.continuousWithinAt
    have htend : Tendsto (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) atTop (nhds 0) := by
      have h := (tendsto_exp_neg_mul_sq_atTop (by positivity : (0 : ℝ) < 1 / 2)).neg
      rw [neg_zero] at h
      exact h.congr (fun t => by congr 2; ring)
    have hint : IntegrableOn (fun r : ℝ => r ^ 1 * Real.exp (-r ^ 2 / 2)) (Ioi 0) volume := by
      have h0 := (integrable_abs_pow_mul_exp_neg_sq (by positivity : (0 : ℝ) < 1 / 2) 1).integrableOn (s := Ioi 0)
      refine h0.congr_fun (fun r hr => ?_) measurableSet_Ioi
      dsimp only
      rw [abs_of_pos (mem_Ioi.mp hr)]
      congr 2; ring
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  | succ N ih =>
    have hderiv : ∀ r ∈ Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => -t ^ (2 * N + 2) * Real.exp (-t ^ 2 / 2))
          (r ^ (2 * (N + 1) + 1) * Real.exp (-r ^ 2 / 2) -
            (2 * N + 2 : ℝ) * (r ^ (2 * N + 1) * Real.exp (-r ^ 2 / 2))) r := by
      intro r _
      have hp : HasDerivAt (fun t : ℝ => -t ^ (2 * N + 2)) (-((2 * N + 2 : ℕ) : ℝ) * r ^ (2 * N + 1)) r :=
        ((hasDerivAt_pow (2 * N + 2) r).neg).congr_deriv (by rw [show 2 * N + 2 - 1 = 2 * N + 1 by omega]; ring)
      have hsq : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-r) r := by
        have h2 := (hasDerivAt_pow 2 r).neg.div_const 2
        refine h2.congr_deriv ?_; norm_num; ring
      have he := hsq.exp
      have hmul := hp.mul he
      refine hmul.congr_deriv ?_
      push_cast
      rw [show 2 * (N + 1) + 1 = (2 * N + 2) + 1 by omega, pow_succ]
      ring
    have hcont : ContinuousWithinAt (fun t : ℝ => -t ^ (2 * N + 2) * Real.exp (-t ^ 2 / 2)) (Ici 0) 0 :=
      ((continuous_pow (2 * N + 2)).neg.mul
        (Real.continuous_exp.comp (continuous_pow 2 |>.neg.div_const 2))).continuousWithinAt
    have htend : Tendsto (fun t : ℝ => -t ^ (2 * N + 2) * Real.exp (-t ^ 2 / 2)) atTop (nhds 0) := by
      refine squeeze_zero_norm (fun t => ?_) (tendsto_abs_pow_mul_exp_neg_sq_atTop
        (by positivity : (0 : ℝ) < 1 / 2) (2 * N + 2))
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow, abs_of_pos (Real.exp_pos _)]
      have hre : -t ^ 2 / 2 = -(1 / 2 : ℝ) * t ^ 2 := by ring
      rw [hre]
    have hint1 : IntegrableOn (fun r : ℝ => r ^ (2 * (N + 1) + 1) * Real.exp (-r ^ 2 / 2)) (Ioi 0) volume := by
      have h0 := (integrable_abs_pow_mul_exp_neg_sq (by positivity : (0 : ℝ) < 1 / 2) (2 * (N + 1) + 1)).integrableOn (s := Ioi 0)
      refine h0.congr_fun (fun r hr => ?_) measurableSet_Ioi
      dsimp only
      rw [abs_of_pos (mem_Ioi.mp hr)]; congr 2; ring
    have hint2 : IntegrableOn (fun r : ℝ => (2 * N + 2 : ℝ) * (r ^ (2 * N + 1) * Real.exp (-r ^ 2 / 2))) (Ioi 0) volume := by
      have h0 := ((integrable_abs_pow_mul_exp_neg_sq (by positivity : (0 : ℝ) < 1 / 2) (2 * N + 1)).const_mul
        (2 * N + 2 : ℝ)).integrableOn (s := Ioi 0)
      refine h0.congr_fun (fun r hr => ?_) measurableSet_Ioi
      dsimp only
      rw [abs_of_pos (mem_Ioi.mp hr)]; congr 3; ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hint1.sub hint2) htend
    simp only [zero_pow (by omega : 2 * N + 2 ≠ 0), neg_zero, zero_mul, sub_zero] at hftc
    rw [integral_sub hint1 hint2, integral_const_mul, sub_eq_zero] at hftc
    rw [hftc, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Exact 2D Gaussian polar moment: `E[(G^2 + G'^2)^N] = 2^N * N!`. -/
lemma integral_sq_add_sq_pow_gaussianReal (N : ℕ) :
    ∫ x : ℝ, (∫ y : ℝ, (x ^ 2 + y ^ 2) ^ N ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) =
      2 ^ N * (N.factorial : ℝ) := by
  have hpdf : ∀ x y : ℝ, gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y =
      (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
    intro x y
    rw [gaussianPDFReal_std, gaussianPDFReal_std]
    have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) := by ring
      _ = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
          rw [hsq, ← Real.exp_add]; congr 2; ring
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      (p.1 ^ 2 + p.2 ^ 2) ^ N * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) (volume.prod volume) := by
    have hbound : ∀ x y : ℝ, (x ^ 2 + y ^ 2) ^ N ≤ 2 ^ N * (x ^ (2 * N) + y ^ (2 * N)) := by
      intro x y
      have hmax : x ^ 2 + y ^ 2 ≤ 2 * max (x ^ 2) (y ^ 2) := by
        have := le_max_left (x ^ 2) (y ^ 2)
        have := le_max_right (x ^ 2) (y ^ 2)
        linarith
      calc (x ^ 2 + y ^ 2) ^ N ≤ (2 * max (x ^ 2) (y ^ 2)) ^ N :=
            pow_le_pow_left₀ (by positivity) hmax N
        _ = 2 ^ N * (max (x ^ 2) (y ^ 2)) ^ N := mul_pow _ _ _
        _ ≤ 2 ^ N * (x ^ (2 * N) + y ^ (2 * N)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total (x ^ 2) (y ^ 2) with h | h
            · rw [max_eq_right h, ← pow_mul]; linarith [pow_nonneg (sq_nonneg x) N, pow_mul x 2 N]
            · rw [max_eq_left h, ← pow_mul]; linarith [pow_nonneg (sq_nonneg y) N, pow_mul y 2 N]
    have h1 : Integrable (fun x : ℝ => |x| ^ (2 * N) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      integrable_abs_pow_mul_exp_neg_sq (by positivity) (2 * N)
    have h2 : Integrable (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have hdom : Integrable (fun p : ℝ × ℝ =>
        2 ^ N * ((|p.1| ^ (2 * N) * Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2)) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2) +
          Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * (|p.2| ^ (2 * N) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2))))
        (volume.prod volume) :=
      ((h1.mul_prod h2).add (h2.mul_prod h1)).const_mul (2 ^ N)
    refine hdom.mono' ?_ ?_
    · exact (((continuous_fst.pow 2 |>.add (continuous_snd.pow 2)).pow N).mul
        (Real.continuous_exp.comp (((continuous_fst.pow 2 |>.add (continuous_snd.pow 2)).neg).div_const 2))).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) N) (Real.exp_pos _).le)]
      have hexp : Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) =
          Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hx2 : |p.1| ^ (2 * N) = p.1 ^ (2 * N) := by rw [pow_mul, sq_abs, ← pow_mul]
      have hy2 : |p.2| ^ (2 * N) = p.2 ^ (2 * N) := by rw [pow_mul, sq_abs, ← pow_mul]
      rw [hexp, hx2, hy2]
      calc (p.1 ^ 2 + p.2 ^ 2) ^ N * (Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2))
          ≤ 2 ^ N * (p.1 ^ (2 * N) + p.2 ^ (2 * N)) *
            (Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2)) := by
            gcongr; exact hbound p.1 p.2
        _ = 2 ^ N * (p.1 ^ (2 * N) * Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2) +
            Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * (p.2 ^ (2 * N) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2))) := by
            ring
  -- Convert iterated Gaussian integral to 2D Lebesgue integral, then polar coordinates!
  calc ∫ x : ℝ, (∫ y : ℝ, (x ^ 2 + y ^ 2) ^ N ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1)
      = ∫ x : ℝ, gaussianPDFReal 0 1 x * (∫ y : ℝ, gaussianPDFReal 0 1 y * (x ^ 2 + y ^ 2) ^ N) := by
        rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
        congr 1; funext x
        rw [smul_eq_mul, integral_gaussianReal_eq_integral_smul one_ne_zero]
        simp_rw [smul_eq_mul]
    _ = ∫ x : ℝ, ∫ y : ℝ, (2 * Real.pi)⁻¹ * ((x ^ 2 + y ^ 2) ^ N * Real.exp (-(x ^ 2 + y ^ 2) / 2)) := by
        congr 1; funext x
        rw [← integral_const_mul]
        congr 1; funext y
        rw [← mul_assoc, hpdf x y]; ring
    _ = (2 * Real.pi)⁻¹ * ∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ^ N * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
        rw [← integral_prod _ (hprod_int.const_mul (2 * Real.pi)⁻¹), integral_const_mul]
        rfl
    _ = (2 * Real.pi)⁻¹ * ∫ p : ℝ × ℝ in polarCoord.target,
          p.1 • (((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ^ N *
            Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) / 2)) := by
        rw [integral_comp_polarCoord_symm (fun p : ℝ × ℝ =>
          (p.1 ^ 2 + p.2 ^ 2) ^ N * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))]
    _ = (2 * Real.pi)⁻¹ * ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          p.1 ^ (2 * N + 1) * Real.exp (-p.1 ^ 2 / 2) := by
        congr 1
        rw [polarCoord_target]
        refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p _ => ?_)
        simp only [polarCoord_symm_apply, smul_eq_mul]
        have hcs : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
          calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
              = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
            _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hcs, ← pow_mul, ← mul_assoc, ← pow_succ']
    _ = (2 * Real.pi)⁻¹ * ((∫ r in Ioi (0 : ℝ), r ^ (2 * N + 1) * Real.exp (-r ^ 2 / 2)) *
          (∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ))) := by
        congr 1
        have hpm := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          (f := fun r : ℝ => r ^ (2 * N + 1) * Real.exp (-r ^ 2 / 2))
          (g := fun _θ : ℝ => (1 : ℝ)) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
        simpa [Measure.volume_eq_prod] using hpm
    _ = 2 ^ N * (N.factorial : ℝ) := by
        rw [integral_Ioi_pow_mul_exp_neg_half_sq, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
          ENNReal.toReal_ofReal (by positivity)]
        field_simp [Real.pi_pos.ne']

/-- Sharp moment bound: `E[|H_{2k}(G)|^m] ≤ (2^k / √((2k)!))^m * (k * m)!`. -/
lemma moment_abs_bound (k m : ℕ) :
    ∫ x : ℝ, |OMA.S_mo_507347.H (2 * k) x| ^ m ∂(gaussianReal 0 1) ≤
      (2 ^ k / Real.sqrt ((2 * k).factorial : ℝ)) ^ m * ((k * m).factorial : ℝ) := by
  have hsqf_pos : 0 < Real.sqrt ((2 * k).factorial : ℝ) := by positivity
  have hH_eq : ∀ x : ℝ, |OMA.S_mo_507347.H (2 * k) x| ^ m =
      (Real.sqrt ((2 * k).factorial : ℝ))⁻¹ ^ m *
        |(Polynomial.aeval x (Polynomial.hermite (2 * k)) : ℝ)| ^ m := by
    intro x
    simp only [OMA.S_mo_507347.H, div_eq_inv_mul, abs_mul, abs_inv, abs_of_pos hsqf_pos, mul_pow]
  simp_rw [hH_eq, integral_const_mul]
  rw [div_eq_inv_mul, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← pow_mul]
  -- Now prove ∫ x, |He_{2k}(x)|^m dγ ≤ 2^(k*m) * (k*m)!
  cases m with
  | zero => simp
  | succ m =>
    have hpoint : ∀ x : ℝ, |(Polynomial.aeval x (Polynomial.hermite (2 * k)) : ℝ)| ^ (m + 1) ≤
        ∫ y : ℝ, (x ^ 2 + y ^ 2) ^ (k * (m + 1)) ∂(gaussianReal 0 1) := by
      intro x
      have h1 : |(Polynomial.aeval x (Polynomial.hermite (2 * k)) : ℝ)| ≤
          ∫ y : ℝ, (x ^ 2 + y ^ 2) ^ k ∂(gaussianReal 0 1) := by
        have hrep := hermite_aeval_eq_integral (2 * k) x
        calc |(Polynomial.aeval x (Polynomial.hermite (2 * k)) : ℝ)|
            = ‖((Polynomial.aeval x (Polynomial.hermite (2 * k)) : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs]
          _ = ‖∫ y : ℝ, ((x : ℂ) + Complex.I * (y : ℂ)) ^ (2 * k) ∂(gaussianReal 0 1)‖ := by
              rw [hrep]
          _ ≤ ∫ y : ℝ, ‖((x : ℂ) + Complex.I * (y : ℂ)) ^ (2 * k)‖ ∂(gaussianReal 0 1) :=
              norm_integral_le_integral_norm _
          _ = ∫ y : ℝ, (x ^ 2 + y ^ 2) ^ k ∂(gaussianReal 0 1) := by
              congr 1; funext y
              rw [norm_pow, pow_mul]
              congr 1
              rw [Complex.sq_norm, Complex.normSq_apply]
              simp [sq]
      have hint_sq : ∀ N : ℕ, Integrable (fun y : ℝ => (x ^ 2 + y ^ 2) ^ N) (gaussianReal 0 1) := by
        intro N
        rw [integrable_gaussianReal_iff_mul_pdf]
        have hdom := ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).const_mul
          ((Real.sqrt (2 * Real.pi))⁻¹ * 2 ^ N * x ^ (2 * N))).add
          ((integrable_abs_pow_mul_exp_neg_sq (by positivity : (0 : ℝ) < 1 / 2) (2 * N)).const_mul
          ((Real.sqrt (2 * Real.pi))⁻¹ * 2 ^ N))
        refine hdom.mono' ?_ ?_
        · exact (continuous_gaussianPDFReal_std.smul
            ((continuous_const.add (continuous_pow 2)).pow N)).aestronglyMeasurable
        · filter_upwards with y
          rw [norm_smul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 y), gaussianPDFReal_std,
            Real.norm_of_nonneg (pow_nonneg (by positivity) N)]
          have hre : -y ^ 2 / 2 = -(1 / 2 : ℝ) * y ^ 2 := by ring
          rw [hre]
          have hmax : x ^ 2 + y ^ 2 ≤ 2 * max (x ^ 2) (y ^ 2) := by
            have := le_max_left (x ^ 2) (y ^ 2)
            have := le_max_right (x ^ 2) (y ^ 2)
            linarith
          have hb : (x ^ 2 + y ^ 2) ^ N ≤ 2 ^ N * (x ^ (2 * N) + |y| ^ (2 * N)) := by
            calc (x ^ 2 + y ^ 2) ^ N ≤ (2 * max (x ^ 2) (y ^ 2)) ^ N :=
                  pow_le_pow_left₀ (by positivity) hmax N
              _ = 2 ^ N * (max (x ^ 2) (y ^ 2)) ^ N := mul_pow _ _ _
              _ ≤ 2 ^ N * (x ^ (2 * N) + |y| ^ (2 * N)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  have hy2 : |y| ^ (2 * N) = (y ^ 2) ^ N := by rw [pow_mul, sq_abs]
                  rw [hy2, pow_mul]
                  rcases le_total (x ^ 2) (y ^ 2) with h | h
                  · rw [max_eq_right h]; linarith [pow_nonneg (sq_nonneg x) N]
                  · rw [max_eq_left h]; linarith [pow_nonneg (sq_nonneg y) N]
          calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * y ^ 2) * (x ^ 2 + y ^ 2) ^ N
              ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * y ^ 2) *
                (2 ^ N * (x ^ (2 * N) + |y| ^ (2 * N))) := by gcongr
            _ = (Real.sqrt (2 * Real.pi))⁻¹ * 2 ^ N * x ^ (2 * N) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) +
                (Real.sqrt (2 * Real.pi))⁻¹ * 2 ^ N * (|y| ^ (2 * N) * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
                ring
      have h2 : (∫ y : ℝ, (x ^ 2 + y ^ 2) ^ k ∂(gaussianReal 0 1)) ^ (m + 1) ≤
          ∫ y : ℝ, ((x ^ 2 + y ^ 2) ^ k) ^ (m + 1) ∂(gaussianReal 0 1) := by
        exact (convexOn_pow (m + 1)).map_integral_le
          (continuous_pow (m + 1)).continuousOn isClosed_Ici
          (ae_of_all _ fun y => pow_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2 + y ^ 2) k)
          (hint_sq k)
          (by simpa only [Function.comp_def, ← pow_mul] using hint_sq (k * (m + 1)))
      calc |(Polynomial.aeval x (Polynomial.hermite (2 * k)) : ℝ)| ^ (m + 1)
          ≤ (∫ y : ℝ, (x ^ 2 + y ^ 2) ^ k ∂(gaussianReal 0 1)) ^ (m + 1) :=
            pow_le_pow_left₀ (abs_nonneg _) h1 (m + 1)
        _ ≤ ∫ y : ℝ, ((x ^ 2 + y ^ 2) ^ k) ^ (m + 1) ∂(gaussianReal 0 1) := h2
        _ = ∫ y : ℝ, (x ^ 2 + y ^ 2) ^ (k * (m + 1)) ∂(gaussianReal 0 1) := by
            simp_rw [← pow_mul]
    have hint_lhs : Integrable (fun x : ℝ =>
        |(Polynomial.aeval x (Polynomial.hermite (2 * k)) : ℝ)| ^ (m + 1)) (gaussianReal 0 1) := by
      rw [integrable_gaussianReal_iff_mul_pdf]
      obtain ⟨C, hC⟩ := aeval_int_poly_bound (Polynomial.hermite (2 * k))
      have hC0 : 0 ≤ C := by
        have := hC 0
        have h0 : 0 ≤ |(Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * k)) : ℝ)| := abs_nonneg _
        have h1 : (0 : ℝ) < 1 + |(0 : ℝ)| ^ (Polynomial.hermite (2 * k)).natDegree := by positivity
        nlinarith
      have hdeg : (Polynomial.hermite (2 * k)).natDegree = 2 * k := Polynomial.natDegree_hermite
      rw [hdeg] at hC
      have hdom := ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).add
        (integrable_abs_pow_mul_exp_neg_sq (by positivity : (0 : ℝ) < 1 / 2) (2 * k * (m + 1)))).const_mul
        ((Real.sqrt (2 * Real.pi))⁻¹ * (C ^ (m + 1) * 2 ^ (m + 1)))
      refine hdom.mono' ?_ ?_
      · exact (continuous_gaussianPDFReal_std.smul
          ((aeval_int_poly_continuous _).abs.pow (m + 1))).aestronglyMeasurable
      · filter_upwards with x
        rw [norm_smul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_std,
          Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        have hre : -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
        rw [hre]
        have hpow_le : (1 + |x| ^ (2 * k)) ^ (m + 1) ≤ 2 ^ (m + 1) * (1 + |x| ^ (2 * k * (m + 1))) := by
          have hmax : 1 + |x| ^ (2 * k) ≤ 2 * max 1 (|x| ^ (2 * k)) := by
            have := le_max_left (1 : ℝ) (|x| ^ (2 * k))
            have := le_max_right (1 : ℝ) (|x| ^ (2 * k))
            linarith
          calc (1 + |x| ^ (2 * k)) ^ (m + 1) ≤ (2 * max 1 (|x| ^ (2 * k))) ^ (m + 1) :=
                pow_le_pow_left₀ (by positivity) hmax (m + 1)
            _ = 2 ^ (m + 1) * (max 1 (|x| ^ (2 * k))) ^ (m + 1) := mul_pow _ _ _
            _ ≤ 2 ^ (m + 1) * (1 + |x| ^ (2 * k * (m + 1))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases le_total 1 (|x| ^ (2 * k)) with h | h
                · rw [max_eq_right h, ← pow_mul]; linarith
                · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg x) (2 * k * (m + 1))]
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
              |(Polynomial.aeval x (Polynomial.hermite (2 * k)) : ℝ)| ^ (m + 1)
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
              (C * (1 + |x| ^ (2 * k))) ^ (m + 1) := by
              gcongr; exact hC x
          _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
              (C ^ (m + 1) * (1 + |x| ^ (2 * k)) ^ (m + 1)) := by rw [mul_pow]
          _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
              (C ^ (m + 1) * (2 ^ (m + 1) * (1 + |x| ^ (2 * k * (m + 1))))) := by gcongr
          _ = (Real.sqrt (2 * Real.pi))⁻¹ * (C ^ (m + 1) * 2 ^ (m + 1)) *
              (Real.exp (-(1 / 2 : ℝ) * x ^ 2) +
                |x| ^ (2 * k * (m + 1)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by ring
    have hint_rhs : Integrable (fun x : ℝ =>
        ∫ y : ℝ, (x ^ 2 + y ^ 2) ^ (k * (m + 1)) ∂(gaussianReal 0 1)) (gaussianReal 0 1) := by
      have hN := k * (m + 1)
      have hprod : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) ^ (k * (m + 1)))
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        have h1 : Integrable (fun x : ℝ => x ^ (2 * (k * (m + 1)))) (gaussianReal 0 1) := by
          rw [integrable_gaussianReal_iff_mul_pdf]
          refine ((integrable_abs_pow_mul_exp_neg_sq (by positivity : (0 : ℝ) < 1 / 2)
            (2 * (k * (m + 1)))).const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono' ?_ ?_
          · exact (continuous_gaussianPDFReal_std.smul (continuous_pow _)).aestronglyMeasurable
          · filter_upwards with x
            rw [norm_smul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_std,
              Real.norm_eq_abs, abs_pow]
            have hre : -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
            rw [hre]; exact le_of_eq (by ring)
        have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
        refine (((h1.mul_prod h2).add (h2.mul_prod h1)).const_mul (2 ^ (k * (m + 1)))).mono' ?_ ?_
        · exact ((continuous_fst.pow 2 |>.add (continuous_snd.pow 2)).pow _).aestronglyMeasurable
        · filter_upwards with p
          rw [Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
          have hmax : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * max (p.1 ^ 2) (p.2 ^ 2) := by
            have := le_max_left (p.1 ^ 2) (p.2 ^ 2)
            have := le_max_right (p.1 ^ 2) (p.2 ^ 2)
            linarith
          calc (p.1 ^ 2 + p.2 ^ 2) ^ (k * (m + 1))
              ≤ (2 * max (p.1 ^ 2) (p.2 ^ 2)) ^ (k * (m + 1)) :=
                pow_le_pow_left₀ (by positivity) hmax _
            _ = 2 ^ (k * (m + 1)) * (max (p.1 ^ 2) (p.2 ^ 2)) ^ (k * (m + 1)) := mul_pow _ _ _
            _ ≤ 2 ^ (k * (m + 1)) * (p.1 ^ (2 * (k * (m + 1))) * 1 + 1 * p.2 ^ (2 * (k * (m + 1)))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                simp only [mul_one, one_mul]
                rcases le_total (p.1 ^ 2) (p.2 ^ 2) with h | h
                · rw [max_eq_right h, ← pow_mul]; linarith [pow_nonneg (sq_nonneg p.1) (k * (m + 1)), pow_mul p.1 2 (k * (m + 1))]
                · rw [max_eq_left h, ← pow_mul]; linarith [pow_nonneg (sq_nonneg p.2) (k * (m + 1)), pow_mul p.2 2 (k * (m + 1))]
      exact hprod.integral_prod_left
    calc ∫ x : ℝ, |(Polynomial.aeval x (Polynomial.hermite (2 * k)) : ℝ)| ^ (m + 1) ∂(gaussianReal 0 1)
        ≤ ∫ x : ℝ, (∫ y : ℝ, (x ^ 2 + y ^ 2) ^ (k * (m + 1)) ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) :=
          integral_mono hint_lhs hint_rhs hpoint
      _ = 2 ^ (k * (m + 1)) * ((k * (m + 1)).factorial : ℝ) :=
          integral_sq_add_sq_pow_gaussianReal (k * (m + 1))

/-! ### Section 2: Mittag-Leffler `E_k`, tail root `w(z)`, and fixed ray angles `θ_j` -/

noncomputable def E_k (k : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, z ^ m / ((k * m).factorial : ℂ)

lemma E_k_summable {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    Summable (fun m : ℕ => z ^ m / ((k * m).factorial : ℂ)) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) (fun m => ?_)
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hle : m.factorial ≤ (k * m).factorial :=
    Nat.factorial_le (Nat.le_mul_of_pos_left m hk)
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) m) (by positivity) (by exact_mod_cast hle)

lemma E_k_differentiable {k : ℕ} (hk : 1 ≤ k) : Differentiable ℂ (E_k k) := by
  intro z₀
  have hball : DifferentiableOn ℂ (E_k k) (Metric.ball (0 : ℂ) (‖z₀‖ + 1)) := by
    have hunif : TendstoUniformlyOn
        (fun N : ℕ => fun z : ℂ => ∑ m ∈ Finset.range N, z ^ m / ((k * m).factorial : ℂ))
        (E_k k) atTop (Metric.ball (0 : ℂ) (‖z₀‖ + 1)) := by
      refine tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial (‖z₀‖ + 1)) (fun m z hz => ?_)
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have hle : m.factorial ≤ (k * m).factorial :=
        Nat.factorial_le (Nat.le_mul_of_pos_left m hk)
      calc ‖z‖ ^ m / ((k * m).factorial : ℝ)
          ≤ (‖z₀‖ + 1) ^ m / ((k * m).factorial : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz.le m) (by positivity)
        _ ≤ (‖z₀‖ + 1) ^ m / (m.factorial : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hle)
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn ?_ Metric.isOpen_ball
    exact Eventually.of_forall fun N => (Differentiable.fun_sum fun m _ =>
      (differentiable_pow m).div_const _).differentiableOn
  exact hball.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

noncomputable def alpha (k : ℕ) (j : Fin k) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi * (2 * (j.val : ℝ) + 1) / (k : ℝ) : ℝ) : ℂ))

lemma E_k_neg_pow {k : ℕ} (hk : 1 ≤ k) (w : ℂ) :
    E_k k (-(w ^ k)) = ((k : ℂ)⁻¹) * ∑ j : Fin k, Complex.exp (alpha k j * w) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ j : Fin k, Complex.exp (alpha k j * w) =
      ∑' r : ℕ, (alpha k j * w) ^ r / (r.factorial : ℂ) := by
    intro j
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp_rw [hexp]
  have hsum : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      Summable (fun r : ℕ => (alpha k j * w) ^ r / (r.factorial : ℂ)) := fun j _ =>
    Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖alpha k j * w‖)
      (fun r => by rw [norm_div, norm_pow, Complex.norm_natCast])
  rw [← Summable.tsum_finsetSum hsum]
  rw [← tsum_mul_left]
  -- Compute inner finite sum over Fin k for each r : ℕ
  let α₀ : ℂ := Complex.exp (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ))
  let ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ))
  have hαj : ∀ j : Fin k, alpha k j = α₀ * ω ^ j.val := by
    intro j
    dsimp [alpha, α₀, ω]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hα0k : α₀ ^ k = -1 := by
    dsimp [α₀]
    rw [← Complex.exp_nat_mul]
    have harg : (k : ℂ) * (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) = Real.pi * Complex.I := by
      push_cast
      field_simp [hk0]
    rw [harg, Complex.exp_pi_mul_I]
  have hωk : ω ^ k = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (k : ℂ) * (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ)) = 2 * Real.pi * Complex.I := by
      push_cast
      field_simp [hk0]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hinner : ∀ r : ℕ, (k : ℂ)⁻¹ * ∑ j : Fin k, (alpha k j * w) ^ r / (r.factorial : ℂ) =
      if k ∣ r then (-1 : ℂ) ^ (r / k) * w ^ r / (r.factorial : ℂ) else 0 := by
    intro r
    have hfactor : ∑ j : Fin k, (alpha k j * w) ^ r / (r.factorial : ℂ) =
        (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * ∑ j ∈ Finset.range k, (ω ^ r) ^ j := by
      calc ∑ j : Fin k, (alpha k j * w) ^ r / (r.factorial : ℂ)
          = ∑ j : Fin k, (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * (ω ^ r) ^ j.val := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hαj j, mul_pow, mul_pow, ← pow_mul, mul_comm j.val r, pow_mul]
            ring
        _ = (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * ∑ j : Fin k, (ω ^ r) ^ j.val := by
            rw [← Finset.mul_sum]
        _ = (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * ∑ j ∈ Finset.range k, (ω ^ r) ^ j := by
            rw [Fin.sum_univ_eq_sum_range]
    rw [hfactor]
    split_ifs with hdvd
    · obtain ⟨m, rfl⟩ := hdvd
      have hωr : ω ^ (k * m) = 1 := by rw [pow_mul, hωk, one_pow]
      have hαr : α₀ ^ (k * m) = (-1 : ℂ) ^ m := by rw [pow_mul, hα0k]
      rw [hωr, hαr, Nat.mul_div_cancel_left m hk]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      field_simp [hk0]
    · have hωne : ω ^ r ≠ 1 := by
        intro h1
        dsimp [ω] at h1
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have hEqC : ((r : ℂ) / (k : ℂ)) = (n : ℂ) := by
          have h2 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
          have : ((r : ℂ) / (k : ℂ)) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
            calc ((r : ℂ) / (k : ℂ)) * (2 * Real.pi * Complex.I)
                = (r : ℂ) * (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ)) := by
                  push_cast; ring
              _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          exact mul_right_cancel₀ h2 this
        have hEqZ : (r : ℤ) = (k : ℤ) * n := by
          have hC : (r : ℂ) = (k : ℂ) * (n : ℂ) := by
            rwa [div_eq_iff hk0, mul_comm] at hEqC
          exact_mod_cast hC
        have hn0 : 0 ≤ n := by nlinarith
        lift n to ℕ using hn0
        exact hdvd ⟨n, by exact_mod_cast hEqZ⟩
      have hgeom : ∑ j ∈ Finset.range k, (ω ^ r) ^ j = 0 := by
        have hmul := geom_sum_mul (ω ^ r) k
        have hpow : (ω ^ r) ^ k = 1 := by rw [← pow_mul, mul_comm r k, pow_mul, hωk, one_pow]
        rw [hpow, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hωne)
      rw [hgeom, mul_zero, mul_zero]
  simp_rw [hinner]
  dsimp [E_k]
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun m => k * m.1) ?_ ?_ ?_
  · intro m₁ m₂ h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hk h)
  · intro r hr
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hr
    obtain ⟨hdvd, hne⟩ := hr
    obtain ⟨m, rfl⟩ := hdvd
    refine ⟨⟨m, ?_⟩, rfl⟩
    simp only [Function.mem_support, ne_eq]
    intro hzero
    apply hne
    rw [Nat.mul_div_cancel_left m hk]
    rw [show (-w ^ k) ^ m = (-1 : ℂ) ^ m * (w ^ k) ^ m by rw [← mul_pow, neg_one_mul],
      ← pow_mul] at hzero
    exact hzero
  · intro m
    rw [if_pos (dvd_mul_right k m.1), Nat.mul_div_cancel_left m.1 hk]
    rw [show (-w ^ k) ^ m.1 = (-1 : ℂ) ^ m.1 * (w ^ k) ^ m.1 by rw [← mul_pow, neg_one_mul],
      pow_mul]

noncomputable def phi (k : ℕ) (j : Fin k) : ℝ :=
  let p := Real.pi * (2 * (j.val : ℝ) + 1) / (k : ℝ)
  if p ≤ Real.pi then p else p - 2 * Real.pi

lemma exp_I_phi (k : ℕ) (j : Fin k) :
    Complex.exp (Complex.I * (phi k j : ℂ)) = alpha k j := by
  dsimp [phi, alpha]
  split_ifs with h
  · rfl
  · push_cast
    rw [mul_sub, Complex.exp_sub]
    have h2pi : Complex.exp (Complex.I * (2 * Real.pi)) = 1 := by
      rw [mul_comm]; exact Complex.exp_two_pi_mul_I
    rw [h2pi, div_one]

lemma phi_bounds {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    Real.pi / (k : ℝ) ≤ |phi k j| ∧ |phi k j| ≤ Real.pi := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hjlt : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  dsimp [phi]
  split_ifs with h
  · have hp0 : 0 ≤ Real.pi * (2 * (j.val : ℝ) + 1) / (k : ℝ) := by positivity
    rw [abs_of_nonneg hp0]
    refine ⟨?_, h⟩
    rw [div_le_div_iff_of_pos_right hkpos]
    nlinarith [Real.pi_pos]
  · push Not at h
    have hp_le : Real.pi * (2 * (j.val : ℝ) + 1) / (k : ℝ) ≤ 2 * Real.pi - Real.pi / (k : ℝ) := by
      rw [show 2 * Real.pi - Real.pi / (k : ℝ) = Real.pi * (2 * (k : ℝ) - 1) / (k : ℝ) by
        field_simp [hkpos.ne']]
      rw [div_le_div_iff_of_pos_right hkpos]
      nlinarith [Real.pi_pos]
    have hneg : Real.pi * (2 * (j.val : ℝ) + 1) / (k : ℝ) - 2 * Real.pi < 0 := by
      have : Real.pi / (k : ℝ) > 0 := by positivity
      linarith
    rw [abs_of_neg hneg]
    constructor <;> linarith

noncomputable def theta (k : ℕ) (j : Fin k) : ℝ :=
  if 2 * Real.pi / 3 ≤ |phi k j| then 0
  else if 0 < phi k j then Real.pi / 4 - phi k j / 4
  else -Real.pi / 4 - phi k j / 4

noncomputable def c_k (k : ℕ) : ℝ := Real.sin (Real.pi / (2 * (k : ℝ)))

lemma c_k_pos {k : ℕ} (hk : 3 ≤ k) : 0 < c_k k := by
  dsimp [c_k]
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : (2 : ℝ) * (k : ℝ) > 1 := by linarith
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])

lemma c_k_le_half {k : ℕ} (hk : 3 ≤ k) : c_k k ≤ 1 / 2 := by
  dsimp [c_k]
  rw [← Real.sin_pi_div_six]
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (k : ℝ)) by positivity]
  · linarith [Real.pi_pos]
  · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]

lemma theta_abs_lt {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    |theta k j| ≤ Real.pi / 4 - Real.pi / (4 * (k : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := phi_bounds hk j
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  dsimp [theta]
  split_ifs with h1 h2
  · rw [abs_zero]
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  · rw [abs_of_pos h2] at hlo hhi h1
    push Not at h1
    have hpos : 0 < Real.pi / 4 - phi k j / 4 := by linarith
    rw [abs_of_pos hpos]
    have : Real.pi / (4 * (k : ℝ)) = (Real.pi / (k : ℝ)) / 4 := by ring
    linarith
  · push Not at h1 h2
    have hneg : phi k j < 0 := by
      have : phi k j ≠ 0 := by intro h0; rw [h0, abs_zero] at hlo; linarith [show (0 : ℝ) < Real.pi / (k : ℝ) by positivity]
      exact lt_of_le_of_ne h2 this
    rw [abs_of_neg hneg] at hlo hhi h1
    have htneg : -Real.pi / 4 - phi k j / 4 < 0 := by linarith
    rw [abs_of_neg htneg]
    have : Real.pi / (4 * (k : ℝ)) = (Real.pi / (k : ℝ)) / 4 := by ring
    linarith

lemma cos_two_s_ge_c_k {k : ℕ} (hk : 3 ≤ k) (j : Fin k) {s : ℝ}
    (hs : |s| ≤ |theta k j|) : c_k k ≤ Real.cos (2 * s) := by
  have ht := theta_abs_lt hk j
  have h2s : |2 * s| ≤ Real.pi / 2 - Real.pi / (2 * (k : ℝ)) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have : Real.pi / 2 - Real.pi / (2 * (k : ℝ)) = 2 * (Real.pi / 4 - Real.pi / (4 * (k : ℝ))) := by ring
    linarith
  have hcos_eq : c_k k = Real.cos (Real.pi / 2 - Real.pi / (2 * (k : ℝ))) := by
    dsimp [c_k]
    rw [Real.cos_pi_div_two_sub]
  rw [hcos_eq, ← Real.cos_abs (2 * s)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
  · have : 0 < Real.pi / (2 * (k : ℝ)) := by positivity
    linarith [Real.pi_pos]
  · exact h2s

lemma cos_two_theta_add_phi_le {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    Real.cos (2 * theta k j + phi k j) ≤ -c_k k := by
  obtain ⟨hlo, hhi⟩ := phi_bounds hk j
  have hck := c_k_le_half hk
  dsimp [theta]
  split_ifs with h1 h2
  · rw [mul_zero, zero_add, ← Real.cos_abs (phi k j)]
    have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hle : Real.cos |phi k j| ≤ Real.cos (2 * Real.pi / 3) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hhi h1
    linarith
  · rw [abs_of_pos h2] at hlo hhi h1
    push Not at h1
    have heq : 2 * (Real.pi / 4 - phi k j / 4) + phi k j = phi k j / 2 + Real.pi / 2 := by ring
    rw [heq, Real.cos_add_pi_div_two]
    have hsin : Real.sin (Real.pi / (2 * (k : ℝ))) ≤ Real.sin (phi k j / 2) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (k : ℝ)) by positivity]
      · linarith [Real.pi_pos]
      · have : Real.pi / (2 * (k : ℝ)) = (Real.pi / (k : ℝ)) / 2 := by ring
        linarith
    dsimp [c_k]; linarith
  · push Not at h1 h2
    have hneg : phi k j < 0 := by
      have : phi k j ≠ 0 := by intro h0; rw [h0, abs_zero] at hlo; linarith [show (0 : ℝ) < Real.pi / (k : ℝ) by positivity]
      exact lt_of_le_of_ne h2 this
    rw [abs_of_neg hneg] at hlo hhi h1
    have heq : 2 * (-Real.pi / 4 - phi k j / 4) + phi k j = -((-phi k j) / 2 + Real.pi / 2) := by ring
    rw [heq, Real.cos_neg, Real.cos_add_pi_div_two]
    have hsin : Real.sin (Real.pi / (2 * (k : ℝ))) ≤ Real.sin ((-phi k j) / 2) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (k : ℝ)) by positivity]
      · linarith [Real.pi_pos]
      · have : Real.pi / (2 * (k : ℝ)) = (Real.pi / (k : ℝ)) / 2 := by ring
        linarith
    dsimp [c_k]; linarith

/-! ### Section 2b: Tail root `w(z)` and decay bounds on rotated rays -/

noncomputable def He_C (k : ℕ) (z : ℂ) : ℂ :=
  Polynomial.aeval z (Polynomial.hermite (2 * k))

noncomputable def H_C (k : ℕ) (z : ℂ) : ℂ :=
  He_C k z / (Real.sqrt ((2 * k).factorial : ℝ) : ℂ)

lemma H_C_ofReal (k : ℕ) (x : ℝ) :
    H_C k (x : ℂ) = (OMA.S_mo_507347.H (2 * k) x : ℂ) := by
  simp only [H_C, He_C, OMA.S_mo_507347.H, Complex.ofReal_div]
  congr 1
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [zsmul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_pow]

lemma H_C_neg (k : ℕ) (z : ℂ) : H_C k (-z) = H_C k z := by
  simp only [H_C, He_C, aeval_hermite_even_neg]

noncomputable def coeffSum (k : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (2 * k), |((Polynomial.hermite (2 * k)).coeff d : ℝ)|

lemma coeffSum_nonneg (k : ℕ) : 0 ≤ coeffSum k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma He_C_div_pow_sub_one_le (k : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖He_C k z / z ^ (2 * k) - 1‖ ≤ coeffSum k / ‖z‖ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hzpow0 : z ^ (2 * k) ≠ 0 := pow_ne_zero _ hz0
  have hHe : He_C k z = z ^ (2 * k) +
      ∑ d ∈ Finset.range (2 * k), (((Polynomial.hermite (2 * k)).coeff d : ℝ) : ℂ) * z ^ d := by
    dsimp [He_C]
    rw [Polynomial.aeval_eq_sum_range, Polynomial.natDegree_hermite, Finset.sum_range_succ,
      Polynomial.coeff_hermite_self, one_zsmul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [zsmul_eq_mul]
  have hsub : He_C k z / z ^ (2 * k) - 1 =
      ∑ d ∈ Finset.range (2 * k),
        (((Polynomial.hermite (2 * k)).coeff d : ℝ) : ℂ) * z ^ d / z ^ (2 * k) := by
    rw [hHe, add_div, div_self hzpow0, add_sub_cancel_left, Finset.sum_div]
  rw [hsub]
  calc ‖∑ d ∈ Finset.range (2 * k),
        (((Polynomial.hermite (2 * k)).coeff d : ℝ) : ℂ) * z ^ d / z ^ (2 * k)‖
      ≤ ∑ d ∈ Finset.range (2 * k),
        ‖(((Polynomial.hermite (2 * k)).coeff d : ℝ) : ℂ) * z ^ d / z ^ (2 * k)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.range (2 * k), |((Polynomial.hermite (2 * k)).coeff d : ℝ)| / ‖z‖ := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdlt : d < 2 * k := Finset.mem_range.mp hd
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_pow, mul_div_assoc]
        have hpow : ‖z‖ ^ d / ‖z‖ ^ (2 * k) ≤ 1 / ‖z‖ := by
          rw [div_le_div_iff₀ (by positivity) (by linarith), one_mul, ← pow_succ]
          exact pow_le_pow_right₀ hz (by omega)
        calc |((Polynomial.hermite (2 * k)).coeff d : ℝ)| * (‖z‖ ^ d / ‖z‖ ^ (2 * k))
            ≤ |((Polynomial.hermite (2 * k)).coeff d : ℝ)| * (1 / ‖z‖) :=
              mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
          _ = |((Polynomial.hermite (2 * k)).coeff d : ℝ)| / ‖z‖ := by ring
    _ = coeffSum k / ‖z‖ := by rw [← Finset.sum_div]; rfl

noncomputable def R_rad (k : ℕ) : ℝ :=
  max 4 (64 * (coeffSum k + 1) / c_k k)

lemma R_rad_ge_four (k : ℕ) : 4 ≤ R_rad k := le_max_left _ _

lemma R_rad_pos (k : ℕ) : 0 < R_rad k := lt_of_lt_of_le (by norm_num) (R_rad_ge_four k)

/-- Elementary complex log bound on `B(1, 1/2)`: `‖log q‖ ≤ 6 * ‖q - 1‖`. -/
lemma norm_complex_log_le_of_dist_one {q : ℂ} (hq : ‖q - 1‖ ≤ 1 / 2) :
    ‖Complex.log q‖ ≤ 6 * ‖q - 1‖ := by
  have hre_ge : 1 / 2 ≤ q.re := by
    have h1 : |q.re - 1| ≤ ‖q - 1‖ := by
      simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (q - 1)
    have h2 := (abs_le.mp (h1.trans hq)).1
    linarith
  have hnorm_ge : 1 / 2 ≤ ‖q‖ := hre_ge.trans (Complex.re_le_norm q)
  have hnorm_pos : 0 < ‖q‖ := by linarith
  have hq0 : q ≠ 0 := norm_pos_iff.mp hnorm_pos
  have hnorm_sub : |‖q‖ - 1| ≤ ‖q - 1‖ := by
    simpa using abs_norm_sub_norm_le q 1
  have hlog_re : |Real.log ‖q‖| ≤ 2 * ‖q - 1‖ := by
    rw [abs_le]
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hnorm_pos)
      rw [Real.log_inv] at h1
      have h2 : ‖q‖⁻¹ - 1 = (1 - ‖q‖) / ‖q‖ := by field_simp [hnorm_pos.ne']
      rw [h2] at h1
      have h3 : (1 - ‖q‖) / ‖q‖ ≤ 2 * |‖q‖ - 1| := by
        rw [div_le_iff₀ hnorm_pos]
        have hab : 1 - ‖q‖ ≤ |‖q‖ - 1| := by
          rw [abs_sub_comm]; exact le_abs_self _
        nlinarith [abs_nonneg (‖q‖ - 1)]
      linarith
    · have h1 := Real.log_le_sub_one_of_pos hnorm_pos
      have h2 : ‖q‖ - 1 ≤ |‖q‖ - 1| := le_abs_self _
      linarith [norm_nonneg (q - 1)]
  have harg : |q.arg| ≤ 4 * ‖q - 1‖ := by
    have harg_lt : |q.arg| < Real.pi / 2 := by
      have hcos_pos : 0 < Real.cos q.arg := by
        rw [Complex.cos_arg hq0]
        exact div_pos (by linarith) hnorm_pos
      have hle_pi := Complex.neg_pi_lt_arg q
      have hge_pi := Complex.arg_le_pi q
      by_contra hnot
      push Not at hnot
      rw [le_abs] at hnot
      rcases hnot with h1 | h2
      · have : Real.cos q.arg ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)
        linarith
      · have h1 : Real.pi / 2 ≤ -q.arg := by linarith
        have : Real.cos (-q.arg) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)
        rw [Real.cos_neg] at this
        linarith
    have hsin : 2 / Real.pi * |q.arg| ≤ Real.sin |q.arg| :=
      Real.mul_le_sin (abs_nonneg _) harg_lt.le
    have hsin_eq : Real.sin |q.arg| = |q.im| / ‖q‖ := by
      have habs : Real.sin |q.arg| = |Real.sin q.arg| := by
        rcases le_total 0 q.arg with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (Complex.arg_le_pi q))]
        · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (Complex.neg_pi_lt_arg q).le)]
      rw [habs, Complex.sin_arg, abs_div, abs_of_pos hnorm_pos]
    rw [hsin_eq] at hsin
    have him : |q.im| ≤ ‖q - 1‖ := by
      simpa [Complex.sub_im, Complex.one_im] using Complex.abs_im_le_norm (q - 1)
    have hdiv : |q.im| / ‖q‖ ≤ 2 * ‖q - 1‖ := by
      calc |q.im| / ‖q‖ ≤ ‖q - 1‖ / (1 / 2) :=
            div_le_div₀ (norm_nonneg _) him (by norm_num) hnorm_ge
        _ = 2 * ‖q - 1‖ := by ring
    have hpi4 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    have harg_le : |q.arg| ≤ Real.pi / 2 * (|q.im| / ‖q‖) := by
      have h2pi : 0 < 2 / Real.pi := by positivity
      calc |q.arg| = (Real.pi / 2) * (2 / Real.pi * |q.arg|) := by field_simp [Real.pi_pos.ne']
        _ ≤ (Real.pi / 2) * (|q.im| / ‖q‖) :=
            mul_le_mul_of_nonneg_left hsin (by positivity)
    calc |q.arg| ≤ Real.pi / 2 * (|q.im| / ‖q‖) := harg_le
      _ ≤ 2 * (2 * ‖q - 1‖) := mul_le_mul hpi4 hdiv (by positivity) (by norm_num)
      _ = 4 * ‖q - 1‖ := by ring
  calc ‖Complex.log q‖
      ≤ |(Complex.log q).re| + |(Complex.log q).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖q‖| + |q.arg| := by simp [Complex.log_re, Complex.log_im]
    _ ≤ 2 * ‖q - 1‖ + 4 * ‖q - 1‖ := add_le_add hlog_re harg
    _ = 6 * ‖q - 1‖ := by ring

/-- Elementary complex exp bound on `B(0, 1/2)`: `‖exp z - 1‖ ≤ 2 * ‖z‖`. -/
lemma norm_complex_exp_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  dsimp only
  have hsum : Summable (fun n : ℕ => z ^ n / (n.factorial : ℂ)) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖)
      (fun n => by rw [norm_div, norm_pow, Complex.norm_natCast])
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_left]
  have hsum_tail : Summable (fun n : ℕ => z ^ (n + 1) / ((n + 1).factorial : ℂ)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hgeom : Summable (fun n : ℕ => ‖z‖ * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ‖z‖
  calc ‖∑' n : ℕ, z ^ (n + 1) / ((n + 1).factorial : ℂ)‖
      ≤ ∑' n : ℕ, ‖z ^ (n + 1) / ((n + 1).factorial : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsum_tail.norm
    _ ≤ ∑' n : ℕ, ‖z‖ * (1 / 2 : ℝ) ^ n := by
        refine hsum_tail.norm.tsum_le_tsum (fun n => ?_) hgeom
        rw [norm_div, norm_pow, Complex.norm_natCast, pow_succ']
        have hfac : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
        calc ‖z‖ * ‖z‖ ^ n / ((n + 1).factorial : ℝ)
            ≤ ‖z‖ * ‖z‖ ^ n / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hfac
          _ = ‖z‖ * ‖z‖ ^ n := div_one _
          _ ≤ ‖z‖ * (1 / 2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (norm_nonneg z)
    _ = ‖z‖ * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
    _ = 2 * ‖z‖ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

/-- The holomorphic `k`-th root `w(z)` of `H_C k z` on `{‖z‖ ≥ R_rad k / 2}`. -/
noncomputable def u_corr (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((1 / (k : ℂ)) * Complex.log (He_C k z / z ^ (2 * k)))

noncomputable def c_fact (k : ℕ) : ℝ :=
  ((2 * k).factorial : ℝ) ^ (1 / (2 * (k : ℝ)))

lemma c_fact_pos (k : ℕ) : 0 < c_fact k := by
  dsimp [c_fact]
  exact Real.rpow_pos_of_pos (by positivity) _

lemma c_fact_pow_k {k : ℕ} (hk : 1 ≤ k) :
    (c_fact k) ^ k = Real.sqrt ((2 * k).factorial : ℝ) := by
  dsimp [c_fact]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
  congr 1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]

noncomputable def w_fn (k : ℕ) (z : ℂ) : ℂ :=
  (z ^ 2 / (c_fact k : ℂ)) * u_corr k z

lemma ratio_mem_ball {k : ℕ} (hk : 3 ≤ k) {z : ℂ} (hz : R_rad k / 2 ≤ ‖z‖) :
    ‖He_C k z / z ^ (2 * k) - 1‖ ≤ c_k k / 32 := by
  have hck := c_k_pos hk
  have hR4 : 4 ≤ R_rad k := R_rad_ge_four k
  have hz2 : 2 ≤ ‖z‖ := by linarith
  have hRbig : 64 * (coeffSum k + 1) / c_k k ≤ R_rad k := le_max_right _ _
  have h1 := He_C_div_pow_sub_one_le k (by linarith : 1 ≤ ‖z‖)
  calc ‖He_C k z / z ^ (2 * k) - 1‖
      ≤ coeffSum k / ‖z‖ := h1
    _ ≤ (coeffSum k + 1) / (R_rad k / 2) :=
        div_le_div₀ (by linarith [coeffSum_nonneg k]) (by linarith) (by linarith) hz
    _ ≤ (coeffSum k + 1) / ((64 * (coeffSum k + 1) / c_k k) / 2) := by
        apply div_le_div_of_nonneg_left (by linarith [coeffSum_nonneg k])
        · have : 0 < coeffSum k + 1 := by linarith [coeffSum_nonneg k]
          positivity
        · linarith
    _ = c_k k / 32 := by
        have hpos : coeffSum k + 1 ≠ 0 := by linarith [coeffSum_nonneg k]
        field_simp [hpos, hck.ne']
        ring

lemma ratio_mem_slitPlane {k : ℕ} (hk : 3 ≤ k) {z : ℂ} (hz : R_rad k / 2 ≤ ‖z‖) :
    He_C k z / z ^ (2 * k) ∈ Complex.slitPlane := by
  have h := ratio_mem_ball hk hz
  have hck := c_k_le_half hk
  have hre : 0 < (He_C k z / z ^ (2 * k)).re := by
    have h1 : |(He_C k z / z ^ (2 * k)).re - 1| ≤ ‖He_C k z / z ^ (2 * k) - 1‖ := by
      simpa [Complex.sub_re, Complex.one_re] using
        Complex.abs_re_le_norm (He_C k z / z ^ (2 * k) - 1)
    have h2 := (abs_le.mp (h1.trans h)).1
    linarith
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)

lemma u_corr_sub_one_le {k : ℕ} (hk : 3 ≤ k) {z : ℂ} (hz : R_rad k / 2 ≤ ‖z‖) :
    ‖u_corr k z - 1‖ ≤ c_k k / 4 := by
  have hq := ratio_mem_ball hk hz
  have hck := c_k_le_half hk
  have hck0 := c_k_pos hk
  have hlog : ‖Complex.log (He_C k z / z ^ (2 * k))‖ ≤ 6 * (c_k k / 32) :=
    (norm_complex_log_le_of_dist_one (by linarith)).trans (by linarith)
  have hdiv : ‖(1 / (k : ℂ)) * Complex.log (He_C k z / z ^ (2 * k))‖ ≤ c_k k / 8 := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hinv : 1 / (k : ℝ) ≤ 1 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk3
    calc 1 / (k : ℝ) * ‖Complex.log (He_C k z / z ^ (2 * k))‖
        ≤ (1 / 3) * (6 * (c_k k / 32)) :=
          mul_le_mul hinv hlog (norm_nonneg _) (by norm_num)
      _ ≤ c_k k / 8 := by linarith
  exact (norm_complex_exp_sub_one_le (by linarith)).trans (by linarith)

lemma w_fn_pow_k {k : ℕ} (hk : 3 ≤ k) {z : ℂ} (hz : R_rad k / 2 ≤ ‖z‖) :
    (w_fn k z) ^ k = H_C k z := by
  have hR4 := R_rad_ge_four k
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hq0 : He_C k z / z ^ (2 * k) ≠ 0 :=
    Complex.slitPlane_ne_zero (ratio_mem_slitPlane hk hz)
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [w_fn, u_corr, H_C]
  rw [mul_pow, div_pow, ← pow_mul, ← Complex.exp_nat_mul]
  have hexp : (k : ℂ) * ((1 / (k : ℂ)) * Complex.log (He_C k z / z ^ (2 * k))) =
      Complex.log (He_C k z / z ^ (2 * k)) := by
    field_simp [hk0]
  rw [hexp, Complex.exp_log hq0]
  have hcf : ((c_fact k : ℂ) ^ k) = (Real.sqrt ((2 * k).factorial : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, c_fact_pow_k (by omega)]
  rw [hcf]
  have hzpow0 : z ^ (2 * k) ≠ 0 := pow_ne_zero _ hz0
  field_simp [hzpow0]

lemma w_fn_differentiableAt {k : ℕ} (hk : 3 ≤ k) {z : ℂ} (hz : R_rad k / 2 < ‖z‖) :
    DifferentiableAt ℂ (w_fn k) z := by
  have hR4 := R_rad_ge_four k
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hHe_diff : DifferentiableAt ℂ (He_C k) z := by
    have h : He_C k = fun w => (Polynomial.map (Int.castRingHom ℂ) (Polynomial.hermite (2 * k))).eval w := by
      funext w; simp [He_C, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [h]
    exact (Polynomial.map (Int.castRingHom ℂ) (Polynomial.hermite (2 * k))).differentiableAt
  have hq_diff : DifferentiableAt ℂ (fun w => He_C k w / w ^ (2 * k)) z :=
    hHe_diff.div (differentiableAt_pow (2 * k)) (pow_ne_zero _ hz0)
  have hu_diff : DifferentiableAt ℂ (u_corr k) z :=
    ((Complex.differentiableAt_log (ratio_mem_slitPlane hk hz.le)).comp z hq_diff
      |>.const_mul _).cexp
  exact ((differentiableAt_pow 2).div_const _).mul hu_diff

lemma w_fn_norm_le {k : ℕ} (hk : 3 ≤ k) {z : ℂ} (hz : R_rad k / 2 ≤ ‖z‖) :
    ‖w_fn k z‖ ≤ 2 * ‖z‖ ^ 2 / c_fact k := by
  have hu := u_corr_sub_one_le hk hz
  have hck := c_k_le_half hk
  have hu_norm : ‖u_corr k z‖ ≤ 2 := by
    have h1 := norm_sub_norm_le (u_corr k z) 1
    rw [norm_one] at h1
    linarith
  dsimp [w_fn]
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (c_fact_pos k).le]
  have hcf := c_fact_pos k
  calc ‖z‖ ^ 2 / c_fact k * ‖u_corr k z‖
      ≤ ‖z‖ ^ 2 / c_fact k * 2 := mul_le_mul_of_nonneg_left hu_norm (by positivity)
    _ = 2 * ‖z‖ ^ 2 / c_fact k := by ring

/-- Open convex sector around `(0, ∞)` where all rotated-ray integrals converge uniformly. -/
def sectorS (k : ℕ) : Set ℂ :=
  {t : ℂ | 0 < t.re ∧ |t.im| < (c_k k / 8) * t.re}

lemma isOpen_sectorS (k : ℕ) : IsOpen (sectorS k) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) (continuous_const.mul Complex.continuous_re))

lemma convex_sectorS (k : ℕ) : Convex ℝ (sectorS k) := by
  intro x hx y hy a b ha hb hab
  have hpos : 0 < a * x.re + b * y.re := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simpa using hy.1
    · have h1 : 0 < a * x.re := mul_pos ha' hx.1
      have h2 : 0 ≤ b * y.re := mul_nonneg hb hy.1.le
      linarith
  refine ⟨by simpa [Complex.add_re, Complex.real_smul] using hpos, ?_⟩
  simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  calc |a * x.im + b * y.im|
      ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * ((c_k k / 8) * x.re) + b * ((c_k k / 8) * y.re) := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          rw [hb1]; simp only [zero_mul, zero_add, one_mul]; exact hy.2
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 ha')
            (mul_le_mul_of_nonneg_left hy.2.le hb)
    _ = (c_k k / 8) * (a * x.re + b * y.re) := by ring

lemma sectorS_mem_slitPlane {k : ℕ} {t : ℂ} (ht : t ∈ sectorS k) :
    t ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl ht.1)

lemma sectorS_abs_arg_lt {k : ℕ} {t : ℂ} (ht : t ∈ sectorS k) :
    |t.arg| < c_k k / 4 := by
  have ht0 : t ≠ 0 := Complex.slitPlane_ne_zero (sectorS_mem_slitPlane ht)
  have hnorm_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hre_le : t.re ≤ ‖t‖ := Complex.re_le_norm t
  have harg_lt : |t.arg| < Real.pi / 2 := by
    have hcos_pos : 0 < Real.cos t.arg := by
      rw [Complex.cos_arg ht0]
      exact div_pos ht.1 hnorm_pos
    by_contra hnot
    push Not at hnot
    rw [le_abs] at hnot
    rcases hnot with h1 | h2
    · have := Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Complex.arg_le_pi t, Real.pi_pos])
      linarith
    · have h1 : Real.pi / 2 ≤ -t.arg := by linarith
      have := Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Complex.neg_pi_lt_arg t])
      rw [Real.cos_neg] at this
      linarith
  have hsin : 2 / Real.pi * |t.arg| ≤ Real.sin |t.arg| :=
    Real.mul_le_sin (abs_nonneg _) harg_lt.le
  have habs_sin : Real.sin |t.arg| = |Real.sin t.arg| := by
    rcases le_total 0 t.arg with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (Complex.arg_le_pi t))]
    · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (Complex.neg_pi_lt_arg t).le)]
  rw [habs_sin, Complex.sin_arg, abs_div, abs_of_pos hnorm_pos] at hsin
  have hdiv : |t.im| / ‖t‖ < c_k k / 8 := by
    calc |t.im| / ‖t‖ ≤ |t.im| / t.re :=
          div_le_div_of_nonneg_left (abs_nonneg _) ht.1 hre_le
      _ < ((c_k k / 8) * t.re) / t.re := div_lt_div_of_pos_right ht.2 ht.1
      _ = c_k k / 8 := mul_div_cancel_right₀ _ ht.1.ne'
  have hpi4 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  calc |t.arg| = (Real.pi / 2) * (2 / Real.pi * |t.arg|) := by field_simp [Real.pi_pos.ne']
    _ ≤ (Real.pi / 2) * (|t.im| / ‖t‖) := mul_le_mul_of_nonneg_left hsin (by positivity)
    _ ≤ 2 * (|t.im| / ‖t‖) := mul_le_mul_of_nonneg_right hpi4 (by positivity)
    _ < 2 * (c_k k / 8) := mul_lt_mul_of_pos_left hdiv (by norm_num)
    _ = c_k k / 4 := by ring

lemma ofReal_mem_sectorS {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ∈ sectorS k := by
  refine ⟨by simpa using ht, ?_⟩
  simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
  exact mul_pos (div_pos (c_k_pos hk) (by norm_num)) ht

/-- Holomorphic `k`-th root of `t` on `Complex.slitPlane`. -/
noncomputable def rootK (k : ℕ) (t : ℂ) : ℂ :=
  Complex.exp ((1 / (k : ℂ)) * Complex.log t)

lemma rootK_pow {k : ℕ} (hk : 1 ≤ k) {t : ℂ} (ht : t ≠ 0) :
    (rootK k t) ^ k = t := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [rootK]
  rw [← Complex.exp_nat_mul]
  have h : (k : ℂ) * ((1 / (k : ℂ)) * Complex.log t) = Complex.log t := by field_simp [hk0]
  rw [h, Complex.exp_log ht]

lemma rootK_differentiableAt {k : ℕ} {t : ℂ} (ht : t ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (rootK k) t :=
  ((Complex.differentiableAt_log ht).const_mul _).cexp

lemma hasDerivAt_rootK {k : ℕ} {t : ℂ} (ht : t ∈ Complex.slitPlane) :
    HasDerivAt (rootK k) (rootK k t * ((1 / (k : ℂ)) * t⁻¹)) t := by
  have h1 := ((Complex.hasDerivAt_log ht).const_mul (1 / (k : ℂ))).cexp
  exact h1.congr_deriv (by dsimp [rootK])

/-- Key decay bound on the rotated ray `z = r * exp(I * theta k j)` for ALL `t ∈ sectorS k`. -/
lemma ray_exponent_re_le {k : ℕ} (hk : 3 ≤ k) (j : Fin k) {t : ℂ} (ht : t ∈ sectorS k)
    {r : ℝ} (hr : R_rad k / 2 ≤ r) :
    (alpha k j * rootK k t * w_fn k ((r : ℂ) * Complex.exp (Complex.I * (theta k j : ℂ))) -
      ((r : ℂ) * Complex.exp (Complex.I * (theta k j : ℂ))) ^ 2 / 2).re ≤
      -(c_k k / 2) * r ^ 2 := by
  have hrpos : 0 < r := by linarith [R_rad_ge_four k]
  let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (theta k j : ℂ))
  have hznorm : ‖z‖ = r := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hzR : R_rad k / 2 ≤ ‖z‖ := by rw [hznorm]; exact hr
  -- First show Re(alpha * rootK * w_fn) ≤ 0
  have hfirst : (alpha k j * rootK k t * w_fn k z).re ≤ 0 := by
    have ht0 : t ≠ 0 := Complex.slitPlane_ne_zero (sectorS_mem_slitPlane ht)
    have htnorm_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    have hlog : (1 / (k : ℂ)) * Complex.log t =
        ((Real.log ‖t‖ / (k : ℝ) : ℝ) : ℂ) + Complex.I * ((t.arg / (k : ℝ) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [Complex.log_re, div_eq_mul_inv]; ring
      · simp [Complex.log_im, div_eq_mul_inv]; ring
    have hroot : rootK k t = (Real.exp (Real.log ‖t‖ / (k : ℝ)) : ℂ) *
        Complex.exp (Complex.I * ((t.arg / (k : ℝ) : ℝ) : ℂ)) := by
      dsimp [rootK]
      rw [hlog, Complex.exp_add, Complex.ofReal_exp]
    have hzw : w_fn k z = ((r ^ 2 / c_fact k : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * theta k j : ℝ) : ℂ)) * u_corr k z := by
      dsimp [w_fn, z]
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    let ψ : ℝ := phi k j + t.arg / (k : ℝ) + 2 * theta k j
    let Cpos : ℝ := Real.exp (Real.log ‖t‖ / (k : ℝ)) * (r ^ 2 / c_fact k)
    have hCpos : 0 ≤ Cpos := mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg r) (c_fact_pos k).le)
    have hprod : alpha k j * rootK k t * w_fn k z =
        (Cpos : ℂ) * (Complex.exp (Complex.I * (ψ : ℂ)) * u_corr k z) := by
      rw [← exp_I_phi k j, hroot, hzw]
      dsimp only [Cpos, ψ]
      have hexp_sum : Complex.exp (Complex.I * (phi k j : ℂ)) *
          Complex.exp (Complex.I * ((t.arg / (k : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * theta k j : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (((phi k j + t.arg / (k : ℝ) + 2 * theta k j : ℝ) : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc Complex.exp (Complex.I * ↑(phi k j)) *
            (↑(Real.exp (Real.log ‖t‖ / ↑k)) * Complex.exp (Complex.I * ↑(t.arg / ↑k))) *
            (↑(r ^ 2 / c_fact k) * Complex.exp (Complex.I * ↑(2 * theta k j)) * u_corr k z)
          = (↑(Real.exp (Real.log ‖t‖ / ↑k)) * ↑(r ^ 2 / c_fact k)) *
            ((Complex.exp (Complex.I * ↑(phi k j)) * Complex.exp (Complex.I * ↑(t.arg / ↑k)) *
              Complex.exp (Complex.I * ↑(2 * theta k j))) * u_corr k z) := by ring
        _ = _ := by rw [← Complex.ofReal_mul, hexp_sum]
    rw [hprod, Complex.re_ofReal_mul]
    refine mul_nonpos_of_nonneg_of_nonpos hCpos ?_
    have hsplit : Complex.exp (Complex.I * (ψ : ℂ)) * u_corr k z =
        Complex.exp (Complex.I * (ψ : ℂ)) + Complex.exp (Complex.I * (ψ : ℂ)) * (u_corr k z - 1) := by ring
    rw [hsplit, Complex.add_re]
    have hre1 : (Complex.exp (Complex.I * (ψ : ℂ))).re = Real.cos ψ := by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have hre2 : (Complex.exp (Complex.I * (ψ : ℂ)) * (u_corr k z - 1)).re ≤ c_k k / 4 := by
      calc (Complex.exp (Complex.I * (ψ : ℂ)) * (u_corr k z - 1)).re
          ≤ ‖Complex.exp (Complex.I * (ψ : ℂ)) * (u_corr k z - 1)‖ := Complex.re_le_norm _
        _ = ‖Complex.exp (Complex.I * (ψ : ℂ))‖ * ‖u_corr k z - 1‖ := norm_mul _ _
        _ = ‖u_corr k z - 1‖ := by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
        _ ≤ c_k k / 4 := u_corr_sub_one_le hk hzR
    have hcos : Real.cos ψ ≤ -(3 * c_k k / 4) := by
      have hlip := Real.abs_cos_sub_cos_le ψ (2 * theta k j + phi k j)
      have hdiff : |ψ - (2 * theta k j + phi k j)| = |t.arg| / (k : ℝ) := by
        dsimp [ψ]
        rw [show phi k j + t.arg / (k : ℝ) + 2 * theta k j - (2 * theta k j + phi k j) =
          t.arg / (k : ℝ) by ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ))]
      rw [hdiff] at hlip
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have harg_le : |t.arg| / (k : ℝ) ≤ c_k k / 4 := by
        calc |t.arg| / (k : ℝ) ≤ |t.arg| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hk1
          _ = |t.arg| := div_one _
          _ ≤ c_k k / 4 := (sectorS_abs_arg_lt ht).le
      have hbase := cos_two_theta_add_phi_le hk j
      have hle := (abs_le.mp hlip).2
      linarith
    linarith [c_k_pos hk]
  -- Second term: Re(-z^2 / 2) = -(r^2 / 2) * cos(2 * theta k j) ≤ -(c_k k / 2) * r^2
  have hsecond : (z ^ 2 / 2).re ≥ (c_k k / 2) * r ^ 2 := by
    have hzsq : z ^ 2 / 2 = ((r ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * theta k j : ℝ) : ℂ)) := by
      dsimp [z]
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [hzsq, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have hcos := cos_two_s_ge_c_k hk j (le_refl |theta k j|)
    nlinarith [sq_nonneg r]
  rw [Complex.sub_re]
  linarith

/-! ### Section 3: Power series, contour analytic continuation, and gluing -/

lemma H_C_continuous (k : ℕ) : Continuous (H_C k) := by
  have hdef : H_C k = fun z : ℂ =>
      Polynomial.aeval z (Polynomial.hermite (2 * k)) / (Real.sqrt ((2 * k).factorial : ℝ) : ℂ) := rfl
  rw [hdef]
  have h : Continuous (fun z : ℂ => Polynomial.aeval z (Polynomial.hermite (2 * k))) := by
    have heq : (fun z : ℂ => Polynomial.aeval z (Polynomial.hermite (2 * k))) =
        fun z : ℂ => ∑ j ∈ Finset.range (2 * k + 1),
          (((Polynomial.hermite (2 * k)).coeff j : ℤ) : ℂ) * z ^ j := by
      ext z
      rw [Polynomial.aeval_eq_sum_range'
        (lt_of_le_of_lt (Polynomial.natDegree_hermite (n := 2 * k)).le (Nat.lt_succ_self _))]
      congr 1; ext j
      simp [zsmul_eq_mul]
    rw [heq]
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_pow j))
  exact h.div_const _

/-- Generic analyticity of a scalar power series `∑' n, a n * z ^ n` on `Metric.ball 0 R`. -/
lemma analyticOnNhd_tsum_pow {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → 𝕜} {R : ℝ} (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r < R → Summable (fun n => ‖a n‖ * r ^ n)) :
    AnalyticOnNhd 𝕜 (fun z : 𝕜 => ∑' n : ℕ, a n * z ^ n) (Metric.ball 0 R) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  let r' : ℝ := (‖z‖ + R) / 2
  let r'' : ℝ := (r' + R) / 2
  have hr'_pos : 0 < r' := by dsimp [r']; linarith [norm_nonneg z]
  have hz_lt_r' : ‖z‖ < r' := by dsimp [r']; linarith
  have hr'_lt_r'' : r' < r'' := by dsimp [r', r'']; linarith
  have hr''_pos : 0 < r'' := lt_trans hr'_pos hr'_lt_r''
  have hr''_lt_R : r'' < R := by dsimp [r', r'']; linarith
  let p : FormalMultilinearSeries 𝕜 𝕜 𝕜 := FormalMultilinearSeries.ofScalars 𝕜 a
  have hp_apply : ∀ n (y : 𝕜), p n (fun _ => y) = a n * y ^ n := by
    intro n y
    simp [p, FormalMultilinearSeries.ofScalars, smul_eq_mul]
  have hp_norm : ∀ n, ‖p n‖ ≤ ‖a n‖ := by
    intro n
    dsimp [p, FormalMultilinearSeries.ofScalars]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (fun m => ?_)
    simp only [smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      smul_eq_mul, norm_mul, List.prod_ofFn, norm_prod]
    exact le_rfl
  have hsum'' : Summable (fun n => ‖a n‖ * r'' ^ n) := hbound r'' hr''_pos hr''_lt_R
  have hbdd : ∃ C : ℝ, ∀ n, ‖p n‖ * r'' ^ n ≤ C := by
    obtain ⟨C, hC⟩ := hsum''.tendsto_atTop_zero.bddAbove_range
    refine ⟨max C 0, fun n => ?_⟩
    calc ‖p n‖ * r'' ^ n ≤ ‖a n‖ * r'' ^ n :=
          mul_le_mul_of_nonneg_right (hp_norm n) (pow_nonneg hr''_pos.le n)
      _ ≤ C := hC ⟨n, rfl⟩
      _ ≤ max C 0 := le_max_left _ _
  obtain ⟨C, hC⟩ := hbdd
  have hrad : ENNReal.ofReal r' ≤ p.radius := by
    calc ENNReal.ofReal r' ≤ ENNReal.ofReal r'' := ENNReal.ofReal_le_ofReal hr'_lt_r''.le
      _ ≤ p.radius := FormalMultilinearSeries.le_radius_of_bound p C (fun n => by
          simpa [max_eq_left hr''_pos.le] using hC n)
  have hfp : HasFPowerSeriesOnBall (fun w : 𝕜 => ∑' n : ℕ, a n * w ^ n) p 0 (ENNReal.ofReal r') :=
    { r_le := hrad
      r_pos := ENNReal.ofReal_pos.mpr hr'_pos
      hasSum := fun {y} hy => by
        rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm,
          ← ENNReal.ofReal_coe_nnreal] at hy
        have hy_lt : ‖y‖ < r' := (ENNReal.ofReal_lt_ofReal_iff hr'_pos).mp hy
        have hsum_y : Summable (fun n => a n * y ^ n) := by
          refine Summable.of_norm_bounded (g := fun n => ‖a n‖ * r'' ^ n) hsum'' (fun n => ?_)
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg y) (lt_trans hy_lt hr'_lt_r'').le n) (norm_nonneg _)
        simpa [zero_add, hp_apply] using hsum_y.hasSum }
  have hz_mem : z ∈ Metric.eball (0 : 𝕜) (ENNReal.ofReal r') := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff hr'_pos |>.mpr hz_lt_r'
  exact hfp.analyticOnNhd z hz_mem

/-- Convergence radius lower bound for the exponential-moment power series. -/
noncomputable def R_conv (k : ℕ) : ℝ :=
  Real.sqrt ((2 * k).factorial : ℝ) / (2 : ℝ) ^ k

lemma R_conv_pos (k : ℕ) : 0 < R_conv k := by
  dsimp [R_conv]
  exact div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))) (by positivity)

/-- Complexified `m`-th Gaussian moment of `H_{2k}(G)`. -/
noncomputable def momentC (k m : ℕ) : ℂ :=
  ((∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ m ∂(gaussianReal 0 1) : ℝ) : ℂ)

lemma integrable_H_abs_pow (k m : ℕ) :
    Integrable (fun x : ℝ => |OMA.S_mo_507347.H (2 * k) x| ^ m) (gaussianReal 0 1) := by
  have h1 : Integrable (fun x : ℝ =>
      |Polynomial.aeval x (Polynomial.hermite (2 * k))| ^ m) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul']
    · have hpdf_eq : (fun x : ℝ => (gaussianPDF 0 1 x).toReal •
          |Polynomial.aeval x (Polynomial.hermite (2 * k))| ^ m) =
          fun x : ℝ => gaussianPDFReal 0 1 x * |Polynomial.aeval x (Polynomial.hermite (2 * k))| ^ m := by
        ext x
        rw [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
      rw [hpdf_eq]
      have hcont : Continuous (fun x : ℝ =>
          gaussianPDFReal 0 1 x * |Polynomial.aeval x (Polynomial.hermite (2 * k))| ^ m) :=
        (continuous_gaussianPDFReal_std).mul
          (((aeval_int_poly_continuous _).abs).pow m)
      -- Bound polynomial by C * (1 + |x|^(2k))
      have hpoly_le : ∀ x : ℝ, |Polynomial.aeval x (Polynomial.hermite (2 * k))| ≤
          (∑ j ∈ Finset.range (2 * k + 1), |((Polynomial.hermite (2 * k)).coeff j : ℝ)|) *
            (1 + |x| ^ (2 * k)) := by
        intro x
        rw [Polynomial.aeval_eq_sum_range' (lt_of_le_of_lt (Polynomial.natDegree_hermite (n := 2 * k)).le
          (Nat.lt_succ_self _))]
        simp only [zsmul_eq_mul]
        calc |∑ j ∈ Finset.range (2 * k + 1), ((Polynomial.hermite (2 * k)).coeff j : ℝ) * x ^ j|
            ≤ ∑ j ∈ Finset.range (2 * k + 1),
                |((Polynomial.hermite (2 * k)).coeff j : ℝ) * x ^ j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.range (2 * k + 1),
                |((Polynomial.hermite (2 * k)).coeff j : ℝ)| * |x| ^ j := by
              congr 1; ext j; rw [abs_mul, abs_pow]
          _ ≤ ∑ j ∈ Finset.range (2 * k + 1),
                |((Polynomial.hermite (2 * k)).coeff j : ℝ)| * (1 + |x| ^ (2 * k)) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hjle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rcases le_or_gt |x| 1 with hx1 | hx1
              · linarith [pow_le_one₀ (abs_nonneg x) hx1 (n := j), pow_nonneg (abs_nonneg x) (2 * k)]
              · linarith [pow_le_pow_right₀ hx1.le hjle]
          _ = _ := by rw [← Finset.sum_mul]
      set S : ℝ := ∑ j ∈ Finset.range (2 * k + 1), |((Polynomial.hermite (2 * k)).coeff j : ℝ)|
      have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have hdom : Integrable (fun x : ℝ =>
          (Real.sqrt (2 * Real.pi))⁻¹ * (S * 2) ^ m *
            ((1 + |x| ^ (2 * k * m)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) volume := by
        have hi0 := integrable_abs_pow_mul_exp_neg_sq (a := 1 / 2) (by norm_num) 0
        have hi1 := integrable_abs_pow_mul_exp_neg_sq (a := 1 / 2) (by norm_num) (2 * k * m)
        have hsum : Integrable (fun x : ℝ =>
            (1 + |x| ^ (2 * k * m)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
          have := hi0.add hi1
          refine this.congr (Filter.Eventually.of_forall (fun x => by simp [add_mul]))
        exact hsum.const_mul _
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (pow_nonneg (abs_nonneg _) _))]
      rw [gaussianPDFReal_std]
      have h1x : (1 + |x| ^ (2 * k)) ^ m ≤ 2 ^ m * (1 + |x| ^ (2 * k * m)) := by
        have hmax : 1 + |x| ^ (2 * k) ≤ 2 * max 1 (|x| ^ (2 * k)) := by
          linarith [le_max_left (1 : ℝ) (|x| ^ (2 * k)), le_max_right (1 : ℝ) (|x| ^ (2 * k))]
        calc (1 + |x| ^ (2 * k)) ^ m
            ≤ (2 * max 1 (|x| ^ (2 * k))) ^ m :=
              pow_le_pow_left₀ (by positivity) hmax m
          _ = 2 ^ m * (max 1 (|x| ^ (2 * k))) ^ m := mul_pow _ _ _
          _ ≤ 2 ^ m * (1 + |x| ^ (2 * k * m)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total 1 (|x| ^ (2 * k)) with hle | hle
              · rw [max_eq_right hle, ← pow_mul]; linarith
              · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (abs_nonneg x) (2 * k * m)]
      have hpow_le : |Polynomial.aeval x (Polynomial.hermite (2 * k))| ^ m ≤
          (S * 2) ^ m * (1 + |x| ^ (2 * k * m)) := by
        calc |Polynomial.aeval x (Polynomial.hermite (2 * k))| ^ m
            ≤ (S * (1 + |x| ^ (2 * k))) ^ m :=
              pow_le_pow_left₀ (abs_nonneg _) (hpoly_le x) m
          _ = S ^ m * (1 + |x| ^ (2 * k)) ^ m := mul_pow _ _ _
          _ ≤ S ^ m * (2 ^ m * (1 + |x| ^ (2 * k * m))) :=
              mul_le_mul_of_nonneg_left h1x (pow_nonneg hS0 m)
          _ = (S * 2) ^ m * (1 + |x| ^ (2 * k * m)) := by rw [mul_pow]; ring
      have hexp_eq : Real.exp (-x ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by congr 1; ring
      rw [hexp_eq]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
            |Polynomial.aeval x (Polynomial.hermite (2 * k))| ^ m
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
              ((S * 2) ^ m * (1 + |x| ^ (2 * k * m))) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * (S * 2) ^ m *
              ((1 + |x| ^ (2 * k * m)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by ring
    · exact measurable_gaussianPDF _ _
    · exact Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have heq : (fun x : ℝ => |OMA.S_mo_507347.H (2 * k) x| ^ m) =
      fun x => (Real.sqrt ((2 * k).factorial : ℝ))⁻¹ ^ m *
        |Polynomial.aeval x (Polynomial.hermite (2 * k))| ^ m := by
    ext x
    dsimp [OMA.S_mo_507347.H]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))),
      div_eq_inv_mul, mul_pow]
  rw [heq]
  exact h1.const_mul _

lemma norm_momentC_le (k m : ℕ) :
    ‖momentC k m‖ ≤ ((k * m).factorial : ℝ) / (R_conv k) ^ m := by
  dsimp [momentC, R_conv]
  rw [Complex.norm_real]
  calc ‖∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ m ∂(gaussianReal 0 1)‖
      ≤ ∫ x : ℝ, ‖(OMA.S_mo_507347.H (2 * k) x) ^ m‖ ∂(gaussianReal 0 1) :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, |OMA.S_mo_507347.H (2 * k) x| ^ m ∂(gaussianReal 0 1) := by
        congr 1; ext x; rw [Real.norm_eq_abs, abs_pow]
    _ ≤ ((2 : ℝ) ^ k / Real.sqrt ((2 * k).factorial : ℝ)) ^ m * ((k * m).factorial : ℝ) :=
        moment_abs_bound k m
    _ = ((k * m).factorial : ℝ) / (Real.sqrt ((2 * k).factorial : ℝ) / (2 : ℝ) ^ k) ^ m := by
        rw [div_pow, div_pow, div_div_eq_mul_div, mul_comm, mul_div_assoc]

/-- Exponential-moment generating power series `A_series k z = ∑_m (-z)^m E[H_{2k}^m] / (km)!`. -/
noncomputable def A_series (k : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, ((-1 : ℂ) ^ m * momentC k m / ((k * m).factorial : ℂ)) * z ^ m

lemma A_series_analyticOnNhd (k : ℕ) :
    AnalyticOnNhd ℂ (A_series k) (Metric.ball 0 (R_conv k)) := by
  refine analyticOnNhd_tsum_pow (R_conv_pos k) (fun r hr0 hrR => ?_)
  have hq_nonneg : 0 ≤ r / R_conv k := div_nonneg hr0.le (R_conv_pos k).le
  have hq_lt : r / R_conv k < 1 := (div_lt_one (R_conv_pos k)).mpr hrR
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le m))
    (fun m => ?_) (summable_geometric_of_lt_one hq_nonneg hq_lt)
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  have hfact_pos : (0 : ℝ) < ((k * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1 := norm_momentC_le k m
  calc ‖momentC k m‖ / ((k * m).factorial : ℝ) * r ^ m
      ≤ (((k * m).factorial : ℝ) / (R_conv k) ^ m) / ((k * m).factorial : ℝ) * r ^ m := by
        gcongr
    _ = (r / R_conv k) ^ m := by
        rw [div_pow]
        field_simp [hfact_pos.ne', (pow_pos (R_conv_pos k) m).ne']

lemma A_series_eq_integral_E_k {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t < R_conv k / 2) :
    A_series k (t : ℂ) =
      ∫ x : ℝ, E_k k (-(t : ℂ) * H_C k (x : ℂ)) ∂(gaussianReal 0 1) := by
  have htR : t < R_conv k := by linarith [R_conv_pos k]
  let f : ℕ → ℝ → ℂ := fun m x =>
    (-(t : ℂ) * H_C k (x : ℂ)) ^ m / ((k * m).factorial : ℂ)
  have hmeas : ∀ m, AEStronglyMeasurable (f m) (gaussianReal 0 1) := fun m => by
    have hcont : Continuous (f m) := by
      dsimp [f]
      refine ((continuous_const.mul ((H_C_continuous k).comp Complex.continuous_ofReal)).pow m).div_const _
    exact hcont.aestronglyMeasurable
  have hnorm_f : ∀ m x, ‖f m x‖ = t ^ m / ((k * m).factorial : ℝ) * |OMA.S_mo_507347.H (2 * k) x| ^ m := by
    intro m x
    dsimp [f]
    rw [H_C_ofReal, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ht0, Real.norm_eq_abs, mul_pow, Complex.norm_natCast]
    ring
  have hint_norm : ∀ m, Integrable (fun x => ‖f m x‖) (gaussianReal 0 1) := fun m => by
    simp_rw [hnorm_f]
    exact (integrable_H_abs_pow k m).const_mul _
  have hlint_le : ∀ m, ∫⁻ x, ‖f m x‖ₑ ∂(gaussianReal 0 1) ≤ ENNReal.ofReal ((t / R_conv k) ^ m) := by
    intro m
    have hfm_int : Integrable (f m) (gaussianReal 0 1) :=
      (hint_norm m).mono' (hmeas m) (Filter.Eventually.of_forall (fun _ => le_rfl))
    have h1 : ∫⁻ x, ‖f m x‖ₑ ∂(gaussianReal 0 1) = ENNReal.ofReal (∫ x, ‖f m x‖ ∂(gaussianReal 0 1)) :=
      (ofReal_integral_norm_eq_lintegral_enorm hfm_int).symm
    rw [h1]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [hnorm_f]
    rw [integral_const_mul]
    have hmb := moment_abs_bound k m
    have hfact_pos : (0 : ℝ) < ((k * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc t ^ m / ((k * m).factorial : ℝ) * ∫ x, |OMA.S_mo_507347.H (2 * k) x| ^ m ∂(gaussianReal 0 1)
        ≤ t ^ m / ((k * m).factorial : ℝ) *
            (((2 : ℝ) ^ k / Real.sqrt ((2 * k).factorial : ℝ)) ^ m * ((k * m).factorial : ℝ)) := by
          gcongr
      _ = (t / R_conv k) ^ m := by
          dsimp [R_conv]
          rw [div_pow, div_pow, div_pow]
          have hsq : Real.sqrt ((2 * k).factorial : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
          field_simp [hfact_pos.ne', hsq]
  have htsum_ne_top : ∑' m : ℕ, ∫⁻ x, ‖f m x‖ₑ ∂(gaussianReal 0 1) ≠ ⊤ := by
    have hq_nonneg : 0 ≤ t / R_conv k := div_nonneg ht0 (R_conv_pos k).le
    have hq_lt : t / R_conv k < 1 := (div_lt_one (R_conv_pos k)).mpr htR
    have hsum_q : Summable (fun m : ℕ => (t / R_conv k) ^ m) :=
      summable_geometric_of_lt_one hq_nonneg hq_lt
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' m : ℕ, (t / R_conv k) ^ m))
      ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => pow_nonneg hq_nonneg m) hsum_q]
    exact ENNReal.tsum_le_tsum hlint_le
  have hswap := MeasureTheory.integral_tsum hmeas htsum_ne_top
  have hEk : ∀ x : ℝ, E_k k (-(t : ℂ) * H_C k (x : ℂ)) = ∑' m : ℕ, f m x := fun _ => rfl
  simp_rw [hEk]
  rw [hswap]
  dsimp [A_series]
  congr 1; ext m
  have hfm : (fun x : ℝ => f m x) = fun x : ℝ =>
      ((-1 : ℂ) ^ m * (t : ℂ) ^ m / ((k * m).factorial : ℂ)) *
        (((OMA.S_mo_507347.H (2 * k) x) ^ m : ℝ) : ℂ) := by
    ext x
    dsimp [f]
    rw [H_C_ofReal]
    push_cast
    rw [show (-(t : ℂ) * (OMA.S_mo_507347.H (2 * k) x : ℂ)) ^ m =
        (-1 : ℂ) ^ m * (t : ℂ) ^ m * (OMA.S_mo_507347.H (2 * k) x : ℂ) ^ m by
      rw [← mul_pow, ← mul_pow]; congr 1; ring]
    ring
  have hHm_int : Integrable (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ m) (gaussianReal 0 1) := by
    have hcont : Continuous (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ m) :=
      ((aeval_int_poly_continuous _).div_const _).pow m
    refine (integrable_H_abs_pow k m).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_pow]))
  have hofReal : ∫ x : ℝ, (((OMA.S_mo_507347.H (2 * k) x) ^ m : ℝ) : ℂ) ∂(gaussianReal 0 1) =
      momentC k m := Complex.ofRealCLM.integral_comp_comm hHm_int
  rw [hfm, integral_const_mul, hofReal]
  ring

/-- Polynomial derivative norm bound for `H_C k` and hence `deriv (w_fn k)` for `R_rad k / 2 < ‖z‖`. -/
lemma deriv_w_fn_norm_le {k : ℕ} (hk : 3 ≤ k) :
    ∃ C_w : ℝ, 0 < C_w ∧ ∀ z : ℂ, R_rad k / 2 < ‖z‖ → ‖deriv (w_fn k) z‖ ≤ C_w * ‖z‖ := by
  have hk1 : 1 ≤ k := by omega
  have hcf_pos : 0 < c_fact k := c_fact_pos k
  -- Explicit derivative of He_C k
  have hHe_deriv : ∀ z : ℂ, HasDerivAt (He_C k)
      (∑ j ∈ Finset.range (2 * k + 1),
        (((Polynomial.hermite (2 * k)).coeff j : ℝ) : ℂ) * ((j : ℂ) * z ^ (j - 1))) z := by
    intro z
    have hsum : He_C k = fun w : ℂ =>
        ∑ j ∈ Finset.range (2 * k + 1),
          (((Polynomial.hermite (2 * k)).coeff j : ℝ) : ℂ) * w ^ j := by
      ext w
      dsimp [He_C]
      rw [Polynomial.aeval_eq_sum_range'
        (lt_of_le_of_lt (Polynomial.natDegree_hermite (n := 2 * k)).le (Nat.lt_succ_self _))]
      congr 1; ext j
      simp [zsmul_eq_mul]
    rw [hsum]
    have h1 := HasDerivAt.fun_sum (u := Finset.range (2 * k + 1))
      (A := fun j (w : ℂ) => (((Polynomial.hermite (2 * k)).coeff j : ℝ) : ℂ) * w ^ j)
      (A' := fun j => (((Polynomial.hermite (2 * k)).coeff j : ℝ) : ℂ) * ((j : ℂ) * z ^ (j - 1)))
      (x := z) (fun j _ => (hasDerivAt_pow j z).const_mul _)
    exact h1
  let S_d : ℝ := ∑ j ∈ Finset.range (2 * k + 1),
    |((Polynomial.hermite (2 * k)).coeff j : ℝ)| * (j : ℝ)
  have hSd_nonneg : 0 ≤ S_d :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
  let C_w : ℝ := (S_d + 1) / Real.sqrt ((2 * k).factorial : ℝ) /
    ((k : ℝ) * ((1 / (2 * c_fact k)) ^ (k - 1)))
  have hCw_pos : 0 < C_w := by
    dsimp [C_w]
    have hsq : 0 < Real.sqrt ((2 * k).factorial : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
    positivity
  refine ⟨C_w, hCw_pos, fun z hz => ?_⟩
  have hznorm_ge1 : 1 ≤ ‖z‖ := by linarith [R_rad_ge_four k]
  -- Differentiate (w_fn k w)^k = H_C k w on the open set {w | R_rad k / 2 < ‖w‖}
  have hopen : IsOpen {w : ℂ | R_rad k / 2 < ‖w‖} :=
    isOpen_lt continuous_const continuous_norm
  have hev : (fun w => (w_fn k w) ^ k) =ᶠ[nhds z] H_C k := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact w_fn_pow_k hk hw.le
  have hw_diff : DifferentiableAt ℂ (w_fn k) z := w_fn_differentiableAt hk hz
  have hpow_deriv : HasDerivAt (fun w => (w_fn k w) ^ k)
      ((k : ℂ) * (w_fn k z) ^ (k - 1) * deriv (w_fn k) z) z :=
    (hw_diff.hasDerivAt).pow k
  have hH_deriv : HasDerivAt (H_C k)
      ((∑ j ∈ Finset.range (2 * k + 1),
        (((Polynomial.hermite (2 * k)).coeff j : ℝ) : ℂ) * ((j : ℂ) * z ^ (j - 1))) /
        (Real.sqrt ((2 * k).factorial : ℝ) : ℂ)) z :=
    (hHe_deriv z).div_const _
  have heq_deriv : (k : ℂ) * (w_fn k z) ^ (k - 1) * deriv (w_fn k) z =
      (∑ j ∈ Finset.range (2 * k + 1),
        (((Polynomial.hermite (2 * k)).coeff j : ℝ) : ℂ) * ((j : ℂ) * z ^ (j - 1))) /
        (Real.sqrt ((2 * k).factorial : ℝ) : ℂ) :=
    (hpow_deriv.congr_of_eventuallyEq hev.symm).unique hH_deriv
  -- Lower bound ‖w_fn k z‖ ≥ ‖z‖^2 / (2 * c_fact k)
  have hu_lb : (1 / 2 : ℝ) ≤ ‖u_corr k z‖ := by
    have h1 := u_corr_sub_one_le hk hz.le
    have h2 := c_k_le_half hk
    have htri : ‖(1 : ℂ)‖ - ‖u_corr k z‖ ≤ ‖(1 : ℂ) - u_corr k z‖ := norm_sub_norm_le _ _
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hw_lb : (1 / (2 * c_fact k)) * ‖z‖ ^ 2 ≤ ‖w_fn k z‖ := by
    dsimp [w_fn]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hcf_pos.le]
    have hdiv_nonneg : 0 ≤ ‖z‖ ^ 2 / c_fact k := by positivity
    calc (1 / (2 * c_fact k)) * ‖z‖ ^ 2 = (‖z‖ ^ 2 / c_fact k) * (1 / 2) := by ring
      _ ≤ (‖z‖ ^ 2 / c_fact k) * ‖u_corr k z‖ := mul_le_mul_of_nonneg_left hu_lb hdiv_nonneg
  have hden_lb : (k : ℝ) * (1 / (2 * c_fact k)) ^ (k - 1) * ‖z‖ ^ (2 * k - 2) ≤
      ‖(k : ℂ) * (w_fn k z) ^ (k - 1)‖ := by
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    have h1 : ((1 / (2 * c_fact k)) * ‖z‖ ^ 2) ^ (k - 1) ≤ ‖w_fn k z‖ ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) hw_lb (k - 1)
    rw [mul_pow, ← pow_mul, show 2 * (k - 1) = 2 * k - 2 by omega] at h1
    calc (k : ℝ) * (1 / (2 * c_fact k)) ^ (k - 1) * ‖z‖ ^ (2 * k - 2)
        = (k : ℝ) * ((1 / (2 * c_fact k)) ^ (k - 1) * ‖z‖ ^ (2 * k - 2)) := by ring
      _ ≤ (k : ℝ) * ‖w_fn k z‖ ^ (k - 1) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  -- Upper bound on numerator ‖deriv (H_C k) z‖
  have hnum_ub : ‖(∑ j ∈ Finset.range (2 * k + 1),
        (((Polynomial.hermite (2 * k)).coeff j : ℝ) : ℂ) * ((j : ℂ) * z ^ (j - 1))) /
        (Real.sqrt ((2 * k).factorial : ℝ) : ℂ)‖ ≤
      ((S_d + 1) / Real.sqrt ((2 * k).factorial : ℝ)) * ‖z‖ ^ (2 * k - 1) := by
    rw [norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).le]
    have hsum_le : ‖∑ j ∈ Finset.range (2 * k + 1),
        (((Polynomial.hermite (2 * k)).coeff j : ℝ) : ℂ) * ((j : ℂ) * z ^ (j - 1))‖ ≤
        S_d * ‖z‖ ^ (2 * k - 1) := by
      calc ‖∑ j ∈ Finset.range (2 * k + 1), _‖
          ≤ ∑ j ∈ Finset.range (2 * k + 1),
              ‖(((Polynomial.hermite (2 * k)).coeff j : ℝ) : ℂ) * ((j : ℂ) * z ^ (j - 1))‖ :=
            norm_sum_le _ _
        _ = ∑ j ∈ Finset.range (2 * k + 1),
              |((Polynomial.hermite (2 * k)).coeff j : ℝ)| * ((j : ℝ) * ‖z‖ ^ (j - 1)) := by
            congr 1; ext j
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_natCast, norm_pow]
        _ ≤ ∑ j ∈ Finset.range (2 * k + 1),
              |((Polynomial.hermite (2 * k)).coeff j : ℝ)| * (j : ℝ) * ‖z‖ ^ (2 * k - 1) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hjle : j - 1 ≤ 2 * k - 1 := by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hznorm_ge1 hjle) (Nat.cast_nonneg _))
              (abs_nonneg _)
        _ = S_d * ‖z‖ ^ (2 * k - 1) := by rw [← Finset.sum_mul]
    have hsq_pos : 0 < Real.sqrt ((2 * k).factorial : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hsq_pos.le
    nlinarith [pow_nonneg (norm_nonneg z) (2 * k - 1)]
  have hden_pos : 0 < (k : ℝ) * (1 / (2 * c_fact k)) ^ (k - 1) * ‖z‖ ^ (2 * k - 2) := by
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hznorm_ge1
    positivity
  have hnorm_prod : ‖(k : ℂ) * (w_fn k z) ^ (k - 1)‖ * ‖deriv (w_fn k) z‖ ≤
      ((S_d + 1) / Real.sqrt ((2 * k).factorial : ℝ)) * ‖z‖ ^ (2 * k - 1) := by
    rw [← norm_mul, heq_deriv]; exact hnum_ub
  have hstep : ((k : ℝ) * (1 / (2 * c_fact k)) ^ (k - 1) * ‖z‖ ^ (2 * k - 2)) * ‖deriv (w_fn k) z‖ ≤
      ((S_d + 1) / Real.sqrt ((2 * k).factorial : ℝ)) * ‖z‖ ^ (2 * k - 1) :=
    le_trans (mul_le_mul_of_nonneg_right hden_lb (norm_nonneg _)) hnorm_prod
  have hpow_split : ‖z‖ ^ (2 * k - 1) = ‖z‖ ^ (2 * k - 2) * ‖z‖ := by
    rw [← pow_succ, show 2 * k - 2 + 1 = 2 * k - 1 by omega]
  rw [hpow_split] at hstep
  have hcancel : ‖deriv (w_fn k) z‖ ≤
      (((S_d + 1) / Real.sqrt ((2 * k).factorial : ℝ)) * ‖z‖ ^ (2 * k - 2) * ‖z‖) /
        ((k : ℝ) * (1 / (2 * c_fact k)) ^ (k - 1) * ‖z‖ ^ (2 * k - 2)) := by
    rw [le_div_iff₀ hden_pos]; linarith
  refine le_trans hcancel (le_of_eq ?_)
  dsimp [C_w]
  have hzpow_ne : ‖z‖ ^ (2 * k - 2) ≠ 0 := (pow_pos (lt_of_lt_of_le zero_lt_one hznorm_ge1) _).ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : (1 / (2 * c_fact k)) ^ (k - 1) ≠ 0 := by positivity
  field_simp [hzpow_ne, hk_ne, hc_ne]

/-- Core ray integrand factor `exp(α_j * t^(1/k) * w_k(z) - z^2 / 2)`. -/
noncomputable def g_ray (k : ℕ) (j : Fin k) (t z : ℂ) : ℂ :=
  Complex.exp (alpha k j * rootK k t * w_fn k z - z ^ 2 / 2)

/-- Central interval integral `A_mid` on `[-R_rad k, R_rad k]`. -/
noncomputable def A_mid (k : ℕ) (t : ℂ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    ∫ x in (-R_rad k)..(R_rad k), E_k k (-t * H_C k (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2))

/-- Circular arc integral `A_arc` from angle `0` to `theta k j` at radius `R_rad k`. -/
noncomputable def A_arc (k : ℕ) (j : Fin k) (t : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..(theta k j),
    g_ray k j t ((R_rad k : ℂ) * Complex.exp (Complex.I * (s : ℂ))) *
      (Complex.I * (R_rad k : ℂ) * Complex.exp (Complex.I * (s : ℂ)))

/-- Rotated half-ray integral `A_ray` from `R_rad k` to `+∞` along angle `theta k j`. -/
noncomputable def A_ray (k : ℕ) (j : Fin k) (t : ℂ) : ℂ :=
  ∫ r in Set.Ioi (R_rad k),
    g_ray k j t ((r : ℂ) * Complex.exp (Complex.I * (theta k j : ℂ))) *
      Complex.exp (Complex.I * (theta k j : ℂ))

/-- Holomorphic contour continuation of `A_series k` on `sectorS k`. -/
noncomputable def A_contour (k : ℕ) (t : ℂ) : ℂ :=
  A_mid k t +
    (2 / ((k : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) *
      ∑ j : Fin k, (A_arc k j t + A_ray k j t)

lemma A_mid_differentiable {k : ℕ} (hk : 1 ≤ k) : Differentiable ℂ (A_mid k) := by
  intro t₀
  have hdef : A_mid k = fun t => ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ x in (-R_rad k)..(R_rad k), E_k k (-t * H_C k (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2)) := rfl
  rw [hdef]
  refine DifferentiableAt.const_mul ?_ _
  let F : ℂ → ℝ → ℂ := fun t x =>
    E_k k (-t * H_C k (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2))
  let F' : ℂ → ℝ → ℂ := fun t x =>
    (deriv (E_k k) (-t * H_C k (x : ℂ)) * (-H_C k (x : ℂ))) * Complex.exp (-((x : ℂ) ^ 2 / 2))
  have hderiv_cont : Continuous (deriv (E_k k)) := by
    have h1 := ((E_k_differentiable hk).differentiableOn.deriv isOpen_univ).continuousOn
    exact continuousOn_univ.mp h1
  have hH_cont : Continuous (fun x : ℝ => H_C k (x : ℂ)) :=
    (H_C_continuous k).comp Complex.continuous_ofReal
  have hF_cont : Continuous (fun p : ℂ × ℝ => F p.1 p.2) := by
    dsimp [F]
    exact ((E_k_differentiable hk).continuous.comp
      ((continuous_fst.neg).mul (hH_cont.comp continuous_snd))).mul
      (Complex.continuous_exp.comp
        ((((Complex.continuous_ofReal.comp continuous_snd).pow 2).div_const 2).neg))
  have hF'_cont : Continuous (fun p : ℂ × ℝ => F' p.1 p.2) := by
    dsimp [F']
    exact (((hderiv_cont.comp
      ((continuous_fst.neg).mul (hH_cont.comp continuous_snd))).mul
      (hH_cont.comp continuous_snd).neg)).mul
      (Complex.continuous_exp.comp
        ((((Complex.continuous_ofReal.comp continuous_snd).pow 2).div_const 2).neg))
  have hcomp : IsCompact (Metric.closedBall t₀ 1 ×ˢ Set.uIcc (-R_rad k) (R_rad k)) :=
    (isCompact_closedBall t₀ 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -R_rad k) (b := R_rad k)
    (s := Metric.ball t₀ 1) (x₀ := t₀) (F := F) (F' := F') (bound := fun _ => max M 0)
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Filter.Eventually.of_forall (fun t =>
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun x hx t ht => by
      have hmem : (t, x) ∈ Metric.closedBall t₀ 1 ×ˢ Set.uIcc (-R_rad k) (R_rad k) :=
        ⟨Metric.ball_subset_closedBall ht, Set.uIoc_subset_uIcc hx⟩
      exact le_trans (hM (t, x) hmem) (le_max_left _ _)))
    (intervalIntegrable_const)
    (Filter.Eventually.of_forall (fun x _ t _ => by
      have h1 : HasDerivAt (fun w : ℂ => -w * H_C k (x : ℂ)) (-H_C k (x : ℂ)) t := by
        simpa using ((hasDerivAt_id t).neg.mul_const (H_C k (x : ℂ)))
      have h2 := ((E_k_differentiable hk (-t * H_C k (x : ℂ))).hasDerivAt).comp t h1
      exact h2.mul_const _))
  exact hdiff.2.differentiableAt

lemma A_arc_differentiableOn {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    DifferentiableOn ℂ (A_arc k j) (sectorS k) := by
  intro t₀ ht₀
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_sectorS k) t₀ ht₀
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := by positivity
  have hcb_sub : Metric.closedBall t₀ δ' ⊆ sectorS k :=
    Subset.trans (Metric.closedBall_subset_ball (by dsimp [δ']; linarith)) hδ_sub
  let z_arc : ℝ → ℂ := fun s => (R_rad k : ℂ) * Complex.exp (Complex.I * (s : ℂ))
  have hz_norm : ∀ s : ℝ, ‖z_arc s‖ = R_rad k := fun s => by
    dsimp [z_arc]
    have hR0 : 0 ≤ R_rad k := by linarith [R_rad_ge_four k]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_cont : Continuous z_arc :=
    continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hw_cont : Continuous (fun s => w_fn k (z_arc s)) := by
    refine continuous_iff_continuousAt.mpr (fun s => ?_)
    have hgt : R_rad k / 2 < ‖z_arc s‖ := by rw [hz_norm s]; linarith [R_rad_ge_four k]
    exact (w_fn_differentiableAt hk hgt).continuousAt.comp hz_cont.continuousAt
  let F : ℂ → ℝ → ℂ := fun t s =>
    g_ray k j t (z_arc s) * (Complex.I * (R_rad k : ℂ) * Complex.exp (Complex.I * (s : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun t s =>
    (g_ray k j t (z_arc s) *
      (alpha k j * (rootK k t * ((1 / (k : ℂ)) * t⁻¹)) * w_fn k (z_arc s))) *
      (Complex.I * (R_rad k : ℂ) * Complex.exp (Complex.I * (s : ℂ)))
  have hroot_cont : ContinuousOn (rootK k) (Metric.closedBall t₀ δ') := fun t ht =>
    (rootK_differentiableAt (sectorS_mem_slitPlane (hcb_sub ht))).continuousAt.continuousWithinAt
  have hinv_cont : ContinuousOn (fun t : ℂ => t⁻¹) (Metric.closedBall t₀ δ') := fun t ht =>
    (continuousAt_inv₀ (Complex.slitPlane_ne_zero (sectorS_mem_slitPlane (hcb_sub ht)))).continuousWithinAt
  have hF_contOn : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2)
      (Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j)) := by
    dsimp [F, g_ray]
    have h1 : ContinuousOn (fun p : ℂ × ℝ => rootK k p.1)
        (Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j)) :=
      hroot_cont.comp continuousOn_fst (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : ℂ × ℝ => w_fn k (z_arc p.2))
        (Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j)) :=
      (hw_cont.comp continuous_snd).continuousOn
    have h3 : ContinuousOn (fun p : ℂ × ℝ => (z_arc p.2) ^ 2 / 2)
        (Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j)) :=
      (((hz_cont.comp continuous_snd).pow 2).div_const 2).continuousOn
    have h4 : ContinuousOn (fun p : ℂ × ℝ =>
        Complex.I * (R_rad k : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))
        (Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j)) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).continuousOn
    exact (Complex.continuous_exp.comp_continuousOn
      (((continuousOn_const.mul h1).mul h2).sub h3)).mul h4
  have hF'_contOn : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2)
      (Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j)) := by
    dsimp [F', g_ray]
    have h1 : ContinuousOn (fun p : ℂ × ℝ => rootK k p.1)
        (Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j)) :=
      hroot_cont.comp continuousOn_fst (fun p hp => hp.1)
    have h1i : ContinuousOn (fun p : ℂ × ℝ => p.1⁻¹)
        (Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j)) :=
      hinv_cont.comp continuousOn_fst (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : ℂ × ℝ => w_fn k (z_arc p.2))
        (Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j)) :=
      (hw_cont.comp continuous_snd).continuousOn
    have h3 : ContinuousOn (fun p : ℂ × ℝ => (z_arc p.2) ^ 2 / 2)
        (Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j)) :=
      (((hz_cont.comp continuous_snd).pow 2).div_const 2).continuousOn
    have h4 : ContinuousOn (fun p : ℂ × ℝ =>
        Complex.I * (R_rad k : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))
        (Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j)) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).continuousOn
    have hexp : ContinuousOn (fun p : ℂ × ℝ =>
        Complex.exp (alpha k j * rootK k p.1 * w_fn k (z_arc p.2) - (z_arc p.2) ^ 2 / 2))
        (Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j)) :=
      Complex.continuous_exp.comp_continuousOn
        (((continuousOn_const.mul h1).mul h2).sub h3)
    exact (hexp.mul ((continuousOn_const.mul (h1.mul (continuousOn_const.mul h1i))).mul h2)).mul h4
  have hcomp : IsCompact (Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j)) :=
    (isCompact_closedBall t₀ δ').prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_contOn
  have hslice_cont : ∀ t : ℂ, Continuous (F t) := fun t => by
    dsimp [F, g_ray]
    exact (Complex.continuous_exp.comp
      ((continuous_const.mul hw_cont).sub ((hz_cont.pow 2).div_const 2))).mul
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hslice'_cont : Continuous (F' t₀) := by
    dsimp [F', g_ray]
    have hexp : Continuous (fun s : ℝ =>
        Complex.exp (alpha k j * rootK k t₀ * w_fn k (z_arc s) - (z_arc s) ^ 2 / 2)) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul hw_cont).sub ((hz_cont.pow 2).div_const 2))
    exact (hexp.mul (continuous_const.mul hw_cont)).mul
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := theta k j)
    (s := Metric.ball t₀ δ') (x₀ := t₀) (F := F) (F' := F') (bound := fun _ => max M 0)
    (Metric.ball_mem_nhds t₀ hδ'_pos)
    (Filter.Eventually.of_forall (fun t => (hslice_cont t).aestronglyMeasurable))
    ((hslice_cont t₀).intervalIntegrable _ _)
    (hslice'_cont.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun s hs t ht => by
      have hmem : (t, s) ∈ Metric.closedBall t₀ δ' ×ˢ Set.uIcc 0 (theta k j) :=
        ⟨Metric.ball_subset_closedBall ht, Set.uIoc_subset_uIcc hs⟩
      exact le_trans (hM (t, s) hmem) (le_max_left _ _)))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun s _ t ht => by
      have htslit : t ∈ Complex.slitPlane :=
        sectorS_mem_slitPlane (hcb_sub (Metric.ball_subset_closedBall ht))
      have h1 := ((hasDerivAt_rootK (k := k) htslit).const_mul (alpha k j)).mul_const (w_fn k (z_arc s))
      have h2 := (h1.sub_const ((z_arc s) ^ 2 / 2)).cexp
      exact (h2.mul_const _).congr_deriv (by dsimp [F', g_ray])))
  have hdef : A_arc k j = fun t => ∫ s in (0 : ℝ)..(theta k j), F t s := rfl
  rw [hdef]
  exact hdiff.2.differentiableAt

lemma A_ray_differentiableOn {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    DifferentiableOn ℂ (A_ray k j) (sectorS k) := by
  intro t₀ ht₀
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_sectorS k) t₀ ht₀
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := by positivity
  have hcb_sub : Metric.closedBall t₀ δ' ⊆ sectorS k :=
    Subset.trans (Metric.closedBall_subset_ball (by dsimp [δ']; linarith)) hδ_sub
  -- Bound ‖rootK k t * ((1 / k) * t⁻¹)‖ on compact closedBall t₀ δ'
  have hroot_deriv_cont : ContinuousOn (fun t : ℂ => rootK k t * ((1 / (k : ℂ)) * t⁻¹))
      (Metric.closedBall t₀ δ') := by
    refine ContinuousOn.mul ?_ (continuousOn_const.mul ?_)
    · intro t ht
      exact (rootK_differentiableAt (sectorS_mem_slitPlane (hcb_sub ht))).continuousAt.continuousWithinAt
    · intro t ht
      exact (continuousAt_inv₀ (Complex.slitPlane_ne_zero (sectorS_mem_slitPlane (hcb_sub ht)))).continuousWithinAt
  obtain ⟨M_t, hMt⟩ := (isCompact_closedBall t₀ δ').exists_bound_of_continuousOn hroot_deriv_cont
  let z_ray : ℝ → ℂ := fun r => (r : ℂ) * Complex.exp (Complex.I * (theta k j : ℂ))
  have hz_cont : Continuous z_ray :=
    Complex.continuous_ofReal.mul continuous_const
  have hz_norm : ∀ r : ℝ, 0 ≤ r → ‖z_ray r‖ = r := fun r hr => by
    dsimp [z_ray]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_contOn : ContinuousOn (fun r => w_fn k (z_ray r)) (Set.Ioi (R_rad k)) := fun r hr => by
    have hrpos : 0 < r := lt_trans (by linarith [R_rad_ge_four k]) hr
    have hgt : R_rad k / 2 < ‖z_ray r‖ := by
      rw [hz_norm r hrpos.le]; linarith [Set.mem_Ioi.mp hr, R_rad_ge_four k]
    exact ((w_fn_differentiableAt hk hgt).continuousAt.comp hz_cont.continuousAt).continuousWithinAt
  let F : ℂ → ℝ → ℂ := fun t r =>
    g_ray k j t (z_ray r) * Complex.exp (Complex.I * (theta k j : ℂ))
  let F' : ℂ → ℝ → ℂ := fun t r =>
    (g_ray k j t (z_ray r) *
      (alpha k j * (rootK k t * ((1 / (k : ℂ)) * t⁻¹)) * w_fn k (z_ray r))) *
      Complex.exp (Complex.I * (theta k j : ℂ))
  have hF_meas : ∀ t, AEStronglyMeasurable (F t) (volume.restrict (Set.Ioi (R_rad k))) := fun t => by
    have hcont : ContinuousOn (F t) (Set.Ioi (R_rad k)) := by
      dsimp [F, g_ray]
      exact (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_contOn).sub
          (((hz_cont.pow 2).div_const 2).continuousOn))).mul continuousOn_const
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Set.Ioi (R_rad k))) := by
    have hcont : ContinuousOn (F' t₀) (Set.Ioi (R_rad k)) := by
      dsimp [F', g_ray]
      have hexp : ContinuousOn (fun r : ℝ =>
          Complex.exp (alpha k j * rootK k t₀ * w_fn k (z_ray r) - (z_ray r) ^ 2 / 2))
          (Set.Ioi (R_rad k)) :=
        Complex.continuous_exp.comp_continuousOn
          ((continuousOn_const.mul hw_contOn).sub
            (((hz_cont.pow 2).div_const 2).continuousOn))
      exact (hexp.mul (continuousOn_const.mul hw_contOn)).mul continuousOn_const
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hck_pos : 0 < c_k k / 2 := div_pos (c_k_pos hk) (by norm_num)
  have hexp_theta_norm : ‖Complex.exp (Complex.I * (theta k j : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hF0_int : Integrable (F t₀) (volume.restrict (Set.Ioi (R_rad k))) := by
    have hdom : Integrable (fun r : ℝ => Real.exp (-(c_k k / 2) * r ^ 2))
        (volume.restrict (Set.Ioi (R_rad k))) := by
      have hi := (integrable_abs_pow_mul_exp_neg_sq hck_pos 0).restrict
        (s := Set.Ioi (R_rad k))
      refine hi.congr (Filter.Eventually.of_forall (fun r => by simp))
    refine hdom.mono' (hF_meas t₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_half : R_rad k / 2 ≤ r := by linarith [Set.mem_Ioi.mp hr, R_rad_ge_four k]
    dsimp [F, g_ray, z_ray]
    rw [norm_mul, Complex.norm_exp, hexp_theta_norm, mul_one]
    exact Real.exp_le_exp.mpr (ray_exponent_re_le hk j ht₀ hr_half)
  let B : ℝ := max M_t 0 * (2 / c_fact k)
  let bound : ℝ → ℝ := fun r => B * (|r| ^ 2 * Real.exp (-(c_k k / 2) * r ^ 2))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (R_rad k))) :=
    ((integrable_abs_pow_mul_exp_neg_sq hck_pos 2).restrict).const_mul B
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (R_rad k)))
    (s := Metric.ball t₀ δ') (x₀ := t₀) (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds t₀ hδ'_pos)
    (Filter.Eventually.of_forall hF_meas)
    hF0_int
    hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr t ht
      have hrpos : 0 < r := lt_trans (by linarith [R_rad_ge_four k]) (Set.mem_Ioi.mp hr)
      have hr_half : R_rad k / 2 ≤ r := by linarith [Set.mem_Ioi.mp hr, R_rad_ge_four k]
      have ht_cb : t ∈ Metric.closedBall t₀ δ' := Metric.ball_subset_closedBall ht
      have ht_S : t ∈ sectorS k := hcb_sub ht_cb
      dsimp [F', g_ray, z_ray, bound, B]
      rw [norm_mul, norm_mul, Complex.norm_exp, norm_mul, norm_mul, hexp_theta_norm, mul_one]
      have hα : ‖alpha k j‖ = 1 := by
        rw [← exp_I_phi k j, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      rw [hα, one_mul]
      have hexp_le : Real.exp ((alpha k j * rootK k t *
          w_fn k ((r : ℂ) * Complex.exp (Complex.I * (theta k j : ℂ))) -
          ((r : ℂ) * Complex.exp (Complex.I * (theta k j : ℂ))) ^ 2 / 2).re) ≤
          Real.exp (-(c_k k / 2) * r ^ 2) :=
        Real.exp_le_exp.mpr (ray_exponent_re_le hk j ht_S hr_half)
      have hMt_le : ‖rootK k t * ((1 / (k : ℂ)) * t⁻¹)‖ ≤ max M_t 0 :=
        le_trans (hMt t ht_cb) (le_max_left _ _)
      have hw_le : ‖w_fn k ((r : ℂ) * Complex.exp (Complex.I * (theta k j : ℂ)))‖ ≤
          (2 / c_fact k) * r ^ 2 := by
        have hz_n : ‖(r : ℂ) * Complex.exp (Complex.I * (theta k j : ℂ))‖ = r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le, hexp_theta_norm, mul_one]
        have h1 := w_fn_norm_le hk (z := (r : ℂ) * Complex.exp (Complex.I * (theta k j : ℂ)))
          (by rw [hz_n]; exact hr_half)
        rw [hz_n] at h1
        calc ‖w_fn k ((r : ℂ) * Complex.exp (Complex.I * (theta k j : ℂ)))‖
            ≤ 2 * r ^ 2 / c_fact k := h1
          _ = (2 / c_fact k) * r ^ 2 := by ring
      have hprod_le : ‖rootK k t * ((1 / (k : ℂ)) * t⁻¹)‖ *
          ‖w_fn k ((r : ℂ) * Complex.exp (Complex.I * (theta k j : ℂ)))‖ ≤
          max M_t 0 * ((2 / c_fact k) * r ^ 2) :=
        mul_le_mul hMt_le hw_le (norm_nonneg _) (le_max_right _ _)
      calc Real.exp _ * (‖rootK k t * ((1 / (k : ℂ)) * t⁻¹)‖ * ‖w_fn k _‖)
          ≤ Real.exp (-(c_k k / 2) * r ^ 2) * (max M_t 0 * ((2 / c_fact k) * r ^ 2)) :=
            mul_le_mul hexp_le hprod_le (by positivity) (Real.exp_pos _).le
        _ = max M_t 0 * (2 / c_fact k) * (|r| ^ 2 * Real.exp (-(c_k k / 2) * r ^ 2)) := by
            rw [sq_abs]; ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _ t ht
      have htslit : t ∈ Complex.slitPlane :=
        sectorS_mem_slitPlane (hcb_sub (Metric.ball_subset_closedBall ht))
      have h1 := ((hasDerivAt_rootK (k := k) htslit).const_mul (alpha k j)).mul_const (w_fn k (z_ray r))
      have h2 := (h1.sub_const ((z_ray r) ^ 2 / 2)).cexp
      exact (h2.mul_const _).congr_deriv (by dsimp [F', g_ray]))
  have hdef : A_ray k j = fun t => ∫ r in Set.Ioi (R_rad k), F t r := rfl
  rw [hdef]
  exact hdiff.2.differentiableAt

lemma A_contour_analyticOnNhd {k : ℕ} (hk : 3 ≤ k) :
    AnalyticOnNhd ℂ (A_contour k) (sectorS k) := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_sectorS k)
  have hdef : A_contour k = fun t => A_mid k t +
      (2 / ((k : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) *
        ∑ j : Fin k, (A_arc k j t + A_ray k j t) := rfl
  rw [hdef]
  refine ((A_mid_differentiable (by omega)).differentiableOn).add ?_
  refine DifferentiableOn.const_mul ?_ _
  exact DifferentiableOn.fun_sum (fun j _ =>
    (A_arc_differentiableOn hk j).add (A_ray_differentiableOn hk j))

/-- Small real radius `r_small k` on which 1D FTC rotates each ray smoothly from angle `0` to `theta k j`. -/
noncomputable def r_small (k : ℕ) : ℝ :=
  min (R_conv k / 4) ((c_k k * c_fact k / 16) ^ k)

lemma r_small_pos {k : ℕ} (hk : 3 ≤ k) : 0 < r_small k := by
  dsimp [r_small]
  exact lt_min (div_pos (R_conv_pos k) (by norm_num))
    (pow_pos (div_pos (mul_pos (c_k_pos hk) (c_fact_pos k)) (by norm_num)) k)

/-- Uniform Gaussian decay along rays near `s₁ ∈ uIcc 0 (theta k j)` for small positive real `t`. -/
lemma small_t_ray_exponent_re_le {k : ℕ} (hk : 3 ≤ k) (j : Fin k)
    {t : ℝ} (ht0 : 0 < t) (ht : t < r_small k)
    {s₁ s : ℝ} (hs₁ : s₁ ∈ Set.uIcc 0 (theta k j)) (hs : s ∈ Metric.ball s₁ (c_k k / 8))
    {r : ℝ} (hr : R_rad k / 2 ≤ r) :
    (alpha k j * rootK k (t : ℂ) * w_fn k ((r : ℂ) * Complex.exp (Complex.I * (s : ℂ))) -
      ((r : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ^ 2 / 2).re ≤
      -(c_k k / 4) * r ^ 2 := by
  have hrpos : 0 < r := by linarith [R_rad_ge_four k]
  let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (s : ℂ))
  have hznorm : ‖z‖ = r := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  -- Bound ‖rootK k (t : ℂ)‖ ≤ c_k k * c_fact k / 16
  have hroot_le : ‖rootK k (t : ℂ)‖ ≤ c_k k * c_fact k / 16 := by
    have hk_ne : k ≠ 0 := by omega
    have hpow : ‖rootK k (t : ℂ)‖ ^ k ≤ (c_k k * c_fact k / 16) ^ k := by
      rw [← norm_pow, rootK_pow (by omega) (Complex.ofReal_ne_zero.mpr ht0.ne'),
        Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact (lt_of_lt_of_le ht (min_le_right _ _)).le
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (div_nonneg (mul_nonneg (c_k_pos hk).le (c_fact_pos k).le) (by norm_num)) hk_ne).mp hpow
  -- First term ≤ (c_k k / 8) * r^2
  have hfirst : (alpha k j * rootK k (t : ℂ) * w_fn k z).re ≤ (c_k k / 8) * r ^ 2 := by
    calc (alpha k j * rootK k (t : ℂ) * w_fn k z).re
        ≤ ‖alpha k j * rootK k (t : ℂ) * w_fn k z‖ := Complex.re_le_norm _
      _ = ‖alpha k j‖ * ‖rootK k (t : ℂ)‖ * ‖w_fn k z‖ := by rw [norm_mul, norm_mul]
      _ = ‖rootK k (t : ℂ)‖ * ‖w_fn k z‖ := by
          rw [← exp_I_phi k j, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
      _ ≤ (c_k k * c_fact k / 16) * ((2 / c_fact k) * r ^ 2) := by
          refine mul_le_mul hroot_le ?_ (norm_nonneg _)
            (div_nonneg (mul_nonneg (c_k_pos hk).le (c_fact_pos k).le) (by norm_num))
          have h1 := w_fn_norm_le hk (z := z) (by rw [hznorm]; exact hr)
          rw [hznorm] at h1
          calc ‖w_fn k z‖ ≤ 2 * r ^ 2 / c_fact k := h1
            _ = (2 / c_fact k) * r ^ 2 := by ring
      _ = (c_k k / 8) * r ^ 2 := by
          have hcf := (c_fact_pos k).ne'
          field_simp [hcf]; ring
  -- Second term: cos(2*s) ≥ 3 * c_k k / 4
  have hs₁_abs : |s₁| ≤ |theta k j| := by
    rw [Set.mem_uIcc] at hs₁
    rcases hs₁ with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [abs_of_nonneg h0, abs_of_nonneg (le_trans h0 h1)]; exact h1
    · rw [abs_of_nonpos h0, abs_of_nonpos (le_trans h1 h0)]; linarith
  have hcos1 : c_k k ≤ Real.cos (2 * s₁) := cos_two_s_ge_c_k hk j hs₁_abs
  have hdist : |s - s₁| < c_k k / 8 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hs
  have hlip := Real.abs_cos_sub_cos_le (2 * s) (2 * s₁)
  have hcos2 : 3 * c_k k / 4 ≤ Real.cos (2 * s) := by
    have hdiff : |2 * s - 2 * s₁| = 2 * |s - s₁| := by
      rw [show 2 * s - 2 * s₁ = 2 * (s - s₁) by ring, abs_mul, abs_of_pos (by norm_num)]
    rw [hdiff] at hlip
    have hle := (abs_le.mp hlip).1
    linarith
  have hsecond : (z ^ 2 / 2).re ≥ (3 * c_k k / 8) * r ^ 2 := by
    have hzsq : z ^ 2 / 2 = ((r ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * s : ℝ) : ℂ)) := by
      dsimp [z]
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast; ring_nf
    rw [hzsq, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    nlinarith [sq_nonneg r]
  rw [Complex.sub_re]
  linarith

/-- 1D FTC ray-rotation identity for a single ray `j` and small positive `t < r_small k`. -/
lemma ray_rotation_eq {k : ℕ} (hk : 3 ≤ k) (j : Fin k) {t : ℝ} (ht0 : 0 < t) (ht : t < r_small k) :
    ∫ r in Set.Ioi (R_rad k), g_ray k j (t : ℂ) (r : ℂ) =
      A_arc k j (t : ℂ) + A_ray k j (t : ℂ) := by
  obtain ⟨C_w, hCw_pos, hCw⟩ := deriv_w_fn_norm_le hk
  let z_pt : ℝ → ℝ → ℂ := fun r s => (r : ℂ) * Complex.exp (Complex.I * (s : ℂ))
  let f : ℝ → ℝ → ℂ := fun s r => g_ray k j (t : ℂ) (z_pt r s) * Complex.exp (Complex.I * (s : ℂ))
  let G' : ℂ → ℂ := fun z =>
    g_ray k j (t : ℂ) z * (alpha k j * rootK k (t : ℂ) * deriv (w_fn k) z - z)
  let f_s : ℝ → ℝ → ℂ := fun s r =>
    G' (z_pt r s) * (Complex.I * z_pt r s) * Complex.exp (Complex.I * (s : ℂ)) +
      g_ray k j (t : ℂ) (z_pt r s) * (Complex.I * Complex.exp (Complex.I * (s : ℂ)))
  let I_ray : ℝ → ℂ := fun s => ∫ r in Set.Ioi (R_rad k), f s r
  have hz_norm : ∀ r s : ℝ, 0 ≤ r → ‖z_pt r s‖ = r := fun r s hr => by
    dsimp [z_pt]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hG_deriv : ∀ z : ℂ, R_rad k / 2 < ‖z‖ → HasDerivAt (g_ray k j (t : ℂ)) (G' z) z := by
    intro z hz
    have h1 := ((w_fn_differentiableAt hk hz).hasDerivAt.const_mul (alpha k j * rootK k (t : ℂ)))
    have h2 : HasDerivAt (fun w : ℂ => w ^ 2 / 2) z z := by
      simpa using ((hasDerivAt_pow 2 z).div_const (2 : ℂ))
    exact (h1.sub h2).cexp
  have hck4_pos : 0 < c_k k / 4 := div_pos (c_k_pos hk) (by norm_num)
  -- For any s₁ ∈ uIcc 0 (theta k j), compute HasDerivAt I_ray at s₁
  have hI_deriv : ∀ s₁ ∈ Set.uIcc 0 (theta k j),
      HasDerivAt I_ray
        (-(g_ray k j (t : ℂ) (z_pt (R_rad k) s₁) *
          (Complex.I * (R_rad k : ℂ) * Complex.exp (Complex.I * (s₁ : ℂ))))) s₁ := by
    intro s₁ hs₁
    -- Step A: Continuity in r on Ioi (R_rad k) for f s and f_s s
    have hcont_z : ∀ s : ℝ, Continuous (fun r : ℝ => z_pt r s) := fun s =>
      Complex.continuous_ofReal.mul continuous_const
    have hcont_w : ∀ s : ℝ, ContinuousOn (fun r : ℝ => w_fn k (z_pt r s)) (Set.Ioi (R_rad k)) := by
      intro s r hr
      have hrpos : 0 < r := lt_trans (by linarith [R_rad_ge_four k]) (Set.mem_Ioi.mp hr)
      have hgt : R_rad k / 2 < ‖z_pt r s‖ := by
        rw [hz_norm r s hrpos.le]; linarith [Set.mem_Ioi.mp hr, R_rad_ge_four k]
      exact (ContinuousAt.comp (g := w_fn k) (f := fun u : ℝ => z_pt u s)
        (w_fn_differentiableAt hk hgt).continuousAt ((hcont_z s).continuousAt)).continuousWithinAt
    have hcont_dw : ∀ s : ℝ, ContinuousOn (fun r : ℝ => deriv (w_fn k) (z_pt r s)) (Set.Ioi (R_rad k)) := by
      intro s r hr
      have hrpos : 0 < r := lt_trans (by linarith [R_rad_ge_four k]) (Set.mem_Ioi.mp hr)
      have hgt : R_rad k / 2 < ‖z_pt r s‖ := by
        rw [hz_norm r s hrpos.le]; linarith [Set.mem_Ioi.mp hr, R_rad_ge_four k]
      have hopen : IsOpen {w : ℂ | R_rad k / 2 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hdiff_on : DifferentiableOn ℂ (w_fn k) {w : ℂ | R_rad k / 2 < ‖w‖} :=
        fun w hw => (w_fn_differentiableAt hk hw).differentiableWithinAt
      have hderiv_cont := (hdiff_on.deriv hopen).continuousOn
      exact (ContinuousAt.comp (g := deriv (w_fn k)) (f := fun u : ℝ => z_pt u s)
        (hderiv_cont.continuousAt (hopen.mem_nhds hgt)) ((hcont_z s).continuousAt)).continuousWithinAt
    have hf_meas : ∀ s : ℝ, AEStronglyMeasurable (f s) (volume.restrict (Set.Ioi (R_rad k))) := fun s => by
      have hcont : ContinuousOn (f s) (Set.Ioi (R_rad k)) := by
        dsimp [f, g_ray]
        exact (Complex.continuous_exp.comp_continuousOn
          ((continuousOn_const.mul (hcont_w s)).sub
            ((((hcont_z s).pow 2).div_const 2).continuousOn))).mul continuousOn_const
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hfs_meas : ∀ s : ℝ, AEStronglyMeasurable (f_s s) (volume.restrict (Set.Ioi (R_rad k))) := fun s => by
      have hcont : ContinuousOn (f_s s) (Set.Ioi (R_rad k)) := by
        dsimp [f_s, G', g_ray]
        have hexp : ContinuousOn (fun r : ℝ =>
            Complex.exp (alpha k j * rootK k (t : ℂ) * w_fn k (z_pt r s) - (z_pt r s) ^ 2 / 2))
            (Set.Ioi (R_rad k)) :=
          Complex.continuous_exp.comp_continuousOn
            ((continuousOn_const.mul (hcont_w s)).sub
              ((((hcont_z s).pow 2).div_const 2).continuousOn))
        exact (((hexp.mul ((continuousOn_const.mul (hcont_dw s)).sub (hcont_z s).continuousOn)).mul
          (continuousOn_const.mul (hcont_z s).continuousOn)).mul continuousOn_const).add
          (hexp.mul continuousOn_const)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    -- Step B: Dominated bound for f_s on ball s₁ (c_k k / 8)
    let M_d : ℝ := ‖rootK k (t : ℂ)‖ * C_w + 1
    let bound : ℝ → ℝ := fun r =>
      M_d * (|r| ^ 2 * Real.exp (-(c_k k / 4) * r ^ 2)) + Real.exp (-(c_k k / 4) * r ^ 2)
    have hbound_int : Integrable bound (volume.restrict (Set.Ioi (R_rad k))) := by
      have hi2 := ((integrable_abs_pow_mul_exp_neg_sq hck4_pos 2).restrict
        (s := Set.Ioi (R_rad k))).const_mul M_d
      have hi0 : Integrable (fun r : ℝ => Real.exp (-(c_k k / 4) * r ^ 2))
          (volume.restrict (Set.Ioi (R_rad k))) := by
        have := (integrable_abs_pow_mul_exp_neg_sq hck4_pos 0).restrict
          (s := Set.Ioi (R_rad k))
        exact this.congr (Filter.Eventually.of_forall (fun r => by simp))
      exact hi2.add hi0
    have hfs_le : ∀ r ∈ Set.Ioi (R_rad k), ∀ s ∈ Metric.ball s₁ (c_k k / 8),
        ‖f_s s r‖ ≤ bound r := by
      intro r hr s hs
      have hrpos : 0 < r := lt_trans (by linarith [R_rad_ge_four k]) (Set.mem_Ioi.mp hr)
      have hr_half : R_rad k / 2 ≤ r := by linarith [Set.mem_Ioi.mp hr, R_rad_ge_four k]
      have hz_gt : R_rad k / 2 < ‖z_pt r s‖ := by
        rw [hz_norm r s hrpos.le]; linarith [Set.mem_Ioi.mp hr, R_rad_ge_four k]
      have hG_le : ‖g_ray k j (t : ℂ) (z_pt r s)‖ ≤ Real.exp (-(c_k k / 4) * r ^ 2) := by
        dsimp [g_ray, z_pt]
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr (small_t_ray_exponent_re_le hk j ht0 ht hs₁ hs hr_half)
      have hα : ‖alpha k j‖ = 1 := by
        rw [← exp_I_phi k j, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have hexp_s : ‖Complex.exp (Complex.I * (s : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have hG'_le : ‖G' (z_pt r s)‖ ≤ Real.exp (-(c_k k / 4) * r ^ 2) * (M_d * r) := by
        dsimp [G']
        rw [norm_mul]
        refine mul_le_mul hG_le ?_ (norm_nonneg _) (Real.exp_pos _).le
        calc ‖alpha k j * rootK k (t : ℂ) * deriv (w_fn k) (z_pt r s) - z_pt r s‖
            ≤ ‖alpha k j * rootK k (t : ℂ) * deriv (w_fn k) (z_pt r s)‖ + ‖z_pt r s‖ :=
              norm_sub_le _ _
          _ = ‖rootK k (t : ℂ)‖ * ‖deriv (w_fn k) (z_pt r s)‖ + r := by
              rw [norm_mul, norm_mul, hα, one_mul, hz_norm r s hrpos.le]
          _ ≤ ‖rootK k (t : ℂ)‖ * (C_w * r) + r := by
              gcongr
              have h1 := hCw (z_pt r s) hz_gt
              simpa [hz_norm r s hrpos.le] using h1
          _ = M_d * r := by dsimp [M_d]; ring
      dsimp [f_s, bound]
      calc ‖G' (z_pt r s) * (Complex.I * z_pt r s) * Complex.exp (Complex.I * (s : ℂ)) +
              g_ray k j (t : ℂ) (z_pt r s) * (Complex.I * Complex.exp (Complex.I * (s : ℂ)))‖
          ≤ ‖G' (z_pt r s) * (Complex.I * z_pt r s) * Complex.exp (Complex.I * (s : ℂ))‖ +
              ‖g_ray k j (t : ℂ) (z_pt r s) * (Complex.I * Complex.exp (Complex.I * (s : ℂ)))‖ :=
            norm_add_le _ _
        _ = ‖G' (z_pt r s)‖ * r + ‖g_ray k j (t : ℂ) (z_pt r s)‖ := by
            have hterm1 : ‖G' (z_pt r s) * (Complex.I * z_pt r s) * Complex.exp (Complex.I * (s : ℂ))‖ =
                ‖G' (z_pt r s)‖ * r := by
              have hIz : ‖Complex.I * z_pt r s‖ = r := by
                rw [norm_mul, Complex.norm_I, one_mul, hz_norm r s hrpos.le]
              rw [norm_mul, norm_mul, hIz, hexp_s, mul_one]
            have hterm2 : ‖g_ray k j (t : ℂ) (z_pt r s) * (Complex.I * Complex.exp (Complex.I * (s : ℂ)))‖ =
                ‖g_ray k j (t : ℂ) (z_pt r s)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hexp_s, mul_one]
            rw [hterm1, hterm2]
        _ ≤ (Real.exp (-(c_k k / 4) * r ^ 2) * (M_d * r)) * r + Real.exp (-(c_k k / 4) * r ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right hG'_le hrpos.le) hG_le
        _ = M_d * (|r| ^ 2 * Real.exp (-(c_k k / 4) * r ^ 2)) + Real.exp (-(c_k k / 4) * r ^ 2) := by
            rw [sq_abs]; ring
    have hexp_s₁_norm : ‖Complex.exp (Complex.I * (s₁ : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hck8_pos : 0 < c_k k / 8 := div_pos (c_k_pos hk) (by norm_num)
    have hf0_int : Integrable (f s₁) (volume.restrict (Set.Ioi (R_rad k))) := by
      have hi0 : Integrable (fun r : ℝ => Real.exp (-(c_k k / 4) * r ^ 2))
          (volume.restrict (Set.Ioi (R_rad k))) := by
        have := (integrable_abs_pow_mul_exp_neg_sq hck4_pos 0).restrict
          (s := Set.Ioi (R_rad k))
        exact this.congr (Filter.Eventually.of_forall (fun r => by simp))
      refine hi0.mono' (hf_meas s₁) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_half : R_rad k / 2 ≤ r := by linarith [Set.mem_Ioi.mp hr, R_rad_ge_four k]
      dsimp [f, g_ray, z_pt]
      rw [norm_mul, Complex.norm_exp, hexp_s₁_norm, mul_one]
      exact Real.exp_le_exp.mpr
        (small_t_ray_exponent_re_le hk j ht0 ht hs₁ (Metric.mem_ball_self hck8_pos) hr_half)
    -- Step C: Differentiate I_ray under the integral sign at s₁
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi (R_rad k)))
      (s := Metric.ball s₁ (c_k k / 8)) (x₀ := s₁) (F := f) (F' := f_s) (bound := bound)
      (Metric.ball_mem_nhds s₁ (div_pos (c_k_pos hk) (by norm_num)))
      (Filter.Eventually.of_forall hf_meas)
      hf0_int
      (hfs_meas s₁)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr s hs
        exact hfs_le r hr s hs)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr s _
        have hrpos : 0 < r := lt_trans (by linarith [R_rad_ge_four k]) (Set.mem_Ioi.mp hr)
        have hz_gt : R_rad k / 2 < ‖z_pt r s‖ := by
          rw [hz_norm r s hrpos.le]; linarith [Set.mem_Ioi.mp hr, R_rad_ge_four k]
        have hexp_d : HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
            (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
          have h1 : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
          simpa [mul_comm] using h1.cexp
        have hz_d : HasDerivAt (fun u : ℝ => z_pt r u) (Complex.I * z_pt r s) s := by
          simpa [z_pt, mul_left_comm, mul_assoc] using hexp_d.const_mul (r : ℂ)
        have hG_d : HasDerivAt (fun u : ℝ => g_ray k j (t : ℂ) (z_pt r u))
            (G' (z_pt r s) * (Complex.I * z_pt r s)) s :=
          (((hG_deriv (z_pt r s) hz_gt).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hz_d).congr_deriv
            (by simp [smul_eq_mul, mul_comm])
        exact (hG_d.mul hexp_d).congr_deriv (by dsimp [f_s]))
    -- Step D: Evaluate ∫_{R}^∞ f_s s₁ r dr via 1D FTC in r!
    have hFTC_r : ∫ r in Set.Ioi (R_rad k), f_s s₁ r =
        -(g_ray k j (t : ℂ) (z_pt (R_rad k) s₁) *
          (Complex.I * (R_rad k : ℂ) * Complex.exp (Complex.I * (s₁ : ℂ)))) := by
      let H_ant : ℝ → ℂ := fun r => Complex.I * z_pt r s₁ * g_ray k j (t : ℂ) (z_pt r s₁)
      have hH_cont : ContinuousWithinAt H_ant (Set.Ici (R_rad k)) (R_rad k) := by
        have hgt : R_rad k / 2 < ‖z_pt (R_rad k) s₁‖ := by
          rw [hz_norm (R_rad k) s₁ (by linarith [R_rad_ge_four k])]; linarith [R_rad_ge_four k]
        have hc1 : ContinuousAt (fun r : ℝ => Complex.I * z_pt r s₁) (R_rad k) :=
          continuousAt_const.mul (hcont_z s₁).continuousAt
        have hc2 : ContinuousAt (fun r : ℝ => g_ray k j (t : ℂ) (z_pt r s₁)) (R_rad k) :=
          ContinuousAt.comp (g := g_ray k j (t : ℂ)) (f := fun u : ℝ => z_pt u s₁)
            (hG_deriv (z_pt (R_rad k) s₁) hgt).continuousAt ((hcont_z s₁).continuousAt)
        exact (hc1.mul hc2).continuousWithinAt
      have hH_deriv : ∀ r ∈ Set.Ioi (R_rad k), HasDerivAt H_ant (f_s s₁ r) r := by
        intro r hr
        have hrpos : 0 < r := lt_trans (by linarith [R_rad_ge_four k]) (Set.mem_Ioi.mp hr)
        have hz_gt : R_rad k / 2 < ‖z_pt r s₁‖ := by
          rw [hz_norm r s₁ hrpos.le]; linarith [Set.mem_Ioi.mp hr, R_rad_ge_four k]
        have hz_dr : HasDerivAt (fun u : ℝ => z_pt u s₁) (Complex.exp (Complex.I * (s₁ : ℂ))) r := by
          simpa [z_pt] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const
            (Complex.exp (Complex.I * (s₁ : ℂ)))
        have hG_dr : HasDerivAt (fun u : ℝ => g_ray k j (t : ℂ) (z_pt u s₁))
            (G' (z_pt r s₁) * Complex.exp (Complex.I * (s₁ : ℂ))) r := by
          have h1 := ((hG_deriv (z_pt r s₁) hz_gt).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hz_dr
          refine h1.congr_deriv ?_
          simp [smul_eq_mul, mul_comm]
        have hprod := (hz_dr.const_mul Complex.I).mul hG_dr
        exact hprod.congr_deriv (by dsimp [f_s]; ring)
      have hH_tendsto : Filter.Tendsto H_ant Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun r : ℝ => |r| ^ 1 * Real.exp (-(c_k k / 4) * r ^ 2))
          ?_ (tendsto_abs_pow_mul_exp_neg_sq_atTop hck4_pos 1)
        filter_upwards [Filter.eventually_ge_atTop (R_rad k)] with r hr
        have hrpos : 0 < r := by linarith [R_rad_ge_four k]
        have hr_half : R_rad k / 2 ≤ r := by linarith [R_rad_ge_four k]
        dsimp [H_ant, g_ray, z_pt]
        rw [abs_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_I, one_mul,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
          hexp_s₁_norm, mul_one, Complex.norm_exp, pow_one, abs_of_pos hrpos]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (small_t_ray_exponent_re_le hk j ht0 ht hs₁
            (Metric.mem_ball_self hck8_pos) hr_half)) hrpos.le
      have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
        hH_cont hH_deriv hdiff.1 hH_tendsto
      rw [hftc, zero_sub]
      dsimp [H_ant, z_pt]
      ring
    exact hdiff.2.congr_deriv hFTC_r
  -- Integrate I_ray' from 0 to theta k j!
  have harc_cont : ContinuousOn (fun s : ℝ =>
      -(g_ray k j (t : ℂ) (z_pt (R_rad k) s) *
        (Complex.I * (R_rad k : ℂ) * Complex.exp (Complex.I * (s : ℂ)))))
      (Set.uIcc 0 (theta k j)) := by
    refine Continuous.continuousOn ?_
    have hz_s : Continuous (fun s : ℝ => z_pt (R_rad k) s) :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hw_s : Continuous (fun s : ℝ => w_fn k (z_pt (R_rad k) s)) := by
      refine continuous_iff_continuousAt.mpr (fun s => ?_)
      have hgt : R_rad k / 2 < ‖z_pt (R_rad k) s‖ := by
        rw [hz_norm (R_rad k) s (by linarith [R_rad_ge_four k])]; linarith [R_rad_ge_four k]
      exact (w_fn_differentiableAt hk hgt).continuousAt.comp hz_s.continuousAt
    have hG_s : Continuous (fun s : ℝ => g_ray k j (t : ℂ) (z_pt (R_rad k) s)) := by
      dsimp [g_ray]
      exact Complex.continuous_exp.comp ((continuous_const.mul hw_s).sub ((hz_s.pow 2).div_const 2))
    exact (hG_s.mul (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).neg
  have hftc_s := intervalIntegral.integral_eq_sub_of_hasDerivAt hI_deriv harc_cont.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hftc_s
  have hI0 : I_ray 0 = ∫ r in Set.Ioi (R_rad k), g_ray k j (t : ℂ) (r : ℂ) := by
    dsimp [I_ray, f, z_pt]
    simp
  have hItheta : I_ray (theta k j) = A_ray k j (t : ℂ) := rfl
  have harc_eq : ∫ s in (0 : ℝ)..(theta k j),
      g_ray k j (t : ℂ) (z_pt (R_rad k) s) *
        (Complex.I * (R_rad k : ℂ) * Complex.exp (Complex.I * (s : ℂ))) = A_arc k j (t : ℂ) := rfl
  rw [harc_eq, hItheta, hI0] at hftc_s
  linear_combination hftc_s

/-- On small positive real `t ∈ (0, r_small k)`, `A_contour k t = A_series k t`. -/
lemma A_contour_eq_A_series_small {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht0 : 0 < t) (ht : t < r_small k) :
    A_contour k (t : ℂ) = A_series k (t : ℂ) := by
  have ht_half : t < R_conv k / 2 := by
    have := lt_of_lt_of_le ht (min_le_left _ _)
    linarith [R_conv_pos k]
  rw [A_series_eq_integral_E_k ht0.le ht_half]
  -- Rewrite Gaussian integral as Lebesgue integral with density
  let φ : ℝ → ℂ := fun x => E_k k (-(t : ℂ) * H_C k (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2))
  have hgauss : ∫ x : ℝ, E_k k (-(t : ℂ) * H_C k (x : ℂ)) ∂(gaussianReal 0 1) =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ x : ℝ, φ x := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    rw [← integral_const_mul]
    congr 1; ext x
    rw [Complex.real_smul, gaussianPDFReal_std]
    dsimp [φ]
    push_cast
    have hexp : Complex.exp (-(x : ℂ) ^ 2 / 2) = Complex.exp (-((x : ℂ) ^ 2 / 2)) := by
      congr 1; ring
    rw [hexp]; ring
  -- Pointwise identity on |x| ≥ R_rad k / 2: φ x = (k : ℂ)⁻¹ * ∑ j, g_ray k j t (|x| : ℂ)
  have hφ_even : ∀ x : ℝ, φ (-x) = φ x := fun x => by
    dsimp [φ]
    rw [Complex.ofReal_neg, H_C_neg, neg_sq]
  have hφ_eq_sum : ∀ r : ℝ, R_rad k / 2 ≤ r →
      φ r = ((k : ℂ)⁻¹) * ∑ j : Fin k, g_ray k j (t : ℂ) (r : ℂ) := by
    intro r hr
    have hrpos : 0 < r := by linarith [R_rad_ge_four k]
    have hrnorm : R_rad k / 2 ≤ ‖(r : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hrpos.le]; exact hr
    have hpow : (rootK k (t : ℂ) * w_fn k (r : ℂ)) ^ k = (t : ℂ) * H_C k (r : ℂ) := by
      rw [mul_pow, rootK_pow (by omega) (Complex.ofReal_ne_zero.mpr ht0.ne'), w_fn_pow_k hk hrnorm]
    dsimp [φ, g_ray]
    rw [show -(t : ℂ) * H_C k (r : ℂ) = -((t : ℂ) * H_C k (r : ℂ)) by ring,
      ← hpow, E_k_neg_pow (by omega)]
    rw [mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Complex.exp_add]
    congr 1; ring
  have hck4_pos : 0 < c_k k / 4 := div_pos (c_k_pos hk) (by norm_num)
  have hck8_pos : 0 < c_k k / 8 := div_pos (c_k_pos hk) (by norm_num)
  have hg_int : ∀ j : Fin k, Integrable (fun r : ℝ => g_ray k j (t : ℂ) (r : ℂ))
      (volume.restrict (Set.Ioi (R_rad k))) := by
    intro j
    have hi0 : Integrable (fun r : ℝ => Real.exp (-(c_k k / 4) * r ^ 2))
        (volume.restrict (Set.Ioi (R_rad k))) := by
      have := (integrable_abs_pow_mul_exp_neg_sq hck4_pos 0).restrict
        (s := Set.Ioi (R_rad k))
      exact this.congr (Filter.Eventually.of_forall (fun r => by simp))
    have hcont : ContinuousOn (fun r : ℝ => g_ray k j (t : ℂ) (r : ℂ)) (Set.Ioi (R_rad k)) := by
      dsimp [g_ray]
      refine Complex.continuous_exp.comp_continuousOn ?_
      refine (continuousOn_const.mul ?_).sub
        (((Complex.continuous_ofReal.pow 2).div_const 2).continuousOn)
      intro r hr
      have hrpos : 0 < r := lt_trans (by linarith [R_rad_ge_four k]) (Set.mem_Ioi.mp hr)
      have hgt : R_rad k / 2 < ‖(r : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hrpos.le]
        linarith [Set.mem_Ioi.mp hr, R_rad_ge_four k]
      exact ((w_fn_differentiableAt hk hgt).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    refine hi0.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_half : R_rad k / 2 ≤ r := by linarith [Set.mem_Ioi.mp hr, R_rad_ge_four k]
    have h0mem : (0 : ℝ) ∈ Set.uIcc 0 (theta k j) := Set.left_mem_uIcc
    have hle := small_t_ray_exponent_re_le hk j ht0 ht h0mem (Metric.mem_ball_self hck8_pos) hr_half
    dsimp [g_ray]
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simpa using hle)
  -- Global integrability of φ on ℝ
  have hφ_cont : Continuous φ := by
    dsimp [φ]
    exact ((E_k_differentiable (by omega)).continuous.comp
      (continuous_const.mul ((H_C_continuous k).comp Complex.continuous_ofReal))).mul
      (Complex.continuous_exp.comp (((Complex.continuous_ofReal.pow 2).div_const 2).neg))
  have hφ_int : Integrable φ volume := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R_rad k) (b := R_rad k)).exists_bound_of_continuousOn
      hφ_cont.continuousOn
    let C : ℝ := max (max M 0 * Real.exp ((c_k k / 4) * (R_rad k) ^ 2)) 1
    have hdom : Integrable (fun x : ℝ => C * Real.exp (-(c_k k / 4) * x ^ 2)) volume := by
      have hi0 := integrable_abs_pow_mul_exp_neg_sq hck4_pos 0
      exact (hi0.congr (Filter.Eventually.of_forall (fun x => by simp))).const_mul C
    refine hdom.mono' hφ_cont.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => ?_))
    by_cases hx : |x| ≤ R_rad k
    · have hxmem : x ∈ Set.Icc (-R_rad k) (R_rad k) := abs_le.mp hx
      have h1 : ‖φ x‖ ≤ max M 0 := le_trans (hM x hxmem) (le_max_left _ _)
      have hsq : x ^ 2 ≤ (R_rad k) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg x) hx 2
      have hexp1 : 1 ≤ Real.exp ((c_k k / 4) * (R_rad k) ^ 2) * Real.exp (-(c_k k / 4) * x ^ 2) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc ‖φ x‖ ≤ max M 0 * 1 := by linarith
        _ ≤ max M 0 * (Real.exp ((c_k k / 4) * (R_rad k) ^ 2) * Real.exp (-(c_k k / 4) * x ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp1 (le_max_right _ _)
        _ = (max M 0 * Real.exp ((c_k k / 4) * (R_rad k) ^ 2)) * Real.exp (-(c_k k / 4) * x ^ 2) := by ring
        _ ≤ C * Real.exp (-(c_k k / 4) * x ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · push Not at hx
      have hax_half : R_rad k / 2 ≤ |x| := by linarith [R_rad_ge_four k]
      have hφ_abs : φ x = φ |x| := by
        rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, hφ_even]
      rw [hφ_abs, hφ_eq_sum |x| hax_half, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ j : Fin k, g_ray k j (t : ℂ) ((|x| : ℝ) : ℂ)‖ ≤
          (k : ℝ) * Real.exp (-(c_k k / 4) * x ^ 2) := by
        calc ‖∑ j : Fin k, g_ray k j (t : ℂ) ((|x| : ℝ) : ℂ)‖
            ≤ ∑ j : Fin k, ‖g_ray k j (t : ℂ) ((|x| : ℝ) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin k, Real.exp (-(c_k k / 4) * x ^ 2) := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              have h0mem : (0 : ℝ) ∈ Set.uIcc 0 (theta k j) := Set.left_mem_uIcc
              have hle := small_t_ray_exponent_re_le hk j ht0 ht h0mem
                (Metric.mem_ball_self hck8_pos) hax_half
              dsimp [g_ray]
              rw [Complex.norm_exp, ← sq_abs x]
              exact Real.exp_le_exp.mpr (by simpa using hle)
          _ = (k : ℝ) * Real.exp (-(c_k k / 4) * x ^ 2) := by simp
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      calc ((k : ℝ)⁻¹) * ‖∑ j : Fin k, g_ray k j (t : ℂ) ((|x| : ℝ) : ℂ)‖
          ≤ ((k : ℝ)⁻¹) * ((k : ℝ) * Real.exp (-(c_k k / 4) * x ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 * Real.exp (-(c_k k / 4) * x ^ 2) := by field_simp [hkpos.ne']
        _ ≤ C * Real.exp (-(c_k k / 4) * x ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  -- Split ∫ x : ℝ, φ x into Iic (-R), Ioc (-R) R, Ioi R
  have hsplit1 : ∫ x : ℝ, φ x =
      (∫ x in Set.Iic (R_rad k), φ x) + (∫ x in Set.Ioi (R_rad k), φ x) := by
    have h := (MeasureTheory.integral_add_compl (measurableSet_Iic (a := R_rad k)) hφ_int).symm
    simpa [Set.compl_Iic] using h
  have hsplit2 : ∫ x in Set.Iic (R_rad k), φ x =
      (∫ x in Set.Iic (-R_rad k), φ x) + (∫ x in Set.Ioc (-R_rad k) (R_rad k), φ x) := by
    have h := (MeasureTheory.integral_add_compl (μ := volume.restrict (Set.Iic (R_rad k)))
      (measurableSet_Iic (a := -R_rad k)) hφ_int.integrableOn).symm
    have h1 : (volume.restrict (Set.Iic (R_rad k))).restrict (Set.Iic (-R_rad k)) =
        volume.restrict (Set.Iic (-R_rad k)) := by
      rw [Measure.restrict_restrict measurableSet_Iic]
      congr 1
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, and_iff_left_iff_imp]
      intro hx; linarith [R_rad_ge_four k]
    have h2 : (volume.restrict (Set.Iic (R_rad k))).restrict (Set.Iic (-R_rad k))ᶜ =
        volume.restrict (Set.Ioc (-R_rad k) (R_rad k)) := by
      rw [Measure.restrict_restrict measurableSet_Iic.compl]
      congr 1
      ext x; simp [Set.mem_Ioc, and_comm]
    rw [h1, h2] at h
    exact h
  have hneg_eq : ∫ x in Set.Iic (-R_rad k), φ x = ∫ x in Set.Ioi (R_rad k), φ x := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iic]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x => (Set.Iic (-R_rad k)).indicator φ x)
    rw [← hcomp]
    have hind : (fun x : ℝ => (Set.Iic (-R_rad k)).indicator φ (-x)) =
        (Set.Ici (R_rad k)).indicator φ := by
      ext x
      by_cases hx : R_rad k ≤ x
      · have hx' : -x ∈ Set.Iic (-R_rad k) := by simp; linarith
        rw [Set.indicator_of_mem hx', Set.indicator_of_mem (Set.mem_Ici.mpr hx), hφ_even]
      · have hx' : -x ∉ Set.Iic (-R_rad k) := by simp; linarith
        rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem (show x ∉ Set.Ici (R_rad k) from hx)]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hmid_eq : ∫ x in Set.Ioc (-R_rad k) (R_rad k), φ x = ∫ x in (-R_rad k)..(R_rad k), φ x :=
    (intervalIntegral.integral_of_le (by linarith [R_rad_ge_four k])).symm
  have htail_eq : ∫ r in Set.Ioi (R_rad k), φ r =
      ((k : ℂ)⁻¹) * ∑ j : Fin k, (A_arc k j (t : ℂ) + A_ray k j (t : ℂ)) := by
    have hcongr : ∫ r in Set.Ioi (R_rad k), φ r =
        ∫ r in Set.Ioi (R_rad k), ((k : ℂ)⁻¹) * ∑ j : Fin k, g_ray k j (t : ℂ) (r : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      exact hφ_eq_sum r (by linarith [Set.mem_Ioi.mp hr, R_rad_ge_four k])
    rw [hcongr, integral_const_mul, integral_finsetSum _ (fun j _ => hg_int j)]
    congr 1; refine Finset.sum_congr rfl (fun j _ => ray_rotation_eq hk j ht0 ht)
  rw [hgauss, hsplit1, hsplit2, hneg_eq, hmid_eq, htail_eq]
  dsimp [A_contour, A_mid, φ]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hk_ne, hsq_ne]
  ring

/-- Open star-shaped domain `U_dom k = B(0, R_conv k / 2) ∪ sectorS k` containing `[0, ∞)`. -/
def U_dom (k : ℕ) : Set ℂ :=
  Metric.ball 0 (R_conv k / 2) ∪ sectorS k

lemma isOpen_U_dom (k : ℕ) : IsOpen (U_dom k) :=
  Metric.isOpen_ball.union (isOpen_sectorS k)

lemma U_dom_star {k : ℕ} {z : ℂ} (hz : z ∈ U_dom k) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (s : ℂ) * z ∈ U_dom k := by
  rcases hz with hball | hsec
  · left
    rw [Metric.mem_ball, dist_zero_right] at hball ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    calc s * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < R_conv k / 2 := hball
  · by_cases hs : s = 0
    · left
      rw [hs, Complex.ofReal_zero, zero_mul, Metric.mem_ball, dist_self]
      exact div_pos (R_conv_pos k) (by norm_num)
    · right
      have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      refine ⟨?_, ?_⟩
      · rw [Complex.re_ofReal_mul]; exact mul_pos hspos hsec.1
      · rw [Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos hspos]
        have := mul_lt_mul_of_pos_left hsec.2 hspos
        linarith

lemma ofReal_mem_U_dom {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) ∈ U_dom k := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · left
    rw [Complex.ofReal_zero, Metric.mem_ball, dist_self]
    exact div_pos (R_conv_pos k) (by norm_num)
  · right
    exact ofReal_mem_sectorS hk htpos

/-- `A_contour k` and `A_series k` coincide on the entire overlap `B(0, R_conv k / 2) ∩ sectorS k`. -/
lemma A_contour_eqOn_overlap {k : ℕ} (hk : 3 ≤ k) :
    Set.EqOn (A_contour k) (A_series k) (Metric.ball 0 (R_conv k / 2) ∩ sectorS k) := by
  let V : Set ℂ := Metric.ball 0 (R_conv k / 2) ∩ sectorS k
  have hV_pre : IsPreconnected V :=
    ((convex_ball (0 : ℂ) (R_conv k / 2)).inter (convex_sectorS k)).isPreconnected
  have hA1 : AnalyticOnNhd ℂ (A_contour k) V :=
    (A_contour_analyticOnNhd hk).mono Set.inter_subset_right
  have hA2 : AnalyticOnNhd ℂ (A_series k) V :=
    (A_series_analyticOnNhd k).mono (Set.inter_subset_left.trans
      (Metric.ball_subset_ball (by linarith [R_conv_pos k])))
  let t₀ : ℝ := r_small k / 2
  have ht₀_pos : 0 < t₀ := div_pos (r_small_pos hk) (by norm_num)
  have ht₀_lt : t₀ < r_small k := by dsimp [t₀]; linarith [r_small_pos hk]
  have ht₀_ball : t₀ < R_conv k / 2 := by
    have := lt_of_lt_of_le ht₀_lt (min_le_left _ _)
    linarith [R_conv_pos k]
  have hz₀_mem : (t₀ : ℂ) ∈ V := by
    refine ⟨?_, ofReal_mem_sectorS hk ht₀_pos⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
    exact ht₀_ball
  have hfreq : ∃ᶠ z : ℂ in nhdsWithin (t₀ : ℂ) {(t₀ : ℂ)}ᶜ, A_contour k z = A_series k z := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    obtain ⟨ε, hε_pos, hε_sub⟩ := hU
    let δ : ℝ := min (ε / 2) (t₀ / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    let t₁ : ℝ := t₀ + δ
    have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith
    have ht₁_lt : t₁ < r_small k := by
      have : δ ≤ t₀ / 2 := min_le_right _ _
      dsimp [t₁, t₀] at *; linarith [r_small_pos hk]
    refine ⟨(t₁ : ℂ), ?_, A_contour_eq_A_series_small hk ht₁_pos ht₁_lt⟩
    apply hε_sub
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by dsimp [t₁]; linarith)]
      have : δ ≤ ε / 2 := min_le_left _ _
      dsimp [t₁]; linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
      dsimp [t₁]; linarith
  exact hA1.eqOn_of_preconnected_of_frequently_eq hA2 hV_pre hz₀_mem hfreq

/-- Glued holomorphic continuation `A_C k` on the open star-shaped domain `U_dom k`. -/
noncomputable def A_C (k : ℕ) (z : ℂ) : ℂ :=
  if ‖z‖ < R_conv k / 2 then A_series k z else A_contour k z

lemma A_C_eq_A_series {k : ℕ} {z : ℂ} (hz : z ∈ Metric.ball 0 (R_conv k / 2)) :
    A_C k z = A_series k z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  simp [A_C, hz]

lemma A_C_eq_A_contour {k : ℕ} (hk : 3 ≤ k) {z : ℂ} (hz : z ∈ sectorS k) :
    A_C k z = A_contour k z := by
  dsimp [A_C]
  split_ifs with h
  · have hmem : z ∈ Metric.ball 0 (R_conv k / 2) ∩ sectorS k :=
      ⟨by rw [Metric.mem_ball, dist_zero_right]; exact h, hz⟩
    exact (A_contour_eqOn_overlap hk hmem).symm
  · rfl

lemma A_C_analyticOnNhd {k : ℕ} (hk : 3 ≤ k) :
    AnalyticOnNhd ℂ (A_C k) (U_dom k) := by
  intro z hz
  rcases hz with hball | hsec
  · have hev : A_C k =ᶠ[nhds z] A_series k := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball] with w hw
      exact A_C_eq_A_series hw
    exact ((A_series_analyticOnNhd k z
      (Metric.ball_subset_ball (by linarith [R_conv_pos k]) hball)).congr hev.symm)
  · have hev : A_C k =ᶠ[nhds z] A_contour k := by
      filter_upwards [(isOpen_sectorS k).mem_nhds hsec] with w hw
      exact A_C_eq_A_contour hk hw
    exact (A_contour_analyticOnNhd hk z hsec).congr hev.symm

/-! ### Section 4: Divided function `h_C`, star-shaped antiderivative `F_C`, and real analyticity -/

/-- Power series for `(A_series k z - 1) / z^2` on `Metric.ball 0 (R_conv k)`. -/
noncomputable def h_series (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((-1 : ℂ) ^ n * momentC k (n + 2) / ((k * (n + 2)).factorial : ℂ)) * z ^ n

lemma h_series_analyticOnNhd (k : ℕ) :
    AnalyticOnNhd ℂ (h_series k) (Metric.ball 0 (R_conv k)) := by
  refine analyticOnNhd_tsum_pow (R_conv_pos k) (fun r hr0 hrR => ?_)
  have hq_nonneg : 0 ≤ r / R_conv k := div_nonneg hr0.le (R_conv_pos k).le
  have hq_lt : r / R_conv k < 1 := (div_lt_one (R_conv_pos k)).mpr hrR
  have hdom := (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left (1 / (R_conv k) ^ 2)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le n))
    (fun n => ?_) hdom
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  have hfact_pos : (0 : ℝ) < ((k * (n + 2)).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1 := norm_momentC_le k (n + 2)
  calc ‖momentC k (n + 2)‖ / ((k * (n + 2)).factorial : ℝ) * r ^ n
      ≤ (((k * (n + 2)).factorial : ℝ) / (R_conv k) ^ (n + 2)) /
          ((k * (n + 2)).factorial : ℝ) * r ^ n := by gcongr
    _ = 1 / (R_conv k) ^ 2 * (r / R_conv k) ^ n := by
        rw [pow_add, div_pow]
        have hRne : R_conv k ≠ 0 := (R_conv_pos k).ne'
        field_simp [hfact_pos.ne', hRne]

lemma momentC_zero (k : ℕ) : momentC k 0 = 1 := by
  dsimp [momentC]
  simp

lemma momentC_one {k : ℕ} (hk : 1 ≤ k) : momentC k 1 = 0 := by
  dsimp [momentC]
  have h2k : 2 * k = (2 * k - 1) + 1 := by omega
  have h : ∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ 1 ∂(gaussianReal 0 1) = 0 := by
    simp only [pow_one, OMA.S_mo_507347.H, div_eq_mul_inv, integral_mul_const]
    rw [h2k, integral_hermite_succ_gaussianReal (2 * k - 1), zero_mul]
  rw [h, Complex.ofReal_zero]

lemma A_series_sub_one_eq {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ Metric.ball 0 (R_conv k)) :
    A_series k z - 1 = z ^ 2 * h_series k z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  let u : ℕ → ℂ := fun m => ((-1 : ℂ) ^ m * momentC k m / ((k * m).factorial : ℂ)) * z ^ m
  have hsum_u : Summable u := by
    have hq_nonneg : 0 ≤ ‖z‖ / R_conv k := div_nonneg (norm_nonneg z) (R_conv_pos k).le
    have hq_lt : ‖z‖ / R_conv k < 1 := (div_lt_one (R_conv_pos k)).mpr hz
    refine Summable.of_norm_bounded (g := fun m => (‖z‖ / R_conv k) ^ m)
      (summable_geometric_of_lt_one hq_nonneg hq_lt) (fun m => ?_)
    dsimp [u]
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, norm_pow]
    have hfact_pos : (0 : ℝ) < ((k * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h1 := norm_momentC_le k m
    calc ‖momentC k m‖ / ((k * m).factorial : ℝ) * ‖z‖ ^ m
        ≤ (((k * m).factorial : ℝ) / (R_conv k) ^ m) / ((k * m).factorial : ℝ) * ‖z‖ ^ m := by gcongr
      _ = (‖z‖ / R_conv k) ^ m := by
          rw [div_pow]
          have hRne : R_conv k ≠ 0 := (R_conv_pos k).ne'
          field_simp [hfact_pos.ne', hRne]
  have hsum_u1 : Summable (fun m => u (m + 1)) := (summable_nat_add_iff 1).mpr hsum_u
  have h0 : u 0 = 1 := by
    dsimp [u]; rw [momentC_zero]; simp
  have h1 : u 1 = 0 := by
    dsimp [u]; rw [momentC_one hk]; simp
  have hsplit : A_series k z = 1 + ∑' n : ℕ, u (n + 2) := by
    change ∑' m : ℕ, u m = 1 + ∑' n : ℕ, u (n + 2)
    rw [hsum_u.tsum_eq_zero_add, hsum_u1.tsum_eq_zero_add, h0, h1, zero_add]
  have htail : ∑' n : ℕ, u (n + 2) = z ^ 2 * h_series k z := by
    dsimp [h_series]
    rw [← tsum_mul_left]
    congr 1; ext n
    dsimp [u]
    have hneg : (-1 : ℂ) ^ (n + 2) = (-1 : ℂ) ^ n := by rw [pow_add]; norm_num
    rw [hneg, pow_add]
    ring
  rw [hsplit, htail]
  ring

/-- Holomorphic divided function `h_C k z = (A_C k z - 1) / z^2` on `U_dom k`. -/
noncomputable def h_C (k : ℕ) (z : ℂ) : ℂ :=
  if ‖z‖ < R_conv k / 2 then h_series k z else (A_C k z - 1) / z ^ 2

lemma h_C_eq_h_series {k : ℕ} {z : ℂ} (hz : z ∈ Metric.ball 0 (R_conv k / 2)) :
    h_C k z = h_series k z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  simp [h_C, hz]

lemma h_C_eq_div {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0) :
    h_C k z = (A_C k z - 1) / z ^ 2 := by
  dsimp [h_C]
  split_ifs with h
  · have hball : z ∈ Metric.ball 0 (R_conv k / 2) := by rw [Metric.mem_ball, dist_zero_right]; exact h
    have hball' : z ∈ Metric.ball 0 (R_conv k) :=
      Metric.ball_subset_ball (by linarith [R_conv_pos k]) hball
    rw [A_C_eq_A_series hball, A_series_sub_one_eq hk hball',
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hz)]
  · rfl

lemma h_C_analyticOnNhd {k : ℕ} (hk : 3 ≤ k) :
    AnalyticOnNhd ℂ (h_C k) (U_dom k) := by
  intro z hz
  rcases hz with hball | hsec
  · have hev : h_C k =ᶠ[nhds z] h_series k := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball] with w hw
      exact h_C_eq_h_series hw
    exact (h_series_analyticOnNhd k z
      (Metric.ball_subset_ball (by linarith [R_conv_pos k]) hball)).congr hev.symm
  · have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (sectorS_mem_slitPlane hsec)
    have hev : h_C k =ᶠ[nhds z] fun w => (A_C k w - 1) / w ^ 2 := by
      filter_upwards [(isOpen_sectorS k).mem_nhds hsec] with w hw
      exact h_C_eq_div (by omega) (Complex.slitPlane_ne_zero (sectorS_mem_slitPlane hw))
    have ha : AnalyticAt ℂ (fun w => (A_C k w - 1) / w ^ 2) z :=
      ((A_C_analyticOnNhd hk z (Or.inr hsec)).sub analyticAt_const).div
        (analyticAt_id.pow 2) (pow_ne_zero 2 hz0)
    exact ha.congr hev.symm

/-- Holomorphic continuation `F_C k` on the open star-shaped domain `U_dom k`. -/
noncomputable def F_C (k : ℕ) (z : ℂ) : ℂ :=
  1 + 2 * (k : ℂ) * z ^ 2 * ∫ s in (0 : ℝ)..1, h_C k ((s : ℂ) * z)

lemma F_C_analyticOnNhd {k : ℕ} (hk : 3 ≤ k) :
    AnalyticOnNhd ℂ (F_C k) (U_dom k) := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_U_dom k)
  have hI_diff : DifferentiableOn ℂ (fun z : ℂ => ∫ s in (0 : ℝ)..1, h_C k ((s : ℂ) * z)) (U_dom k) := by
    intro z₀ hz₀
    refine DifferentiableAt.differentiableWithinAt ?_
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_U_dom k) z₀ hz₀
    let δ' : ℝ := δ / 2
    have hδ'_pos : 0 < δ' := by positivity
    have hcb_sub : Metric.closedBall z₀ δ' ⊆ U_dom k :=
      Subset.trans (Metric.closedBall_subset_ball (by dsimp [δ']; linarith)) hδ_sub
    have hstar_cb : ∀ p ∈ Metric.closedBall z₀ δ' ×ˢ Set.uIcc (0 : ℝ) 1, (p.2 : ℂ) * p.1 ∈ U_dom k := by
      intro p hp
      have hs : p.2 ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hp.2
      exact U_dom_star (hcb_sub hp.1) hs.1 hs.2
    have hh_diff : DifferentiableOn ℂ (h_C k) (U_dom k) :=
      (h_C_analyticOnNhd hk).differentiableOn
    have hdh_cont : ContinuousOn (deriv (h_C k)) (U_dom k) :=
      (hh_diff.deriv (isOpen_U_dom k)).continuousOn
    let F_int : ℂ → ℝ → ℂ := fun z s => h_C k ((s : ℂ) * z)
    let F_int' : ℂ → ℝ → ℂ := fun z s => deriv (h_C k) ((s : ℂ) * z) * (s : ℂ)
    have hprod_cont : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) :=
      (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
    have hF'_contOn : ContinuousOn (fun p : ℂ × ℝ => F_int' p.1 p.2)
        (Metric.closedBall z₀ δ' ×ˢ Set.uIcc (0 : ℝ) 1) := by
      dsimp [F_int']
      exact (hdh_cont.comp hprod_cont.continuousOn hstar_cb).mul
        (Complex.continuous_ofReal.comp continuous_snd).continuousOn
    have hcomp : IsCompact (Metric.closedBall z₀ δ' ×ˢ Set.uIcc (0 : ℝ) 1) :=
      (isCompact_closedBall z₀ δ').prod isCompact_uIcc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_contOn
    have hslice_cont : ∀ z ∈ Metric.ball z₀ δ', ContinuousOn (F_int z) (Set.uIcc (0 : ℝ) 1) := by
      intro z hz
      exact hh_diff.continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
        (fun s hs => hstar_cb (z, s) ⟨Metric.ball_subset_closedBall hz, hs⟩)
    have hslice'_cont : ContinuousOn (F_int' z₀) (Set.uIcc (0 : ℝ) 1) := by
      exact (hdh_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        (fun s hs => hstar_cb (z₀, s) ⟨Metric.mem_closedBall_self hδ'_pos.le, hs⟩)).mul
        Complex.continuous_ofReal.continuousOn
    have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := 0) (b := 1)
      (s := Metric.ball z₀ δ') (x₀ := z₀) (F := F_int) (F' := F_int') (bound := fun _ => max M 0)
      (Metric.ball_mem_nhds z₀ hδ'_pos)
      (by
        filter_upwards [Metric.ball_mem_nhds z₀ hδ'_pos] with z hz
        exact ((hslice_cont z hz).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      ((hslice_cont z₀ (Metric.mem_ball_self hδ'_pos)).intervalIntegrable)
      ((hslice'_cont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Filter.Eventually.of_forall (fun s hs z hz => by
        have hmem : (z, s) ∈ Metric.closedBall z₀ δ' ×ˢ Set.uIcc (0 : ℝ) 1 :=
          ⟨Metric.ball_subset_closedBall hz, Set.uIoc_subset_uIcc hs⟩
        exact le_trans (hM (z, s) hmem) (le_max_left _ _)))
      intervalIntegrable_const
      (Filter.Eventually.of_forall (fun s hs z hz => by
        have hmem : (s : ℂ) * z ∈ U_dom k :=
          hstar_cb (z, s) ⟨Metric.ball_subset_closedBall hz, Set.uIoc_subset_uIcc hs⟩
        have hh_at : HasDerivAt (h_C k) (deriv (h_C k) ((s : ℂ) * z)) ((s : ℂ) * z) :=
          (hh_diff.differentiableAt ((isOpen_U_dom k).mem_nhds hmem)).hasDerivAt
        have hlin : HasDerivAt (fun w : ℂ => (s : ℂ) * w) (s : ℂ) z := by
          simpa using (hasDerivAt_id z).const_mul (s : ℂ)
        exact hh_at.comp z hlin))
    exact hdiff.2.differentiableAt
  have hdef : F_C k = fun z => 1 + 2 * (k : ℂ) * z ^ 2 * ∫ s in (0 : ℝ)..1, h_C k ((s : ℂ) * z) := rfl
  rw [hdef]
  exact (differentiableOn_const (1 : ℂ)).add
    ((((differentiableOn_const (2 * (k : ℂ))).mul (differentiableOn_id.pow 2)).mul hI_diff))

/-- Real-valued analytic continuation `F_R k t = Re(F_C k t)`. -/
noncomputable def F_R (k : ℕ) (t : ℝ) : ℝ :=
  (F_C k (t : ℂ)).re

lemma F_R_analyticOnNhd {k : ℕ} (hk : 3 ≤ k) :
    AnalyticOnNhd ℝ (F_R k) (Set.Ici 0) := by
  intro t ht
  have h1 : AnalyticAt ℂ (F_C k) (t : ℂ) := F_C_analyticOnNhd hk (t : ℂ) (ofReal_mem_U_dom hk ht)
  have h2 : AnalyticAt ℝ (F_C k) (t : ℂ) := h1.restrictScalars
  have h3 : AnalyticAt ℝ (fun x : ℝ => F_C k (x : ℂ)) t :=
    h2.comp (Complex.ofRealCLM.analyticAt t)
  exact (Complex.reCLM.analyticAt _).comp h3

/-! ### Section 5: Series agreement (small `t` and Abel limit), nonnegativity, and main proof -/

lemma F_R_eq_series_small {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t < R_conv k / 2) :
    F_R k t = 1 + 2 * (k : ℝ) * ∑' n : ℕ, OMA.S_mo_507347.term k n t := by
  have htR : t < R_conv k := by linarith [R_conv_pos k]
  let a : ℕ → ℂ := fun n =>
    ((-1 : ℂ) ^ n * momentC k (n + 2) / ((k * (n + 2)).factorial : ℂ)) * (t : ℂ) ^ n
  let g : ℕ → ℝ → ℂ := fun n s => a n * (s : ℂ) ^ n
  have ha_norm : ∀ n, ‖a n‖ ≤ (1 / (R_conv k) ^ 2) * (t / R_conv k) ^ n := by
    intro n
    dsimp [a]
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
    have hfact_pos : (0 : ℝ) < ((k * (n + 2)).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h1 := norm_momentC_le k (n + 2)
    calc ‖momentC k (n + 2)‖ / ((k * (n + 2)).factorial : ℝ) * t ^ n
        ≤ (((k * (n + 2)).factorial : ℝ) / (R_conv k) ^ (n + 2)) /
            ((k * (n + 2)).factorial : ℝ) * t ^ n := by gcongr
      _ = 1 / (R_conv k) ^ 2 * (t / R_conv k) ^ n := by
          rw [pow_add, div_pow]
          have hRne : R_conv k ≠ 0 := (R_conv_pos k).ne'
          field_simp [hfact_pos.ne', hRne]
  have hmeas : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun n =>
    (continuous_const.mul (Complex.continuous_ofReal.pow n)).aestronglyMeasurable
  have hlint_le : ∀ n, ∫⁻ s in Set.Ioc (0 : ℝ) 1, ‖g n s‖ₑ ≤
      ENNReal.ofReal ((1 / (R_conv k) ^ 2) * (t / R_conv k) ^ n) := by
    intro n
    have hle : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖g n s‖ₑ ≤
        ENNReal.ofReal ((1 / (R_conv k) ^ 2) * (t / R_conv k) ^ n) := by
      intro s hs
      have hns : ‖g n s‖ ≤ (1 / (R_conv k) ^ 2) * (t / R_conv k) ^ n := by
        dsimp [g]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        calc ‖a n‖ * s ^ n ≤ ‖a n‖ * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hs.1.le hs.2) (norm_nonneg _)
          _ = ‖a n‖ := mul_one _
          _ ≤ (1 / (R_conv k) ^ 2) * (t / R_conv k) ^ n := ha_norm n
      rw [enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hns
    calc ∫⁻ s in Set.Ioc (0 : ℝ) 1, ‖g n s‖ₑ
        ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal ((1 / (R_conv k) ^ 2) * (t / R_conv k) ^ n) :=
          setLIntegral_mono_ae measurable_const.aemeasurable (Filter.Eventually.of_forall hle)
      _ = ENNReal.ofReal ((1 / (R_conv k) ^ 2) * (t / R_conv k) ^ n) * volume (Set.Ioc (0 : ℝ) 1) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal ((1 / (R_conv k) ^ 2) * (t / R_conv k) ^ n) := by
          rw [Real.volume_Ioc]; simp
  have htsum_ne_top : ∑' n : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ) 1, ‖g n s‖ₑ ≠ ⊤ := by
    have hq_nonneg : 0 ≤ t / R_conv k := div_nonneg ht0 (R_conv_pos k).le
    have hq_lt : t / R_conv k < 1 := (div_lt_one (R_conv_pos k)).mpr htR
    have hsum_q : Summable (fun n : ℕ => (1 / (R_conv k) ^ 2) * (t / R_conv k) ^ n) :=
      (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left _
    refine ne_top_of_le_ne_top
      (b := ENNReal.ofReal (∑' n : ℕ, (1 / (R_conv k) ^ 2) * (t / R_conv k) ^ n))
      ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_q]
    exact ENNReal.tsum_le_tsum hlint_le
  have hswap := MeasureTheory.integral_tsum hmeas htsum_ne_top
  have hint_eq : ∫ s in (0 : ℝ)..1, h_C k ((s : ℂ) * (t : ℂ)) =
      ∑' n : ℕ, a n * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcongr : ∫ s in Set.Ioc (0 : ℝ) 1, h_C k ((s : ℂ) * (t : ℂ)) =
        ∫ s in Set.Ioc (0 : ℝ) 1, ∑' n : ℕ, g n s := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
      have hmem : (s : ℂ) * (t : ℂ) ∈ Metric.ball 0 (R_conv k / 2) := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hs.1.le, Real.norm_of_nonneg ht0]
        calc s * t ≤ 1 * t := mul_le_mul_of_nonneg_right hs.2 ht0
          _ = t := one_mul _
          _ < R_conv k / 2 := ht
      rw [h_C_eq_h_series hmem]
      dsimp [h_series, g, a]
      congr 1; ext n
      rw [mul_pow]; ring
    rw [hcongr, hswap]
    congr 1; ext n
    dsimp [g]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hpow_int : ∫ s in (0 : ℝ)..1, (s : ℂ) ^ n = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
      have h1 : (fun s : ℝ => (s : ℂ) ^ n) = fun s : ℝ => ((s ^ n : ℝ) : ℂ) := by
        ext s; push_cast; rfl
      rw [h1, intervalIntegral.integral_ofReal, integral_pow]
      have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
      rw [one_pow, h0, sub_zero]
    rw [hpow_int]
  have hterm_eq : ∀ n : ℕ,
      (t : ℂ) ^ 2 * (a n * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) =
        ((OMA.S_mo_507347.term k n t : ℝ) : ℂ) := by
    intro n
    dsimp [a, momentC, OMA.S_mo_507347.term, OMA.S_mo_507347.c]
    have hkn : k * n + 2 * k = k * (n + 2) := by ring
    rw [hkn]
    push_cast
    rw [pow_add]
    ring
  have hFC_eq : F_C k (t : ℂ) =
      ((1 + 2 * (k : ℝ) * ∑' n : ℕ, OMA.S_mo_507347.term k n t : ℝ) : ℂ) := by
    dsimp [F_C]
    rw [hint_eq, mul_assoc (2 * (k : ℂ)), ← tsum_mul_left]
    simp_rw [hterm_eq]
    have hofReal_tsum : ∑' n : ℕ, ((OMA.S_mo_507347.term k n t : ℝ) : ℂ) =
        ((∑' n : ℕ, OMA.S_mo_507347.term k n t : ℝ) : ℂ) := by
      have hsum_R : Summable (fun n : ℕ => OMA.S_mo_507347.term k n t) := by
        have hq_nonneg : 0 ≤ t / R_conv k := div_nonneg ht0 (R_conv_pos k).le
        have hq_lt : t / R_conv k < 1 := (div_lt_one (R_conv_pos k)).mpr htR
        refine Summable.of_norm_bounded
          (g := fun n => (t ^ 2 / (R_conv k) ^ 2) * (t / R_conv k) ^ n)
          ((summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left _) (fun n => ?_)
        have hEq := congrArg norm (hterm_eq n)
        rw [Complex.norm_real] at hEq
        rw [← hEq, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have h1n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        calc t ^ 2 * (‖a n‖ * (1 / ((n : ℝ) + 1)))
            ≤ t ^ 2 * (‖a n‖ * 1) := by gcongr
          _ = t ^ 2 * ‖a n‖ := by ring
          _ ≤ t ^ 2 * ((1 / (R_conv k) ^ 2) * (t / R_conv k) ^ n) :=
              mul_le_mul_of_nonneg_left (ha_norm n) (sq_nonneg t)
          _ = (t ^ 2 / (R_conv k) ^ 2) * (t / R_conv k) ^ n := by ring
      exact (Complex.ofRealCLM.map_tsum hsum_R).symm
    rw [hofReal_tsum]
    push_cast; rfl
  dsimp [F_R]
  rw [hFC_eq, Complex.ofReal_re]

/-- Full agreement at every `t ≥ 0` where `∑' n, term k n t` converges (identity theorem + Abel's theorem). -/
lemma F_R_eq_series_of_summable {k : ℕ} (hk : 3 ≤ k) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hsum₀ : Summable (fun n : ℕ => OMA.S_mo_507347.term k n t₀)) :
    F_R k t₀ = 1 + 2 * (k : ℝ) * ∑' n : ℕ, OMA.S_mo_507347.term k n t₀ := by
  by_cases hlt : t₀ < R_conv k / 2
  · exact F_R_eq_series_small ht₀ hlt
  · push Not at hlt
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (div_pos (R_conv_pos k) (by norm_num)) hlt
    let coeffR : ℕ → ℝ := fun n =>
      (-1 : ℝ) ^ n * OMA.S_mo_507347.c k n / ((k * n + 2 * k).factorial : ℝ)
    have hterm_fac : ∀ n (s : ℝ), OMA.S_mo_507347.term k n s = coeffR n * s ^ (n + 2) := fun n s => by
      dsimp [OMA.S_mo_507347.term, coeffR]; ring
    have hterm_scale : ∀ n (x : ℝ),
        OMA.S_mo_507347.term k n (t₀ * x) = x ^ 2 * (OMA.S_mo_507347.term k n t₀ * x ^ n) := by
      intro n x
      rw [hterm_fac, hterm_fac, mul_pow, pow_add, pow_add]
      ring
    -- Power series G(s) = 1 + 2 * k * s^2 * ∑' n, coeffR n * s^n is analytic on B(0, t₀)
    let G : ℝ → ℝ := fun s => 1 + 2 * (k : ℝ) * s ^ 2 * ∑' n : ℕ, coeffR n * s ^ n
    have hG_eq : ∀ s : ℝ, G s = 1 + 2 * (k : ℝ) * ∑' n : ℕ, OMA.S_mo_507347.term k n s := by
      intro s
      dsimp [G]
      rw [mul_assoc (2 * (k : ℝ)), ← tsum_mul_left]
      rw [show (fun n : ℕ => s ^ 2 * (coeffR n * s ^ n)) = fun n : ℕ => OMA.S_mo_507347.term k n s by
        ext n; rw [hterm_fac, pow_add]; ring]
    have hG_ana : AnalyticOnNhd ℝ G (Metric.ball 0 t₀) := by
      have hpow_ana : AnalyticOnNhd ℝ (fun s : ℝ => ∑' n : ℕ, coeffR n * s ^ n) (Metric.ball 0 t₀) := by
        refine analyticOnNhd_tsum_pow ht₀_pos (fun r hr0 hrt => ?_)
        obtain ⟨B, hB⟩ := (hsum₀.norm).tendsto_atTop_zero.bddAbove_range
        have hB0 : 0 ≤ max B 0 := le_max_right _ _
        have hq_nonneg : 0 ≤ r / t₀ := div_nonneg hr0.le ht₀_pos.le
        have hq_lt : r / t₀ < 1 := (div_lt_one ht₀_pos).mpr hrt
        have hdom := (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left (max B 0 / t₀ ^ 2)
        refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le n))
          (fun n => ?_) hdom
        have hleB : ‖OMA.S_mo_507347.term k n t₀‖ ≤ max B 0 := le_trans (hB ⟨n, rfl⟩) (le_max_left _ _)
        rw [hterm_fac, norm_mul, norm_pow, Real.norm_of_nonneg ht₀_pos.le] at hleB
        have hpow_pos : 0 < t₀ ^ (n + 2) := pow_pos ht₀_pos (n + 2)
        have hc_le : ‖coeffR n‖ ≤ max B 0 / t₀ ^ (n + 2) := by
          rw [le_div_iff₀ hpow_pos]; exact hleB
        calc ‖coeffR n‖ * r ^ n ≤ (max B 0 / t₀ ^ (n + 2)) * r ^ n :=
              mul_le_mul_of_nonneg_right hc_le (pow_nonneg hr0.le n)
          _ = max B 0 / t₀ ^ 2 * (r / t₀) ^ n := by
              rw [pow_add, div_pow]; field_simp [ht₀_pos.ne']
      intro s hs
      exact analyticAt_const.add
        (((analyticAt_const.mul (analyticAt_id.pow 2)).mul (hpow_ana s hs)))
    -- Identity theorem on Set.Ioo 0 t₀: F_R k = G on (0, t₀)
    have hEq_Ioo : Set.EqOn (F_R k) G (Set.Ioo 0 t₀) := by
      have hpre : IsPreconnected (Set.Ioo 0 t₀) := (convex_Ioo 0 t₀).isPreconnected
      have hF_ana : AnalyticOnNhd ℝ (F_R k) (Set.Ioo 0 t₀) :=
        (F_R_analyticOnNhd hk).mono (fun s hs => hs.1.le)
      have hG_ana' : AnalyticOnNhd ℝ G (Set.Ioo 0 t₀) :=
        hG_ana.mono (fun s hs => by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hs.1.le]; exact hs.2)
      let t₁ : ℝ := R_conv k / 4
      have ht₁_mem : t₁ ∈ Set.Ioo 0 t₀ :=
        ⟨div_pos (R_conv_pos k) (by norm_num), by dsimp [t₁]; linarith [R_conv_pos k]⟩
      have hev : F_R k =ᶠ[nhds t₁] G := by
        have hopen : Set.Ioo 0 (R_conv k / 2) ∈ nhds t₁ :=
          isOpen_Ioo.mem_nhds ⟨div_pos (R_conv_pos k) (by norm_num), by dsimp [t₁]; linarith [R_conv_pos k]⟩
        filter_upwards [hopen] with s hs
        rw [F_R_eq_series_small hs.1.le hs.2, hG_eq s]
      exact hF_ana.eqOn_of_preconnected_of_eventuallyEq hG_ana' hpre ht₁_mem hev
    -- Take Abel limit as x → 1⁻ along s = t₀ * x
    have h_neBot : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact Set.mem_Iic.mpr le_rfl)
    have htend_lhs : Tendsto (fun x : ℝ => F_R k (t₀ * x))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (F_R k t₀)) := by
      have hcont : ContinuousAt (F_R k) t₀ := (F_R_analyticOnNhd hk t₀ ht₀).continuousAt
      have hmul : Tendsto (fun x : ℝ => t₀ * x) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds t₀) := by
        have h1 : Tendsto (fun x : ℝ => t₀ * x) (nhds (1 : ℝ)) (nhds (t₀ * 1)) :=
          (continuous_const.mul continuous_id).continuousAt
        rw [mul_one] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      exact hcont.tendsto.comp hmul
    have habel : Tendsto (fun x : ℝ => ∑' n : ℕ, OMA.S_mo_507347.term k n t₀ * x ^ n)
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (∑' n : ℕ, OMA.S_mo_507347.term k n t₀)) :=
      Real.tendsto_tsum_powerSeries_nhdsWithin_lt hsum₀.hasSum.tendsto_sum_nat
    have htend_rhs : Tendsto (fun x : ℝ => 1 + 2 * (k : ℝ) * x ^ 2 *
        ∑' n : ℕ, OMA.S_mo_507347.term k n t₀ * x ^ n)
        (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (nhds (1 + 2 * (k : ℝ) * ∑' n : ℕ, OMA.S_mo_507347.term k n t₀)) := by
      have hx2 : Tendsto (fun x : ℝ => x ^ 2) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (1 : ℝ)) := by
        have h1 : Tendsto (fun x : ℝ => x ^ 2) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds ((1 : ℝ) ^ 2)) :=
          ((continuous_pow 2).continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using h1
      have hprod := (hx2.const_mul (2 * (k : ℝ))).mul habel
      have hadd := hprod.const_add (1 : ℝ)
      simpa using hadd
    have hev_eq : (fun x : ℝ => F_R k (t₀ * x)) =ᶠ[nhdsWithin (1 : ℝ) (Set.Iio 1)]
        fun x : ℝ => 1 + 2 * (k : ℝ) * x ^ 2 * ∑' n : ℕ, OMA.S_mo_507347.term k n t₀ * x ^ n := by
      have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := by
        rw [mem_nhdsWithin]
        exact ⟨Set.Ioi 0, isOpen_Ioi, by norm_num, fun x hx => ⟨hx.1, hx.2⟩⟩
      filter_upwards [hIoo_mem] with x hx
      have htx_mem : t₀ * x ∈ Set.Ioo 0 t₀ :=
        ⟨mul_pos ht₀_pos hx.1, by nlinarith [hx.2]⟩
      rw [hEq_Ioo htx_mem, hG_eq (t₀ * x)]
      simp_rw [hterm_scale]
      rw [tsum_mul_left]
      ring
    exact tendsto_nhds_unique htend_lhs (htend_rhs.congr' hev_eq.symm)

end OMA.P_mo_507347_R1_H1

theorem OMA.solution : OMA.R_mo_507347_R1_H1_R1.H1 := by
  intro k hk
  refine ⟨OMA.P_mo_507347_R1_H1.F_R k,
    OMA.P_mo_507347_R1_H1.F_R_analyticOnNhd hk,
    fun t ht hsum => OMA.P_mo_507347_R1_H1.F_R_eq_series_of_summable hk ht hsum⟩
