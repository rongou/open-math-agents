import OMAStatements.S_mo_232234

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators NNReal Convolution
namespace OMA.S_mo_232234

theorem calibrated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℝ) (p : ℝ) (hm : ∀ i, AEMeasurable (Z i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc 0 1)
    (hp : ∀ i, ∫ ω, Z i ω ∂μ = p)
    (hi : Pairwise fun i j => IndepFun (Z i) (Z j) μ)
    (n : ℕ) (hn : 0 < n) :
    (∫ ω, estimate Z n ω ∂μ) = p ∧
      (∫ ω, (estimate Z n ω - p)^2 ∂μ) ≤ p * (1-p) / n := by
  have hl (i : ℕ) : MemLp (Z i) 2 μ :=
    MemLp.of_bound (hm i).aestronglyMeasurable 1 <| (hb i).mono fun ω h =>
      by simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hint (i : ℕ) : Integrable (Z i) μ := (hl i).integrable (by norm_num)
  have hv (i : ℕ) : variance (Z i) μ ≤ p*(1-p) := by
    have hle := integral_mono_ae (hl i).integrable_sq (hint i)
      ((hb i).mono fun ω h => (show (Z i ω)^2 ≤ Z i ω by nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]))
    rw [variance_eq_sub (hl i), hp i]
    rw [hp i] at hle
    change (∫ ω, Z i ω ^ 2 ∂μ) - p ^ 2 ≤ _
    linarith
  have mean : (∫ ω, estimate Z n ω ∂μ) = p := by
    simp [estimate, integral_div, integral_finsetSum _ fun i _ => hint i, hp, hn.ne']
  refine ⟨mean, ?_⟩
  have he : AEMeasurable (estimate Z n) μ := by
    unfold estimate
    exact (Finset.aemeasurable_fun_sum _ fun i _ => hm i).div_const _
  rw [← mean, ← variance_eq_integral he, mean]
  have eqf : estimate Z n = (fun ω => (n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, Z i) ω) := by
    ext ω
    simp [estimate, div_eq_inv_mul, Finset.sum_apply]
  rw [eqf, variance_const_mul, IndepFun.variance_sum (fun i _ => hl i) (fun i _ j _ h => hi h)]
  have hs := Finset.sum_le_sum (s := Finset.range n) (fun i _ => hv i)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  calc
    _ ≤ (n:ℝ)⁻¹ ^ 2 * ((n:ℝ)*(p*(1-p))) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by field_simp

theorem mean_square_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℝ) (p : ℝ) (hm : ∀ i, AEMeasurable (Z i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc 0 1)
    (hp : ∀ i, ∫ ω, Z i ω ∂μ = p)
    (hi : Pairwise fun i j => IndepFun (Z i) (Z j) μ) :
    Tendsto (fun n => ∫ ω, (estimate Z n ω - p)^2 ∂μ) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_const_div_atTop_nhds_zero_nat (p*(1-p)))
  · exact Filter.Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _
  · filter_upwards [eventually_gt_atTop 0] with n hn using (calibrated μ Z p hm hb hp hi n hn).2

/-- Genuine conditional laws have the right unconditional means on every event,
or more generally on every bounded feature of a sample. -/
theorem posterior_mean {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (X : Ω → ℝ) :
    ∫ ω, (μ[X | m]) ω ∂μ = ∫ ω, X ω ∂μ := integral_condExp hm

theorem hard_symbols {k : ℕ} (x : ℕ → Fin k) (a : Fin k) (n : ℕ) :
    estimate (fun i (_ : Unit) => if x i = a then 1 else 0) n () =
      ((Finset.range n).filter (fun i => x i = a)).card / (n:ℝ) := by
  simp [estimate, Finset.sum_boole]

theorem average_probability {k : ℕ} (q : ℕ → Fin k → ℝ) (n : ℕ) (hn : 0 < n)
    (hpos : ∀ i a, 0 ≤ q i a) (hnorm : ∀ i, ∑ a, q i a = 1) :
    (∀ a, 0 ≤ estimate (fun i (_ : Unit) => q i a) n ()) ∧
      (∑ a, estimate (fun i (_ : Unit) => q i a) n ()) = 1 := by
  constructor
  · intro a
    exact div_nonneg (Finset.sum_nonneg fun i _ => hpos i a) (Nat.cast_nonneg _)
  · simp only [estimate, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp [hnorm, hn.ne']

private theorem reveal_bounds (i : ℕ) : 0 < reveal i ∧ reveal i < 1 := by
  have h : 0 ≤ (i:ℝ) := by positivity
  unfold reveal
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (i:ℝ)]

theorem weight_nonneg {n : ℕ} (m : Fin n → Bool) : 0 ≤ weight m := by
  apply Finset.prod_nonneg
  intro i _
  split <;> obtain ⟨hp,hq⟩ := reveal_bounds i <;> linarith

theorem weight_one (n : ℕ) : ∑ m : Fin n → Bool, weight m = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if b then reveal i else 1 - reveal i)]
  simp

theorem weight_blank (n : ℕ) : weight (fun _ : Fin n => false) = ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
  unfold weight
  simp only [Bool.false_eq_true, ↓reduceIte]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    change (∏ i : Fin n, (1-reveal i)) * (1-reveal n) = _
    rw [ih]
    unfold reveal
    push_cast
    have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem risk_lower (n : ℕ) (T : (Fin n → ℝ) → ℝ) :
    ((n:ℝ)+2)/(2*((n:ℝ)+1)) ≤ risk T false + risk T true := by
  let blank : Fin n → Bool := fun _ => false
  have term (truth : Bool) : weight blank * |T (reports truth blank) -
      (if truth then 1 else 0)| ≤ risk T truth := by
    exact Finset.single_le_sum (f := fun m : Fin n → Bool => weight m *
      |T (reports truth m) - (if truth then 1 else 0)|)
      (fun m _ => mul_nonneg (weight_nonneg m) (abs_nonneg _)) (Finset.mem_univ blank)
  have h0 := term false
  have h1 := term true
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h0 h1
  have e (b : Bool) : reports b blank = fun _ => 1 / 2 := by
    ext
    simp [reports, blank]
  rw [e] at h0 h1
  have htriangle : 1 ≤ |T (fun _ => 1/2)| + |T (fun _ => 1/2) - 1| := by
    have h := abs_add_le (T (fun _ => 1/2)) (1-T (fun _ => 1/2))
    rw [show T (fun _ => 1/2) + (1-T (fun _ => 1/2)) = 1 by ring, abs_one, abs_sub_comm] at h
    exact h
  have hw := mul_le_mul_of_nonneg_left htriangle (weight_nonneg blank)
  change weight (fun _ : Fin n => false) * _ ≤ _ at hw
  rw [← weight_blank n]
  nlinarith only [h0,h1,hw]

theorem no_consistency (T : (n : ℕ) → (Fin n → ℝ) → ℝ) :
    ¬ (Tendsto (fun n => errorProb (T n) false) atTop (𝓝 0) ∧
       Tendsto (fun n => errorProb (T n) true) atTop (𝓝 0)) := by
  intro ⟨h₀,h₁⟩
  have hsum := h₀.add h₁
  simp only [add_zero] at hsum
  have h (n : ℕ) : (1:ℝ)/2 ≤ errorProb (T n) false + errorProb (T n) true := by
    let blank : Fin n → Bool := fun _ => false
    have e (b : Bool) : reports b blank = fun _ => 1/2 := by ext; simp [reports, blank]
    let bad (b : Bool) (m : Fin n → Bool) : ℝ :=
      if 1/2 ≤ |T n (reports b m) - (if b then 1 else 0)| then weight m else 0
    have hb (b : Bool) (m : Fin n → Bool) : 0 ≤ bad b m := by
      exact ite_nonneg (weight_nonneg m) le_rfl
    have term (b : Bool) : bad b blank ≤ errorProb (T n) b :=
      Finset.single_le_sum (f:=bad b) (fun m _ => hb b m) (Finset.mem_univ _)
    have cover : weight blank ≤ bad false blank + bad true blank := by
      simp only [bad, e, Bool.false_eq_true, ↓reduceIte, sub_zero]
      by_cases hT : (1:ℝ)/2 ≤ T n (fun _ => 1/2)
      · rw [if_pos (hT.trans (le_abs_self _))]
        split <;> linarith [weight_nonneg blank]
      · have hT' : (1:ℝ)/2 ≤ |T n (fun _ => 1/2) - 1| :=
          le_trans (by linarith) (neg_le_abs _)
        rw [if_pos hT']
        split <;> linarith [weight_nonneg blank]
    calc
      (1:ℝ)/2 ≤ weight blank := by
        rw [show weight blank = _ from weight_blank n]
        apply (le_div_iff₀ (by positivity)).2
        linarith
      _ ≤ _ := cover.trans (add_le_add (term false) (term true))
  have := le_of_tendsto_of_tendsto' tendsto_const_nhds hsum h
  norm_num at this

private theorem norm_wave (t y : ℝ) : ‖wave t y‖ = 1 := by simp only [wave, Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

theorem fourier_risk {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure ℝ) [IsProbabilityMeasure P] (v : ℕ → ℝ≥0) (Y : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (Y i)) (hi : Pairwise fun i j => IndepFun (Y i) (Y j) μ)
    (hlaw : ∀ i, μ.map (Y i) = P ∗ gaussianReal 0 (v i))
    (t : ℝ) (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (n : ℕ) (hn : 0 < n) :
    (∫ ω, fourierEstimate v Y t L n ω ∂μ) = L (charFun P t) ∧
    (∫ ω, (fourierEstimate v Y t L n ω - L (charFun P t))^2 ∂μ) ≤ 1 / information v t n := by
  let X (i : ℕ) (ω : Ω) := L (wave t (Y i ω))
  let U (i : ℕ) (ω : Ω) := gain (v i) t * X i ω
  have mw : Measurable (wave t) := by unfold wave; fun_prop
  have mx (i : ℕ) : Measurable (X i) := L.continuous.measurable.comp (mw.comp (hm i))
  have bx (i : ℕ) (ω : Ω) : ‖X i ω‖ ≤ 1 := by
    calc
      ‖X i ω‖ ≤ ‖L‖ * ‖wave t (Y i ω)‖ := L.le_opNorm _
      _ ≤ 1 := by simpa [norm_wave] using hL
  have lx (i : ℕ) : MemLp (X i) 2 μ := MemLp.of_bound (mx i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (bx i))
  have lu (i : ℕ) : MemLp (U i) 2 μ := (lx i).const_mul _
  have iu (i : ℕ) : Integrable (U i) μ := (lu i).integrable (by norm_num)
  have eg (i : ℕ) : (∫ ω, wave t (Y i ω) ∂μ) = (gain (v i) t : ℂ) * charFun P t := by
    rw [← integral_map (hm i).aemeasurable mw.aestronglyMeasurable, hlaw]
    have eqwave (ν : Measure ℝ) : (∫ y, wave t y ∂ν) = charFun ν t := by
      simp [wave, charFun_apply_real]
    rw [eqwave, charFun_conv, charFun_gaussianReal]
    simp [gain, Complex.ofReal_exp, mul_comm (charFun P t), neg_div]
  have ex (i : ℕ) : ∫ ω, X i ω ∂μ = gain (v i) t * L (charFun P t) := by
    have iw : Integrable (fun ω => wave t (Y i ω)) μ :=
      Integrable.of_bound ((mw.comp (hm i)).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun _ => (norm_wave _ _).le)
    change (∫ ω, L (wave t (Y i ω)) ∂μ) = _
    rw [L.integral_comp_comm iw, eg]
    exact L.map_smul (gain (v i) t) _
  have eu (i : ℕ) : (∫ ω, U i ω ∂μ) = gain (v i) t ^ 2 * L (charFun P t) := by
    simp [U, integral_const_mul, ex, pow_two, mul_assoc]
  have vbound (i : ℕ) : variance (X i) μ ≤ 1 := by
    have h := integral_mono_ae (lx i).integrable_sq (integrable_const (1:ℝ))
      <| Filter.Eventually.of_forall fun ω => show (X i ω)^2 ≤ 1 from by
        have hb := bx i ω
        rw [Real.norm_eq_abs, abs_le] at hb
        nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ X i ω + 1 by linarith [hb.1])]
    simp only [integral_const, probReal_univ, one_smul] at h
    exact (variance_le_expectation_sq (mx i).aestronglyMeasurable).trans h
  have hpos : 0 < information v t n := Finset.sum_pos
    (fun i _ => pow_pos (Real.exp_pos _) _) (Finset.nonempty_range_iff.mpr hn.ne')
  have mean : (∫ ω, fourierEstimate v Y t L n ω ∂μ) = L (charFun P t) := by
    change (∫ ω, (∑ i ∈ Finset.range n, U i ω) / information v t n ∂μ) = _
    rw [integral_div, integral_finsetSum _ fun i _ => iu i]
    simp only [eu, ← Finset.sum_mul]
    change information v t n * _ / information v t n = _
    field_simp
  refine ⟨mean, ?_⟩
  have hu (i : ℕ) : Measurable (U i) := (mx i).const_mul _
  have he : AEMeasurable (fourierEstimate v Y t L n) μ := by
    exact (Finset.aemeasurable_fun_sum _ fun i _ => (hu i).aemeasurable).div_const _
  rw [← mean, ← variance_eq_integral he]
  have eqf : fourierEstimate v Y t L n =
      (fun ω => (information v t n)⁻¹ * (∑ i ∈ Finset.range n, U i) ω) := by
    ext ω
    simp [fourierEstimate, X,U, Finset.sum_apply, div_eq_inv_mul]
  have hind : Pairwise fun i j => IndepFun (U i) (U j) μ := by
    intro i j hij
    exact (hi hij).comp ((L.continuous.measurable.comp mw).const_mul (gain (v i) t))
      ((L.continuous.measurable.comp mw).const_mul (gain (v j) t))
  rw [eqf, variance_const_mul, IndepFun.variance_sum (fun i _ => lu i) (fun _ _ _ _ h => hind h)]
  have hv (i : ℕ) : variance (U i) μ ≤ gain (v i) t ^ 2 := by
    unfold U
    rw [variance_const_mul]
    simpa using mul_le_mul_of_nonneg_left (vbound i) (sq_nonneg (gain (v i) t))
  calc
    _ ≤ (information v t n)⁻¹ ^ 2 * information v t n :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hv i)) (sq_nonneg _)
    _ = _ := by field_simp

theorem smoothed_reports (v h : ℝ≥0) (y : ℝ) :
    gaussianReal y v ∗ gaussianReal 0 h = gaussianReal y (v + h) := by
  simp [gaussianReal_conv_gaussianReal]

theorem fourier_consistency {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure ℝ) [IsProbabilityMeasure P] (v : ℕ → ℝ≥0) (Y : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (Y i)) (hi : Pairwise fun i j => IndepFun (Y i) (Y j) μ)
    (hlaw : ∀ i, μ.map (Y i) = P ∗ gaussianReal 0 (v i))
    (t : ℝ) (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (hinfo : Tendsto (information v t) atTop atTop) :
    Tendsto (fun n => ∫ ω, (fourierEstimate v Y t L n ω - L (charFun P t))^2 ∂μ)
      atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (show Tendsto (fun n => 1 / information v t n) atTop (𝓝 0) by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hinfo)
  · exact Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _
  · filter_upwards [eventually_gt_atTop 0] with n hn using
      (fourier_risk μ P v Y hm hi hlaw t L hL n hn).2

end OMA.S_mo_232234

open OMA.S_mo_232234 in
theorem OMA.solution : type_of% @OMA.S_mo_232234.main := by
  exact ⟨@posterior_mean, @average_probability, @hard_symbols, @calibrated, @mean_square_limit, @weight_one, @weight_blank, @risk_lower, @no_consistency, @smoothed_reports, @fourier_risk, @fourier_consistency⟩
