import OMAStatements.S_mo_472380

/-!
The table follows by expanding monomials after one Gaussian fit and integrating
over independent normal and gamma innovations. Multiplication by a half-power
of a gamma variable shifts its shape; this gives the gamma ratio for every
standard-deviation moment. Gaussian differentiation gives the fourth normal
moment. Two polynomial bounds for the square root control its expected bias
to the orders needed. In one round the mean and scale errors are independent:
the squared mean error alone contributes exactly 2/M^2 to the variance.
-/

noncomputable section
namespace OMA.S_mo_472380

section
open MeasureTheory ProbabilityTheory Real

theorem normalMoment_four : normalMoment 4 = 3 := by
  let e := fun t : ℝ => Real.exp (t^2/2)
  have h (x : ℝ) : HasDerivAt e (x * e x) x := by
    convert (((hasDerivAt_id x).pow 2).div_const 2).exp using 1 <;> simp [e] <;> ring
  have h₁ : deriv e = fun x => x * e x := funext fun x => (h x).deriv
  have h₂ : deriv (fun x : ℝ => x * e x) = fun x => (1+x^2)*e x := by
    funext x
    exact ((hasDerivAt_id x).mul (h x)).deriv.trans (by simp [id]; ring)
  have h₃ : deriv (fun x : ℝ => (1+x^2)*e x) = fun x => (3*x+x^3)*e x := by
    funext x
    have hp := (((hasDerivAt_id x).pow 2).const_add 1).mul (h x)
    exact hp.deriv.trans (by simp [id]; ring)
  have h₄ : deriv (fun x : ℝ => (3*x+x^3)*e x) 0 = 3 := by
    have hp := (((hasDerivAt_id (0:ℝ)).const_mul 3).add ((hasDerivAt_id (0:ℝ)).pow 3)).mul (h 0)
    exact hp.deriv.trans (by norm_num [e,id])
  have hm := iteratedDeriv_mgf_zero (X:=id) (μ:=gaussianReal 0 1) (by simp) 4
  have he : mgf id (gaussianReal 0 1) = e := by rw [mgf_id_gaussianReal]; simp [e]
  change _ = normalMoment 4 at hm
  rw [← hm, he]
  change iteratedDeriv (3+1) e 0 = 3
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, h₁, h₂, h₃, h₄]

theorem normalMoment_two : normalMoment 2 = 1 := by
  have h := variance_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at h
  simpa [normalMoment] using h

end

section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

theorem gamma_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x, f x ∂gammaMeasure a r = ∫ x, gammaPDFReal a r x * f x := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul]
  · simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]
  · exact (measurable_gammaPDFReal _ _).ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

theorem gamma_mass {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : ∫ x, gammaPDFReal a r x = 1 := by
  letI := isProbabilityMeasure_gammaMeasure ha hr
  simpa using (gamma_integral ha hr (fun _ => 1)).symm

theorem chi_moment {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ∫ x, (Real.sqrt x)^j ∂gammaMeasure a a = chiMoment a j := by
  let t : ℝ := j/2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hat : 0 < a+t := by linarith
  rw [gamma_integral ha ha]
  calc
    _ = ∫ x, chiMoment a j * gammaPDFReal (a+t) a x := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0:ℝ)] with x hx
      by_cases hx' : 0 ≤ x
      · have hxpos : 0 < x := lt_of_le_of_ne hx' (Ne.symm hx)
        have hs : (Real.sqrt x)^j = x^t := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx']; congr 1; dsimp [t]; ring
        have hxpow : x^(a+t-1) = x^(a-1) * x^t := by
          rw [← Real.rpow_add hxpos]; congr 1; ring
        simp only [gammaPDFReal, if_pos hx', hs, hxpow, Real.rpow_add ha, chiMoment]
        change a^a / Gamma a * x^(a-1) * exp (-(a*x)) * x^t =
          Gamma (a+t)/(Gamma a * a^t)*(a^a*a^t/Gamma (a+t)* (x^(a-1)*x^t)*exp (-(a*x)))
        field_simp [(Gamma_pos_of_pos ha).ne', (Gamma_pos_of_pos hat).ne', (rpow_pos_of_pos ha t).ne'] <;> ring
      · simp [gammaPDFReal, hx']
    _ = _ := by rw [integral_const_mul, gamma_mass hat ha, mul_one]

theorem chi_integrable {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Integrable (fun x => (Real.sqrt x)^j) (gammaMeasure a a) := by
  apply Integrable.of_integral_ne_zero
  rw [chi_moment ha]
  exact ne_of_gt (by unfold chiMoment; apply div_pos (Gamma_pos_of_pos (by positivity)); positivity)

end

section
open MeasureTheory ProbabilityTheory Real

theorem shape_pos (n : ℕ) : 0 < shape n := by unfold shape samples; linarith [Nat.cast_nonneg (α:=ℝ) n]

instance noise_probability (n : ℕ) : IsProbabilityMeasure (noiseLaw n) := by
  letI := isProbabilityMeasure_gammaMeasure (shape_pos n) (shape_pos n)
  unfold noiseLaw
  infer_instance

theorem update_measurable (n : ℕ) : Measurable (update n) := by unfold update; fun_prop

instance chain_probability (ns : List ℕ) : IsProbabilityMeasure (chain ns) := by
  induction ns with
  | nil => change IsProbabilityMeasure (Measure.dirac _); infer_instance
  | cons n ns ih =>
    letI := ih
    exact Measure.isProbabilityMeasure_map (update_measurable n).aemeasurable

theorem monomial_measurable (a b : ℕ) : Measurable (monomial a b) := by unfold monomial; fun_prop

noncomputable def term (n a b k : ℕ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  coefficient n a k * (monomial (a-k) (k+b) p.1 * (p.2.1^k * (Real.sqrt p.2.2)^b))

theorem expand_update (n a b : ℕ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    monomial a b (update n p) = ∑ k ∈ Finset.range (a+1), term n a b k p := by
  simp only [monomial, update, term, coefficient]
  rw [add_comm p.1.1, add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_pow, pow_add]
  ring

theorem table_correct (ns : List ℕ) (a b : ℕ) :
    Integrable (monomial a b) (chain ns) ∧ ∫ u, monomial a b u ∂chain ns = table ns a b := by
  induction ns generalizing a b with
  | nil => simp [chain, table, integrable_dirac]
  | cons n ns ih =>
    have hn (k : ℕ) : Integrable (fun z : ℝ => z^k) (gaussianReal 0 1) :=
      integrable_pow_of_mem_interior_integrableExpSet (X:=id) (by simp) _
    have ht (k : ℕ) : Integrable (term n a b k) ((chain ns).prod (noiseLaw n)) :=
      ((ih (a-k) (k+b)).1.mul_prod ((hn k).mul_prod (chi_integrable (shape_pos n) b))).const_mul _
    have eqfun : monomial a b ∘ update n =
        fun p => ∑ k ∈ Finset.range (a+1), term n a b k p := funext (expand_update n a b)
    constructor
    · rw [chain, integrable_map_measure (monomial_measurable a b).aestronglyMeasurable
        (update_measurable n).aemeasurable, eqfun]
      exact integrable_finsetSum _ fun k _ => ht k
    · rw [chain, integral_map (update_measurable n).aemeasurable (monomial_measurable a b).aestronglyMeasurable]
      simp_rw [expand_update]
      rw [integral_finsetSum _ fun k _ => ht k]
      apply Finset.sum_congr rfl
      intro k _
      letI := isProbabilityMeasure_gammaMeasure (shape_pos n) (shape_pos n)
      unfold term noiseLaw
      rw [integral_const_mul, integral_prod_mul (monomial (a-k) (k+b)) (fun q : ℝ × ℝ => q.1^k*(Real.sqrt q.2)^b),
        integral_prod_mul (fun z : ℝ => z^k) (fun x : ℝ => (Real.sqrt x)^b), (ih _ _).2, chi_moment (shape_pos n)]
      rfl

end

section
open MeasureTheory ProbabilityTheory Real

theorem evaluate_integral (ns : List ℕ) (xs : Terms) :
    let f := fun u => evaluate (fun a b => monomial a b u) xs
    Integrable f (chain ns) ∧ ∫ u, f u ∂chain ns = evaluate (table ns) xs := by
  induction xs with
  | nil => simp [evaluate]
  | cons x xs ih =>
    obtain ⟨c,a,b⟩ := x
    have ht := table_correct ns a b
    constructor
    · exact (ht.1.const_mul c).add ih.1
    · change ∫ u, c * monomial a b u + evaluate (fun a b => monomial a b u) xs ∂chain ns = _
      rw [integral_add (ht.1.const_mul c) ih.1, integral_const_mul, ht.2, ih.2]
      rfl

theorem eval_loss (u : ℝ × ℝ) :
    evaluate (fun a b => monomial a b u) lossTerms = loss u := by
  simp [lossTerms, evaluate, monomial, loss]; ring

theorem eval_loss_square (u : ℝ × ℝ) :
    evaluate (fun a b => monomial a b u) lossSquareTerms = loss u ^ 2 := by
  simp [lossSquareTerms, evaluate, monomial, loss]; ring

theorem exact_risk (ns : List ℕ) :
    ∫ u, loss u ∂chain ns = evaluate (table ns) lossTerms ∧
      variance loss (chain ns) = evaluate (table ns) lossSquareTerms - (evaluate (table ns) lossTerms)^2 := by
  have h := evaluate_integral ns lossTerms
  have h₂ := evaluate_integral ns lossSquareTerms
  simp only [eval_loss] at h
  simp only [eval_loss_square] at h₂
  refine ⟨h.2, ?_⟩
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (by unfold loss; fun_prop)).2 h₂.1)]
  rw [← h.2, ← h₂.2]
  rfl

end

section
open MeasureTheory ProbabilityTheory Real

@[simp] theorem normal_zero : normalMoment 0 = 1 := by simp [normalMoment]

@[simp] theorem normal_one : normalMoment 1 = 0 := by simp [normalMoment, integral_id_gaussianReal]

@[simp] theorem chi_zero {a : ℝ} (ha : 0 < a) : chiMoment a 0 = 1 := by
  simp [chiMoment, (Gamma_pos_of_pos ha).ne']

@[simp] theorem chi_two {a : ℝ} (ha : 0 < a) : chiMoment a 2 = 1 := by
  norm_num [chiMoment, Gamma_add_one ha.ne']
  field_simp [(Gamma_pos_of_pos ha).ne', ha.ne'] <;> ring

theorem scale_squared (n : ℕ) : stepScale n ^ 2 = (samples n)⁻¹ := by
  have h : 0 ≤ samples n := by unfold samples; positivity
  simp [stepScale, inv_pow, Real.sq_sqrt h]

theorem low_moments (ns : List ℕ) :
    table ns 0 0 = 1 ∧ table ns 0 1 = chiProduct ns ∧ table ns 0 2 = 1 ∧
    table ns 2 0 = reciprocalSum ns := by
  induction ns with
  | nil => norm_num [table, monomial, chiProduct, reciprocalSum]
  | cons n ns ih =>
    rcases ih with ⟨h₀,h₁,h₂,h₃⟩
    norm_num [table, coefficient, Finset.sum_range_succ, chiProduct, reciprocalSum,
      shape_pos, normalMoment_two, h₀, h₁, h₂, h₃, scale_squared]

end

section
open MeasureTheory ProbabilityTheory Real

theorem chi_step {a : ℝ} (ha : 0 < a) (k : ℕ) :
    chiMoment a (k+2) = ((a+k/2)/a)*chiMoment a k := by
  have h : 0 < a + (k:ℝ)/2 := by positivity
  unfold chiMoment
  push_cast
  rw [show ((k:ℝ)+2)/2 = k/2+1 by ring, ← add_assoc, Gamma_add_one h.ne', Real.rpow_add ha, Real.rpow_one]
  field_simp

theorem chi_polynomial {a : ℝ} (ha : 0 < a) (xs : Terms) :
    let f := fun x => evaluate (fun _ b => (Real.sqrt x)^b) xs
    Integrable f (gammaMeasure a a) ∧
      ∫ x, f x ∂gammaMeasure a a = evaluate (fun _ b => chiMoment a b) xs := by
  induction xs with
  | nil => simp [evaluate]
  | cons v xs ih =>
    rcases v with ⟨c,j,k⟩
    have h := (chi_integrable ha k).const_mul c
    constructor
    · exact h.add ih.1
    · change ∫ x, c*(Real.sqrt x)^k + evaluate (fun _ b => (Real.sqrt x)^b) xs ∂gammaMeasure a a = _
      rw [integral_add h ih.1, integral_const_mul, chi_moment ha, ih.2]
      rfl

def upperTerms : Terms := [(1,0,6),(-5,0,4),(15,0,2),(5,0,0)]

def remTerms : Terms := [(1,0,8),(-4,0,6),(6,0,4),(-4,0,2),(1,0,0)]

theorem upper_eval (t : ℝ) : evaluate (fun _ b => t^b) upperTerms = t^6-5*t^4+15*t^2+5 := by
  simp [evaluate,upperTerms]; ring

theorem rem_eval (t : ℝ) : evaluate (fun _ b => t^b) remTerms = (t^2-1)^4 := by
  simp [evaluate,remTerms]; ring

theorem taylor_point {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ evaluate (fun _ b => t^b) upperTerms - 16*t ∧
    evaluate (fun _ b => t^b) upperTerms - 16*t ≤ 5 * evaluate (fun _ b => t^b) remTerms := by
  rw [upper_eval, rem_eval, show t^6-5*t^4+15*t^2+5-16*t=(t-1)^4*(t^2+4*t+5) by ring]
  constructor
  · positivity
  · have h : t^2+4*t+5 ≤ 5*(t+1)^4 := by apply sub_nonneg.mp; ring_nf; positivity
    calc _ ≤ (t-1)^4*(5*(t+1)^4) := mul_le_mul_of_nonneg_left h (by positivity)
         _ = _ := by ring

theorem fourth_remainder {a : ℝ} (ha : 0 < a) :
    evaluate (fun _ b => chiMoment a b) upperTerms = 16-2/a+2/a^2 ∧
    evaluate (fun _ b => chiMoment a b) remTerms = 3/a^2+6/a^3 := by
  have h₄ := chi_step ha 2
  have h₆ := chi_step ha 4
  have h₈ := chi_step ha 6
  norm_num [chi_two ha] at h₄ h₆ h₈
  constructor <;> simp [evaluate, upperTerms, remTerms, h₈, h₆, h₄, chi_two ha, chi_zero ha] <;>
    field_simp [ha.ne'] <;> ring

theorem chi_bounds {a : ℝ} (ha : 0 < a) :
    0 ≤ (16-2/a+2/a^2) - 16*chiMoment a 1 ∧
    (16-2/a+2/a^2) - 16*chiMoment a 1 ≤ 5*(3/a^2+6/a^3) := by
  let μ := gammaMeasure a a
  let U := fun x : ℝ => evaluate (fun _ b => (Real.sqrt x)^b) upperTerms
  let B := fun x : ℝ => evaluate (fun _ b => (Real.sqrt x)^b) remTerms
  have hU := chi_polynomial ha upperTerms
  have hB := chi_polynomial ha remTerms
  have hχ : Integrable (fun x : ℝ => Real.sqrt x) μ := by simpa using chi_integrable ha 1
  have hint : (∫ x, U x - 16*Real.sqrt x ∂μ) = (16-2/a+2/a^2) -16*chiMoment a 1 := by
    rw [integral_sub hU.1 (hχ.const_mul 16), integral_const_mul, hU.2, (fourth_remainder ha).1]
    have h₁ := chi_moment ha 1
    rw [show (∫ x, Real.sqrt x ∂μ) = chiMoment a 1 by simpa [μ] using h₁]
  rw [← hint]
  constructor
  · exact integral_nonneg fun x => (taylor_point (Real.sqrt_nonneg x)).1
  · have hi : ∫ x, U x-16*Real.sqrt x ∂μ ≤ ∫ x, 5*B x ∂μ :=
      integral_mono (hU.1.sub (hχ.const_mul 16)) (hB.1.const_mul 5) fun x => (taylor_point (Real.sqrt_nonneg x)).2
    rwa [integral_const_mul, hB.2, (fourth_remainder ha).2] at hi

end

section
open MeasureTheory ProbabilityTheory Real

theorem chi_interval {a : ℝ} (ha : 0 < a) : 0 ≤ chiMoment a 1 ∧ chiMoment a 1 ≤ 1 := by
  letI := isProbabilityMeasure_gammaMeasure ha ha
  have h := chi_moment ha 1
  simp only [pow_one] at h
  constructor
  · rw [← h]; exact integral_nonneg fun x => Real.sqrt_nonneg x
  · have H := integral_mono ((chi_integrable ha 1).const_mul 2)
        ((chi_integrable ha 2).add (integrable_const (μ:=gammaMeasure a a) (1:ℝ)))
        (fun x => show 2*(Real.sqrt x)^1 ≤ (Real.sqrt x)^2 +1 by
          simp only [pow_one]; nlinarith [sq_nonneg (Real.sqrt x-1)])
    simp only [Pi.add_apply] at H
    rw [integral_const_mul, chi_moment ha, integral_add (chi_integrable ha 2) (integrable_const _),
      chi_moment ha, chi_two ha, integral_const] at H
    simp at H
    linarith

theorem sampling_bounds (n : ℕ) :
    let x := (samples n)⁻¹
    let y := (shape n)⁻¹
    0 < x ∧ x ≤ 1/2 ∧ 0 < y ∧ y ≤ 2 ∧ y ≤ 4*x ∧ y-2*x=x*y := by
  have hm : 2 ≤ samples n := by unfold samples; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ha := shape_pos n
  dsimp only
  have eq : 2*shape n=samples n-1 := by unfold shape; ring
  have hm' : 0 < samples n := by linarith
  have hl : 1 ≤ 2*shape n := by linarith
  refine ⟨by positivity, ?_, by positivity, ?_, ?_, ?_⟩
  · rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hm
  · rw [inv_eq_one_div, div_le_iff₀ ha]; linarith
  · rw [inv_eq_one_div, div_le_iff₀ ha]
    field_simp [hm'.ne']; nlinarith
  · field_simp [hm'.ne',ha.ne']; linarith

theorem chi_single_error (n : ℕ) :
    |chiMoment (shape n) 1 - (1-(samples n)⁻¹/4)| ≤ 80*((samples n)⁻¹)^2 := by
  let x := (samples n)⁻¹
  let y := (shape n)⁻¹
  let c := chiMoment (shape n) 1
  obtain ⟨hx,hxh,hy,hyh,hyx,he⟩ := sampling_bounds n
  change y-2*x=x*y at he
  change y ≤ 2 at hyh
  change y ≤ 4*x at hyx
  change 0 < x at hx
  change 0 < y at hy
  have H := chi_bounds (shape_pos n)
  simp only [div_eq_mul_inv, ← inv_pow] at H
  change 0 ≤ (16-2*y+2*y^2)-16*c ∧ (16-2*y+2*y^2)-16*c ≤ 5*(3*y^2+6*y^3) at H
  have h3 : y^3 ≤ 2*y^2 := by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hyh)]
  have h2 : y^2 ≤ 16*x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (show 0 ≤ 4*x+y by positivity)]
  have hxy : x*y ≤ 4*x^2 := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hyx)]
  change |c-(1-x/4)| ≤ 80*x^2
  rw [abs_le]
  constructor <;> nlinarith [H.1,H.2,mul_nonneg hx.le hy.le,sq_nonneg x]

theorem sum_nonnegative (ns : List ℕ) : 0 ≤ reciprocalSum ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => exact add_nonneg ih (sampling_bounds n).1.le

theorem product_error (ns : List ℕ) :
    |chiProduct ns - (1-reciprocalSum ns/4)| ≤ 80*(reciprocalSum ns)^2 := by
  induction ns with
  | nil => norm_num [chiProduct,reciprocalSum]
  | cons n ns ih =>
    let c := chiMoment (shape n) 1
    let x := (samples n)⁻¹
    let s := reciprocalSum ns
    let p := chiProduct ns
    obtain ⟨hc,hc'⟩ := chi_interval (shape_pos n)
    have hc01 : 0 ≤ c ∧ c ≤ 1 := ⟨hc,hc'⟩
    have hs : 0 ≤ s := sum_nonnegative ns
    obtain ⟨hx,hxh,_⟩ := sampling_bounds n
    have hx' : 0 ≤ x := hx.le
    have hxh' : x ≤ 1/2 := hxh
    have hδ : |c-(1-x/4)| ≤ 80*x^2 := chi_single_error n
    have hl := (abs_le.mp hδ).1
    have hgap : 1-c ≤ 41*x := by nlinarith [mul_nonneg hx' (sub_nonneg.mpr hxh')]
    change |p-(1-s/4)| ≤ 80*s^2 at ih
    change |p*c-(1-(s+x)/4)| ≤ 80*(s+x)^2
    rw [show p*c-(1-(s+x)/4)=c*(p-(1-s/4))+(c-(1-x/4))+(1-c)*(s/4) by ring]
    calc
      _ ≤ |c*(p-(1-s/4))| + |c-(1-x/4)| + |(1-c)*(s/4)| :=
        (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
      _ ≤ 80*s^2 + 80*x^2 + 41*x*(s/4) := by
        rw [abs_mul, abs_of_nonneg hc01.1, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hc01.2) (by positivity))]
        exact add_le_add (add_le_add ((mul_le_mul_of_nonneg_right hc01.2 (abs_nonneg _)).trans
          (by simpa using ih)) hδ) (mul_le_mul_of_nonneg_right hgap (by positivity))
      _ ≤ _ := by nlinarith [mul_nonneg hs hx']

theorem expected_risk (ns : List ℕ) :
    (∫ u, loss u ∂chain ns) = reciprocalSum ns+2*(1-chiProduct ns) := by
  rw [(exact_risk ns).1]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := low_moments ns
  simp [lossTerms,evaluate,h₀,h₁,h₂,h₃]; ring

theorem expected_risk_error (ns : List ℕ) :
    |(∫ u, loss u ∂chain ns) - (3/2)*reciprocalSum ns| ≤ 160*(reciprocalSum ns)^2 := by
  rw [expected_risk, show reciprocalSum ns+2*(1-chiProduct ns) - (3/2)*reciprocalSum ns =
      -2*(chiProduct ns-(1-reciprocalSum ns/4)) by ring, abs_mul]
  norm_num
  linarith [product_error ns]

end

section
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

theorem normal_square_mem : MemLp (fun z : ℝ => z^2) 2 (gaussianReal 0 1) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  simpa [← pow_mul] using integrable_pow_of_mem_interior_integrableExpSet
    (X:=id) (μ:=gaussianReal 0 1) (by simp) 4

theorem normal_square_variance : variance (fun z : ℝ => z^2) (gaussianReal 0 1) = 2 := by
  rw [variance_eq_sub normal_square_mem]
  change (∫ z : ℝ, (z^2)^2 ∂gaussianReal 0 1) - (normalMoment 2)^2 = _
  simp only [← pow_mul]
  change normalMoment 4 - (normalMoment 2)^2 = _
  rw [normalMoment_four, normalMoment_two]
  norm_num

theorem chi_loss_mem {a : ℝ} (ha : 0 < a) :
    MemLp (fun x => (Real.sqrt x-1)^2) 2 (gammaMeasure a a) := by
  letI := isProbabilityMeasure_gammaMeasure ha ha
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  have H := ((((chi_integrable ha 4).sub ((chi_integrable ha 3).const_mul 4)).add
    ((chi_integrable ha 2).const_mul 6)).sub ((chi_integrable ha 1).const_mul 4)).add
    (integrable_const (μ:=gammaMeasure a a) (1:ℝ))
  apply H.congr
  filter_upwards with x
  simp only [Pi.add_apply,Pi.sub_apply]; ring

theorem variance_one_round (n : ℕ) :
    variance loss (chain [n]) =
      2 / (samples n)^2 + variance (fun x => (Real.sqrt x-1)^2) (gammaMeasure (shape n) (shape n)) := by
  letI := isProbabilityMeasure_gammaMeasure (shape_pos n) (shape_pos n)
  have eq : chain [n] = (noiseLaw n).map (fun q : ℝ × ℝ => (stepScale n*q.1,Real.sqrt q.2)) := by
    rw [chain, chain, Measure.dirac_prod, Measure.map_map (update_measurable n) measurable_prodMk_left]
    congr 1
    funext q
    simp [Function.comp_def, update]
  rw [eq, variance_map (by unfold loss; fun_prop) (by fun_prop)]
  have hw : loss ∘ (fun q : ℝ × ℝ => (stepScale n*q.1,Real.sqrt q.2)) =
      (fun q : ℝ × ℝ => (stepScale n)^2 * q.1^2 + (Real.sqrt q.2-1)^2) := by
    funext q; simp [loss, mul_pow]
  rw [hw]
  change variance _ ((gaussianReal 0 1).prod (gammaMeasure (shape n) (shape n))) = _
  rw [variance_add_prod (normal_square_mem.const_mul ((stepScale n)^2)) (chi_loss_mem (shape_pos n)),
    variance_const_mul, normal_square_variance, scale_squared]
  ring

theorem scaled_floor (n : ℕ) : 2 ≤ samples n ^ 2 * variance loss (chain [n]) := by
  rw [variance_one_round]
  have hm : 0 < samples n := by unfold samples; positivity
  have hh := variance_nonneg (fun x => (Real.sqrt x-1)^2) (gammaMeasure (shape n) (shape n))
  field_simp [hm.ne']
  nlinarith [mul_nonneg (sq_nonneg (samples n)) hh]

theorem wrong_coefficient :
    ¬ Tendsto (fun n : ℕ => samples n ^ 2 * variance loss (chain [n])) atTop (𝓝 (3/2 : ℝ)) := by
  intro hc
  have hh : (2:ℝ) ≤ 3/2 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hc (Eventually.of_forall scaled_floor)
  linarith

end

section
open MeasureTheory ProbabilityTheory Real

def upperFive : Terms := [(7,0,10),(-45,0,8),(126,0,6),(-210,0,4),(315,0,2),(63,0,0)]

def remainderSix : Terms := [(1,0,12),(-6,0,10),(15,0,8),(-20,0,6),(15,0,4),(-6,0,2),(1,0,0)]

theorem fifth_point {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ evaluate (fun _ b => t^b) upperFive - 256*t ∧
    evaluate (fun _ b => t^b) upperFive - 256*t ≤ 63 * evaluate (fun _ b => t^b) remainderSix := by
  let q := 7*t^4+42*t^3+102*t^2+122*t+63
  have hu : evaluate (fun _ b => t^b) upperFive - 256*t = (t-1)^6*q := by
    simp [upperFive,evaluate,q]; ring
  have hr : evaluate (fun _ b => t^b) remainderSix = (t^2-1)^6 := by simp [remainderSix,evaluate]; ring
  rw [hu,hr]
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hb : q ≤ 63*(t+1)^6 := by apply sub_nonneg.mp; dsimp [q]; ring_nf; positivity
  exact ⟨mul_nonneg (by positivity) hq,
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (t-1)^6)).trans_eq (by ring)⟩

theorem sixth_integrals {a : ℝ} (ha : 0 < a) :
    let y := a⁻¹
    evaluate (fun _ b => chiMoment a b) upperFive = 256-32*y+2*y^2+80*y^3+168*y^4 ∧
    evaluate (fun _ b => chiMoment a b) remainderSix = 15*y^3+130*y^4+120*y^5 := by
  have h₄ := chi_step ha 2
  have h₆ := chi_step ha 4
  have h₈ := chi_step ha 6
  have h₁₀ := chi_step ha 8
  have h₁₂ := chi_step ha 10
  norm_num [chi_two ha] at h₄ h₆ h₈ h₁₀ h₁₂
  constructor <;> simp [evaluate,upperFive,remainderSix,h₁₂,h₁₀,h₈,h₆,h₄,chi_two ha,chi_zero ha] <;>
    field_simp [ha.ne'] <;> ring

theorem chi_second_error {a : ℝ} (ha : 0 < a) (hy : a⁻¹ ≤ 2) :
    let y := a⁻¹
    |chiMoment a 1 - (1-y/8+y^2/128)| ≤ 200*y^3 := by
  let y := a⁻¹
  let μ := gammaMeasure a a
  let U := fun x : ℝ => evaluate (fun _ b => (Real.sqrt x)^b) upperFive
  let B := fun x : ℝ => evaluate (fun _ b => (Real.sqrt x)^b) remainderSix
  have hU := chi_polynomial ha upperFive
  have hB := chi_polynomial ha remainderSix
  have hc : Integrable (fun x : ℝ => Real.sqrt x) μ := by simpa using chi_integrable ha 1
  have eh : ∫ x, Real.sqrt x ∂μ = chiMoment a 1 := by simpa [μ] using chi_moment ha 1
  have hu : (∫ x, U x-256*Real.sqrt x ∂μ) =
      256-32*y+2*y^2+80*y^3+168*y^4-256*chiMoment a 1 := by
    rw [integral_sub hU.1 (hc.const_mul 256), integral_const_mul, eh,hU.2,(sixth_integrals ha).1]
  have l : 0 ≤ ∫ x, U x-256*Real.sqrt x ∂μ := integral_nonneg fun x => (fifth_point (Real.sqrt_nonneg x)).1
  have u : (∫ x, U x-256*Real.sqrt x ∂μ) ≤ ∫ x, 63*B x ∂μ :=
    integral_mono (hU.1.sub (hc.const_mul 256)) (hB.1.const_mul 63) fun x => (fifth_point (Real.sqrt_nonneg x)).2
  rw [hu] at l u
  rw [integral_const_mul,hB.2,(sixth_integrals ha).2] at u
  change _ ≤ 63*(15*y^3+130*y^4+120*y^5) at u
  have y₀ : 0 ≤ y := inv_nonneg.mpr ha.le
  have y₂ : y ≤ 2 := hy
  have y₄ : y^4 ≤ 2*y^3 := by nlinarith [mul_nonneg (pow_nonneg y₀ 3) (sub_nonneg.mpr y₂)]
  have y₅ : y^5 ≤ 4*y^3 := by nlinarith [mul_nonneg (pow_nonneg y₀ 4) (sub_nonneg.mpr y₂)]
  change |chiMoment a 1 - (1-y/8+y^2/128)| ≤ 200*y^3
  rw [abs_le]
  constructor <;> linarith [pow_nonneg y₀ 3,pow_nonneg y₀ 4]

end

section
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

theorem chi_loss_variance {a : ℝ} (ha : 0 < a) :
    variance (fun x => (Real.sqrt x-1)^2) (gammaMeasure a a) =
      4-4*(chiMoment a 1)^2 + a⁻¹*(1-2*chiMoment a 1) := by
  let u : Terms := [(1,0,2),(-2,0,1),(1,0,0)]
  let w : Terms := [(1,0,4),(-4,0,3),(6,0,2),(-4,0,1),(1,0,0)]
  have h₂ (t : ℝ) : evaluate (fun _ b => t^b) u = (t-1)^2 := by simp [u,evaluate]; ring
  have h₄ (t : ℝ) : evaluate (fun _ b => t^b) w = ((t-1)^2)^2 := by simp [w,evaluate]; ring
  have e₂ := (chi_polynomial ha u).2
  have e₄ := (chi_polynomial ha w).2
  simp only [h₂] at e₂
  simp only [h₄] at e₄
  letI := isProbabilityMeasure_gammaMeasure ha ha
  rw [variance_eq_sub (chi_loss_mem ha)]
  change (∫ x, ((Real.sqrt x-1)^2)^2 ∂gammaMeasure a a) - (∫ x, (Real.sqrt x-1)^2 ∂gammaMeasure a a)^2 = _
  rw [e₂,e₄]
  have hr₃ := chi_step ha 1
  have hr₄ := chi_step ha 2
  norm_num [chi_two ha] at hr₃ hr₄
  simp [w,u,evaluate,hr₃,hr₄,chi_two ha,chi_zero ha]
  field_simp [ha.ne']; ring

theorem scale_variance_error {a : ℝ} (ha : 0 < a) (hy : a⁻¹ ≤ 2) :
    let y := a⁻¹
    |variance (fun x => (Real.sqrt x-1)^2) (gammaMeasure a a) - y^2/8| ≤ 2500*y^3 := by
  let y := a⁻¹
  let c := chiMoment a 1
  let c₀ := 1-y/8+y^2/128
  let f := fun v : ℝ => 4-4*v^2+y*(1-2*v)
  have y₀ : 0 ≤ y := inv_nonneg.mpr ha.le
  have y₂ : y ≤ 2 := hy
  have hc := chi_interval ha
  change 0 ≤ c ∧ c ≤ 1 at hc
  have h₀ : 0 ≤ c₀ ∧ c₀ ≤ 1 := by
    dsimp [c₀]; constructor <;> nlinarith [sq_nonneg y,mul_nonneg y₀ (sub_nonneg.mpr y₂)]
  have he : |c-c₀| ≤ 200*y^3 := chi_second_error ha hy
  have he' : |f c-f c₀| ≤ 2400*y^3 := by
    rw [show f c-f c₀=(c-c₀)*(-(2*y+4*(c+c₀))) by dsimp [f];ring,abs_mul,abs_neg,abs_of_nonneg (by linarith : 0 ≤ 2*y+4*(c+c₀))]
    calc
      _ ≤ (200*y^3)*12 := mul_le_mul he (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  have hpoly : f c₀-y^2/8 = -(y^3/128+y^4/4096) := by dsimp [f,c₀];ring
  have y₄ : y^4 ≤ 2*y^3 := by nlinarith [mul_nonneg (pow_nonneg y₀ 3) (sub_nonneg.mpr y₂)]
  rw [chi_loss_variance ha]
  change |f c-y^2/8| ≤ 2500*y^3
  rw [show f c-y^2/8=(f c-f c₀)+(f c₀-y^2/8) by ring]
  refine (abs_add_le ..).trans ?_
  rw [hpoly,abs_neg,abs_of_nonneg (by positivity : 0 ≤ y^3/128+y^4/4096)]
  linarith [pow_nonneg y₀ 3]

theorem corrected_variance_error (n : ℕ) :
    let x := (samples n)⁻¹
    |variance loss (chain [n]) - (5/2)*x^2| ≤ 161000*x^3 := by
  let x := (samples n)⁻¹
  let y := (shape n)⁻¹
  let v := variance (fun t => (Real.sqrt t-1)^2) (gammaMeasure (shape n) (shape n))
  obtain ⟨hx,_,hy,hy₂,hyx,he⟩ := sampling_bounds n
  change 0 < x at hx
  change 0 < y at hy
  change y ≤ 4*x at hyx
  change y-2*x=x*y at he
  have h : |v-y^2/8| ≤ 2500*y^3 := scale_variance_error (shape_pos n) hy₂
  have h₃ : y^3 ≤ 64*x^3 := by calc
    _ ≤ (4*x)^3 := by gcongr
    _ = _ := by ring
  have hshift : |y^2/8 - x^2/2| ≤ 3*x^3 := by
    rw [show y^2/8-x^2/2=(y-2*x)*(y+2*x)/8 by ring,he,abs_of_nonneg (by positivity)]
    have hab := mul_le_mul hyx (show y+2*x ≤ 6*x by linarith) (by positivity : 0 ≤ y+2*x) (by positivity : 0 ≤ 4*x)
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hab)]
  rw [variance_one_round]
  change |2/(samples n)^2 + v -(5/2)*x^2| ≤ 161000*x^3
  rw [show 2/(samples n)^2=2*x^2 by simp [x,div_eq_mul_inv]]
  rw [show 2*x^2+v-5/2*x^2=(v-y^2/8)+(y^2/8-x^2/2) by ring]
  have hb := abs_add_le (v-y^2/8) (y^2/8-x^2/2)
  linarith [pow_nonneg hx.le 3]

end

section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

theorem normal_three : normalMoment 3 = 0 := by
  have h := integral_map (μ:=gaussianReal 0 1) (φ:=fun z : ℝ => -z) (f:=fun z : ℝ => z^3)
    (by fun_prop) (by fun_prop)
  rw [gaussianReal_map_neg, neg_zero] at h
  simp only [Odd.neg_pow (by decide : Odd 3), integral_neg] at h
  change normalMoment 3 = -normalMoment 3 at h
  linarith

theorem corrected_limit :
    Tendsto (fun n : ℕ => (samples n)^2 * variance loss (chain [n])) atTop (𝓝 (5/2 : ℝ)) := by
  have hm : Tendsto (fun n => samples n) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ samples n by unfold samples; linarith) tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n => (161000:ℝ)*(samples n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hm).const_mul (161000:ℝ)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hv
  rw [Real.dist_eq]
  have hp : 0 < samples n := by unfold samples; positivity
  have H := mul_le_mul_of_nonneg_left (corrected_variance_error n) (sq_nonneg (samples n))
  have eq : samples n ^2 * variance loss (chain [n])-5/2 =
      samples n ^2 * (variance loss (chain [n])-5/2*(samples n)⁻¹^2) := by field_simp
  rw [eq,abs_mul,abs_of_nonneg (sq_nonneg (samples n))]
  refine H.trans_eq ?_
  field_simp

end

end OMA.S_mo_472380

open OMA.S_mo_472380 MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_472380.main := by
  refine ⟨fun _ => inferInstance, ⟨normal_zero,normal_one,normalMoment_two,normal_three,normalMoment_four⟩,
    fun ns a b => (table_correct ns a b).2, ?_,scaled_floor,corrected_variance_error,corrected_limit,wrong_coefficient⟩
  intro ns σ
  rw [show (∫ u, scaledLoss σ u ∂chain ns) = σ^2*(∫ u, loss u ∂chain ns) from integral_const_mul _ _]
  refine ⟨by rw [expected_risk], ?_, ?_⟩
  · rw [show σ^2*(∫ u, loss u ∂chain ns)-3/2*σ^2*reciprocalSum ns =
        σ^2*((∫ u, loss u ∂chain ns)-3/2*reciprocalSum ns) by ring,abs_mul,abs_of_nonneg (sq_nonneg σ)]
    simpa only [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left (expected_risk_error ns) (sq_nonneg σ)
  · unfold scaledLoss
    rw [variance_const_mul, (exact_risk ns).2]
    ring
