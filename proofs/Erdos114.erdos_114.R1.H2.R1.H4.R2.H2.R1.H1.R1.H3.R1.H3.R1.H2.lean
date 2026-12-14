import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

noncomputable section
section ParametricCircleIntegralBackport
open MeasureTheory Metric Set Filter
open scoped Real Topology Interval NNReal
variable {𝕜 E H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℂ E] [SMulCommClass 𝕜 ℂ E]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {c : ℂ} {R : ℝ} {s : Set H} {bound : ℂ → ℝ}
section Aux
theorem aestronglyMeasurable_deriv_circleMap_smul {f : ℂ → E}
    (hf : AEStronglyMeasurable (f <| circleMap c R ·) (volume.restrict (Ι 0 (2 * π)))) :
    AEStronglyMeasurable (fun θ : ℝ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))) := by
  have : Continuous (deriv (circleMap c R) ·) := by simp only [deriv_circleMap]; fun_prop
  exact this.aestronglyMeasurable.smul hf
theorem lipschitzOnWith_deriv_circleMap_smul {α : Type*} [PseudoEMetricSpace α]
    {t : Set α} {g : α → E} {θ b : ℝ} (hg : LipschitzOnWith ‖b‖₊ g t) :
    LipschitzOnWith ‖|R| * b‖₊ (fun x ↦ deriv (circleMap c R) θ • g x) t := by
  have := (lipschitzWith_smul (deriv (circleMap c R) θ)).comp_lipschitzOnWith hg
  refine this.weaken (le_of_eq ?_)
  ext
  simp [deriv_circleMap]
theorem norm_deriv_circleMap_smul_le {v : E} {θ b : ℝ} (h : ‖v‖ ≤ b) :
    ‖deriv (circleMap c R) θ • v‖ ≤ |R| * b := by
  rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg R)
end Aux
theorem hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    {F : 𝕜 → ℂ → E} {F' : 𝕜 → ℂ → E} {x₀ : 𝕜} {s : Set 𝕜} (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun θ : ℝ ↦ F x (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))))
    (hF_int : CircleIntegrable (F x₀) c R)
    (hF'_meas : AEStronglyMeasurable (fun θ : ℝ ↦ F' x₀ (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))))
    (h_bound : ∀ z ∈ sphere c |R|, ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
    (bound_integrable : CircleIntegrable bound c R)
    (h_diff : ∀ z ∈ sphere c |R|, ∀ x ∈ s, HasDerivAt (fun x ↦ F x z) (F' x z) x) :
    CircleIntegrable (F' x₀) c R ∧
      HasDerivAt (fun x ↦ ∮ z in C(c, R), F x z) (∮ z in C(c, R), F' x₀ z) x₀ := by
  rw [circleIntegrable_iff]
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun θ ↦ |R| * bound (circleMap c R θ)) hs
    (hF_meas.mono fun _ hx ↦ aestronglyMeasurable_deriv_circleMap_smul hx)
    ((circleIntegrable_iff R).mp hF_int) (aestronglyMeasurable_deriv_circleMap_smul hF'_meas)
    (.of_forall fun θ _ x hx ↦
      norm_deriv_circleMap_smul_le (h_bound _ (circleMap_mem_sphere' c R θ) x hx))
    (bound_integrable.const_mul _)
    (.of_forall fun θ _ x hx ↦ (h_diff _ (circleMap_mem_sphere' c R θ) x hx).const_smul _)
end ParametricCircleIntegralBackport
theorem Multiset.coe_toFinset {α : Type*} [DecidableEq α] (s : Multiset α) :
    (s.toFinset : Set α) = {a | a ∈ s} := by
  ext; simp
theorem Polynomial.natDegree_add_one {R : Type*} [Semiring R] {p : Polynomial R} :
    (p + 1).natDegree = p.natDegree := by
  rw [← Polynomial.C_1, Polynomial.natDegree_add_C]
section SqGeomBackport
open Filter
theorem hasSum_sq_mul_geometric_of_norm_lt_one {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ ↦ (n:ℝ) ^ 2 * r ^ n) (r * (1 + r) / (1 - r) ^ 3) := by
  have hs : Summable (fun n : ℕ ↦ (n:ℝ) ^ 2 * r ^ n) := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h0 := hasSum_geometric_of_norm_lt_one hr
  have hr1 : r < 1 := (le_abs_self r).trans_lt (by simpa [Real.norm_eq_abs] using hr)
  have hne : (1 - r) ≠ 0 := by linarith
  set S := ∑' n : ℕ, (n:ℝ)^2 * r^n
  have hS := hs.hasSum
  have hshift : HasSum (fun n : ℕ ↦ ((n:ℝ)+1)^2 * r^(n+1)) S := by
    have := (hasSum_nat_add_iff' 1).mpr hS
    simpa using this
  have hcomb : HasSum (fun n : ℕ ↦ ((n:ℝ)+1)^2 * r^(n+1)) (r * (S + 2 * (r / (1-r)^2) + (1-r)⁻¹)) := by
    have := ((hS.add (h1.mul_left 2)).add h0).mul_left r
    convert this using 1
    all_goals try with_reducible_and_instances rfl
    funext n; ring
  have heq := hshift.unique hcomb
  have hS' : S = r*(1+r)/(1-r)^3 := by
    rw [eq_div_iff (pow_ne_zero 3 hne)]
    have e2 : r * (S + 2 * (r / (1-r)^2) + (1-r)⁻¹) * (1-r)^2 = r * S * (1-r)^2 + 2*r^2 + r*(1-r) := by
      field_simp
    have : S * (1-r)^2 = r * S * (1-r)^2 + 2*r^2 + r*(1-r) := by rw [← e2, ← heq]
    linear_combination this
  rw [← hS']; exact hS
end SqGeomBackport
section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
def realBetaIntegral (s t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ (t - 1)
theorem beta_kernel_ofReal (s t x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ ((t : ℂ) - 1) =
      ((x ^ (s - 1) * (1 - x) ^ (t - 1) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx.1,
    ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2), Complex.ofReal_mul]
theorem realBetaIntegral_convergent (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    IntervalIntegrable (fun x : ℝ => x ^ (s - 1) * (1 - x) ^ (t - 1)) volume 0 1 := by
  have H := Complex.betaIntegral_convergent (u := (s : ℂ)) (v := (t : ℂ)) hs ht
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  apply H.1.re.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [beta_kernel_ofReal s t x ⟨hx.1.le, hx.2⟩]
  rfl
theorem realBetaIntegral_complex (s t : ℝ) :
    Complex.betaIntegral (s : ℂ) (t : ℂ) = (realBetaIntegral s t : ℂ) := by
  rw [realBetaIntegral, ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  exact intervalIntegral.integral_congr fun x hx =>
    beta_kernel_ofReal s t x (by simpa only [uIcc_of_le zero_le_one] using hx)
theorem realBetaIntegral_eq_gamma (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    realBetaIntegral s t = Real.Gamma s * Real.Gamma t / Real.Gamma (s + t) := by
  apply Complex.ofReal_injective
  rw [← realBetaIntegral_complex, Complex.betaIntegral_eq_Gamma_mul_div _ _ hs ht]
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.Gamma_ofReal]
theorem realBetaIntegral_pos (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    0 < realBetaIntegral s t := by
  rw [realBetaIntegral_eq_gamma s t hs ht]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hs) (Real.Gamma_pos_of_pos ht))
    (Real.Gamma_pos_of_pos (add_pos hs ht))
theorem choose_shift_eq_pochhammer (a : ℝ) (k : ℕ) :
    Ring.choose (a + k - 1) k = (ascPochhammer ℝ k).eval a / (k.factorial : ℝ) := by
  rw [← Ring.multichoose_eq]
  apply (eq_div_iff (by positivity : (k.factorial : ℝ) ≠ 0)).mpr
  have H := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a k
  simpa only [nsmul_eq_mul, ascPochhammer_smeval_cast, ascPochhammer_smeval_eq_eval, mul_comm] using H
theorem hasSum_pochhammer_rpow (a u : ℝ) (hu : |u| < 1) :
    HasSum (fun k : ℕ => (ascPochhammer ℝ k).eval a / (k.factorial : ℝ) * u ^ k)
      (1 / (1 - u) ^ a) := by
  have H := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum
    (show u ∈ Metric.eball (0 : ℝ) 1 from by simpa [enorm_eq_nnnorm] using! hu)
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    choose_shift_eq_pochhammer, zero_add] using H
end EHP
end
section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
def pochhammerCoefficient (a : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a / (k.factorial : ℝ)
theorem pochhammerCoefficient_pos (a : ℝ) (ha : 0 < a) (k : ℕ) :
    0 < pochhammerCoefficient a k :=
  div_pos (ascPochhammer_pos k a ha) (by positivity)
end EHP
end
section
open MvPolynomial
open scoped BigOperators
namespace EHP
theorem mvPolynomial_curve_hasDerivAt {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (f : ℂ → σ → ℂ) (f' : σ → ℂ) (z : ℂ)
    (hf : ∀ i, HasDerivAt (fun t => f t i) (f' i) z) :
    HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
      using hasDerivAt_const z a
  | add P Q hP hQ =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    change HasDerivAt (fun t => MvPolynomial.eval (f t) Q)
      (∑ i, MvPolynomial.eval (f z) (pderiv i Q) * f' i) z at hQ
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using! HasDerivAt.add hP hQ
  | mul_X P j hP =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    have hterm (i : σ) : MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i =
        MvPolynomial.eval (f z) (pderiv i P) * f' i * f z j +
          if i = j then MvPolynomial.eval (f z) P * f' j else 0 := by
      by_cases hij : i = j
      · subst i
        simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_self, map_one,
          mul_one, ite_true, eq_self]
        ring
      · simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_of_ne (Ne.symm hij),
          map_zero, mul_zero, add_zero, if_neg hij]
        ring
    have hsum : (∑ i, MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i) =
        (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) * f z j +
          MvPolynomial.eval (f z) P * f' j := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    simpa only [map_mul, eval_X, hsum] using! HasDerivAt.mul hP (hf j)
def bivariateEval (P : MvPolynomial (Fin 2) ℂ) (t y : ℂ) : ℂ :=
  MvPolynomial.eval ![t, y] P
theorem bivariateEval_hasDerivAt (P : MvPolynomial (Fin 2) ℂ)
    (t y : ℂ → ℂ) (t' y' z : ℂ)
    (ht : HasDerivAt t t' z) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun w => bivariateEval P (t w) (y w))
      (bivariateEval (pderiv 0 P) (t z) (y z) * t' +
        bivariateEval (pderiv 1 P) (t z) (y z) * y') z := by
  have H := mvPolynomial_curve_hasDerivAt P (fun w => ![t w, y w]) ![t', y'] z
    (fun i => by fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bivariateEval] using H
theorem bivariateEval_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : MvPolynomial (Fin 2) ℂ) (t y : E → ℂ) (z : E)
    (ht : AnalyticAt ℂ t z) (hy : AnalyticAt ℂ y z) :
    AnalyticAt ℂ (fun w => bivariateEval P (t w) (y w)) z := by
  apply AnalyticAt.aeval_mvPolynomial
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption
theorem bivariateEval_continuous (P : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun x : ℂ × ℂ => bivariateEval P x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (bivariateEval_analyticAt P Prod.fst Prod.snd x
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x)
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x)).continuousAt
end EHP
end
section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)
def model (n : ℕ) : ℂ[X] := X ^ n - 1
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v
end EHP
end
section
open Polynomial
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}
end EHP
end
section
open Polynomial
open scoped MeasureTheory
namespace EHP
theorem lemniscate_comp_affine (p : ℂ[X]) (u a : ℂ) :
    lemniscate (p.comp (C u * X + C a)) =
      (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
  ext z
  simp [lemniscate, Polynomial.eval_comp]
theorem length_comp_affine (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
    length (p.comp (C u * X + C a)) = length p := by
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hi : Isometry (fun z : ℂ => u * z + a) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm]
    calc
      ‖u * z + a - (u * w + a)‖ = ‖u * (z - w)‖ := by congr 1; ring
      _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
  have hs : Function.Surjective (fun z : ℂ => u * z + a) := by
    intro w
    refine ⟨(w - a) / u, ?_⟩
    field_simp
    ring
  unfold length
  rw [lemniscate_comp_affine, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]
theorem lemniscate_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    lemniscate (C v * p) = lemniscate p := by
  ext z
  simp [lemniscate, hv]
theorem length_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    length (C v * p) = length p := by
  unfold length
  rw [lemniscate_mul_unit p hv]
theorem length_extremalPolynomial (n : ℕ) (hn : 0 < n) (z₀ v : ℂ)
    (hv : ‖v‖ = 1) :
    length (extremalPolynomial n z₀ v) = length (model n) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v hn
  have hun : ‖u‖ ^ n = 1 := by
    rw [← norm_pow, hu, hv]
  have hu₁ : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp hun
  have hpoly : (extremalPolynomial n z₀ v).comp (C u * X + C z₀) =
      C v * model n := by
    simp only [extremalPolynomial, sub_comp, pow_comp, X_comp, C_comp,
      add_sub_cancel_right, mul_pow, ← map_pow, hu, model]
    ring
  calc
    length (extremalPolynomial n z₀ v) =
        length ((extremalPolynomial n z₀ v).comp (C u * X + C z₀)) :=
      (length_comp_affine _ hu₁ _).symm
    _ = length (C v * model n) := by rw [hpoly]
    _ = length (model n) := length_mul_unit _ hv
end EHP
end
section
open Polynomial
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def normalizedDerivative (p : ℂ[X]) : ℂ[X] :=
  C (p.natDegree : ℂ)⁻¹ * p.derivative
theorem normalizedDerivative_monic (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).Monic := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]
theorem normalizedDerivative_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).natDegree = p.natDegree - 1 := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normalizedDerivative, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + Polynomial.ofFn n a
theorem monicFromCoefficients_monic (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem monicFromCoefficients_natDegree (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).natDegree = n := by
  rw [monicFromCoefficients, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem monicFromCoefficients_coeff_low (n : ℕ) (a : Fin n → ℂ) (j : Fin n) :
    (monicFromCoefficients n a).coeff j = a j := by
  simp [monicFromCoefficients, coeff_X_pow, j.isLt.ne, Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt]
theorem monicFromCoefficients_coeff_high (n : ℕ) (a : Fin n → ℂ) (j : ℕ)
    (hj : n ≤ j) :
    (monicFromCoefficients n a).coeff j = if j = n then 1 else 0 := by
  simp [monicFromCoefficients, Polynomial.ofFn_coeff_eq_zero_of_ge a hj, coeff_X_pow]
theorem monicFromCoefficients_centered (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) :
    IsCentered (monicFromCoefficients n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
  rw [IsCentered, monicFromCoefficients_natDegree]
  exact congrArg (fun z : ℂ => z = 0)
    (monicFromCoefficients_coeff_low n a ⟨n - 1, by omega⟩) |>.to_iff
theorem monicFromCoefficients_toFn (p : ℂ[X]) (hp : p.Monic) :
    monicFromCoefficients p.natDegree (Polynomial.toFn p.natDegree p) = p := by
  ext j
  by_cases hj : j < p.natDegree
  · rw [monicFromCoefficients_coeff_low _ _ ⟨j, hj⟩]
    rfl
  · rw [monicFromCoefficients_coeff_high _ _ j (by omega)]
    by_cases h : j = p.natDegree
    · subst j
      simp [hp.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [h]
end EHP
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
theorem monic_sub_C_of_positive_degree (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w : ℂ) : (p - C w).Monic :=
  hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
end EHP
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
theorem norm_le_of_monic_eval_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (C₀ R : ℝ) (hC : 0 ≤ C₀) (hR : 0 ≤ R)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ R) :
    ‖z‖ ≤ C₀ + R + 1 := by
  let q := p - C (p.eval z)
  let B : ℝ≥0 := ⟨C₀ + R, by positivity⟩
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp hn _
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hcoeff (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff j‖ ≤ C₀ + R
    have H := hc j (by simpa only [hd] using hj)
    dsimp [q]
    rw [coeff_sub, coeff_C]
    split_ifs with hj0
    · exact (norm_sub_le _ _).trans (add_le_add H hz)
    · simpa only [sub_zero] using H.trans (by linarith)
  have hcb : q.cauchyBound ≤ B + 1 := by
    simp only [cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (Finset.sup_le (fun j hj => hcoeff j (Finset.mem_range.mp hj))) le_rfl
  have hzroot : q.IsRoot z := by simp [q, IsRoot]
  have H := (hzroot.norm_lt_cauchyBound hq.ne_zero).le.trans hcb
  exact_mod_cast H
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
def homogenizedPolynomial (p : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  ∑ j ∈ p.support, MvPolynomial.C (p.coeff j) *
    MvPolynomial.X 0 ^ (p.natDegree - j) * MvPolynomial.X 1 ^ j
theorem homogenizedPolynomial_eval (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y = (p.scaleRoots t).eval y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    scaleRoots, eval_finsetSum, eval_monomial]
theorem homogenizedPolynomial_eval_zero (p : ℂ[X]) (hp : p.Monic) (y : ℂ) :
    bivariateEval (homogenizedPolynomial p) 0 y = y ^ p.natDegree := by
  rw [homogenizedPolynomial_eval, scaleRoots_zero, hp.leadingCoeff, one_smul, eval_pow, eval_X]
theorem homogenizedPolynomial_partial_y (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y =
      (p.scaleRoots t).derivative.eval y := by
  have H := bivariateEval_hasDerivAt (homogenizedPolynomial p)
    (fun _ => t) (fun z => z) 0 1 y (hasDerivAt_const y t) (hasDerivAt_id y)
  simp only [homogenizedPolynomial_eval, mul_zero, mul_one, zero_add] at H
  exact H.unique ((p.scaleRoots t).hasDerivAt y)
theorem homogenizedPolynomial_eval_nonzero (p : ℂ[X]) (t y : ℂ) (ht : t ≠ 0) :
    bivariateEval (homogenizedPolynomial p) t y = t ^ p.natDegree * p.eval (y / t) := by
  rw [homogenizedPolynomial_eval]
  have he : t * (y / t) = y := by field_simp
  conv_lhs => rw [← he, scaleRoots_eval_mul]
theorem scaleRoots_derivative_eval_mul (p : ℂ[X]) (t y : ℂ) :
    (p.scaleRoots t).derivative.eval (t * y) * t =
      t ^ p.natDegree * p.derivative.eval y := by
  have H₁ := ((p.scaleRoots t).hasDerivAt (t * y)).comp y ((hasDerivAt_id y).const_mul t)
  have H₂ := (p.hasDerivAt y).const_mul (t ^ p.natDegree)
  simp only [mul_one, Function.comp_def] at H₁
  have he : (fun y => (p.scaleRoots t).eval (t * y)) =
      (fun y => t ^ p.natDegree * p.eval y) := funext (fun y => scaleRoots_eval_mul p y t)
  rw [he] at H₁
  exact H₁.unique H₂
theorem homogenizedPolynomial_partial_ne_zero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (t y : ℂ) (ht : ‖t‖ < 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y ≠ 0 := by
  rw [homogenizedPolynomial_partial_y]
  by_cases ht0 : t = 0
  · subst t
    rw [homogenizedPolynomial_eval_zero p hp] at hy
    have hy0 : y ≠ 0 := by intro he; rw [he, zero_pow hn.ne'] at hy; exact zero_ne_one hy
    rw [scaleRoots_zero, hp.leadingCoeff, one_smul, derivative_X_pow, eval_mul,
      eval_C, eval_pow, eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hy0)
  · intro hzero
    have he : t * (y / t) = y := by field_simp
    have H := scaleRoots_derivative_eval_mul p t (y / t)
    rw [he, hzero, zero_mul] at H
    have hd : p.derivative.eval (y / t) = 0 :=
      (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ ht0)
    have hv := hcv (y / t) hd
    rw [homogenizedPolynomial_eval_nonzero p t y ht0] at hy
    have hnorm := congrArg norm hy
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hpow : ‖t‖ ^ p.natDegree < 1 := pow_lt_one₀ (norm_nonneg t) ht hn.ne'
    have Hle := mul_le_mul_of_nonneg_left hv (pow_nonneg (norm_nonneg t) p.natDegree)
    rw [mul_one, hnorm] at Hle
    exact (not_lt_of_ge Hle) hpow
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
theorem homogenized_root_norm_le (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (t y : ℂ) (ht : ‖t‖ ≤ 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    ‖y‖ ≤ ‖Polynomial.toFn p.natDegree p‖ + 2 := by
  have H := norm_le_of_monic_eval_le (p.scaleRoots t) ((monic_scaleRoots_iff t).mpr hp)
    (by simpa only [natDegree_scaleRoots] using hn)
    ‖Polynomial.toFn p.natDegree p‖ 1 (norm_nonneg _) zero_le_one
    (fun j hj => ?_) y (by rw [← homogenizedPolynomial_eval, hy, norm_one])
  · linarith
  · rw [coeff_scaleRoots, norm_mul, norm_pow]
    apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg t) ht)).trans
    exact norm_le_pi_norm (Polynomial.toFn p.natDegree p)
      ⟨j, by simpa only [natDegree_scaleRoots] using hj⟩
theorem homogenized_implicit_bounds (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t y : ℂ, ‖t‖ ≤ R →
      bivariateEval (homogenizedPolynomial p) t y = 1 →
      ‖y‖ ≤ B ∧
      ‖(bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y)⁻¹‖ ≤ B := by
  let S : Set (ℂ × ℂ) := {x | ‖x.1‖ ≤ R ∧ bivariateEval (homogenizedPolynomial p) x.1 x.2 = 1}
  let C₀ : ℝ := ‖Polynomial.toFn p.natDegree p‖ + 2
  have hSclosed : IsClosed S :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_eq (bivariateEval_continuous (homogenizedPolynomial p)) continuous_const)
  have hS : IsCompact S :=
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) C₀)).of_isClosed_subset
      hSclosed (by
        intro x hx
        exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hx.1,
          by simpa only [mem_closedBall, dist_zero_right, C₀] using
            homogenized_root_norm_le p hp hn x.1 x.2 (hx.1.trans hR1.le) hx.2⟩)
  have hne (x : ℂ × ℂ) (hx : x ∈ S) :
      bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2 ≠ 0 :=
    homogenizedPolynomial_partial_ne_zero p hp hn hcv x.1 x.2 (hx.1.trans_lt hR1) hx.2
  have hc : ContinuousOn (fun x : ℂ × ℂ =>
      (bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2)⁻¹) S :=
    (bivariateEval_continuous _).continuousOn.inv₀ hne
  obtain ⟨B, hB, hbound⟩ := (hS.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  refine ⟨max C₀ B, hB.le.trans (le_max_right _ _), ?_⟩
  intro t y ht hy
  refine ⟨(homogenized_root_norm_le p hp hn t y (ht.trans hR1.le) hy).trans
    (le_max_left _ _), ?_⟩
  exact (hbound _ ⟨(t, y), ⟨ht, hy⟩, rfl⟩).trans (le_max_right _ _)
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem exists_entire_picard_iterates (V : E → E) (hV : Differentiable ℂ V) (a : E) :
    ∃ F : ℕ → ℂ → E,
      (∀ z, F 0 z = a) ∧
      (∀ k, F k 0 = a) ∧
      (∀ k, Differentiable ℂ (F k)) ∧
      (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
  let A := {f : ℂ → E // Differentiable ℂ f}
  have hex (f : A) : ∃ g : ℂ → E, g 0 = a ∧ ∀ z, HasDerivAt g (V (f.val z)) z := by
    obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
    exact ⟨g, hg0, fun z => hg z (Set.mem_univ z)⟩
  choose g hg0 hg using hex
  let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
  let initial : A := ⟨fun _ => a, differentiable_const a⟩
  let F (k : ℕ) : A := next^[k] initial
  have hnext (k : ℕ) : F (k + 1) = next (F k) := Function.iterate_succ_apply' next k initial
  refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change (F (k + 1)).val 0 = a
      rw [hnext]
      exact hg0 (F k)
  · intro k z
    change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
    rw [hnext]
    exact hg (F k) z
theorem picard_iterates_range (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M) :
    ∀ k z, ‖z‖ ≤ r → ‖F k z - a‖ ≤ R := by
  intro k
  induction k with
  | zero => simp [hinit, hR]
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv k w).hasDerivWithinAt)
      (fun w hw => hbound (F k w) (ih w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    rw [hzero, sub_zero] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans hsize)
theorem picard_iterates_difference (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∀ k z, ‖z‖ ≤ r → ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
  have hrange := picard_iterates_range V a F hinit hzero hderiv r R M hr hR hM hsize hbound
  intro k
  induction k with
  | zero =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv 0 w).hasDerivWithinAt)
      (fun w hw => hbound (F 0 w) (hrange 0 w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [hzero, sub_zero] at H
    simpa only [hinit, pow_zero, mul_one] using
      H.trans (mul_le_mul_of_nonneg_left hz hM)
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
        ((hderiv (k + 1) w).sub (hderiv k w)).hasDerivWithinAt)
      (fun w hw => (hlip (F (k + 1) w) (F k w)
        (hrange (k + 1) w (by simpa using hw)) (hrange k w (by simpa using hw))).trans
        (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [Pi.sub_apply, hzero, sub_self, sub_zero] at H
    calc
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * ‖z‖ := H
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * r :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = (M * r) * (L * r) ^ (k + 1) := by ring
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem uniform_limit_of_geometric_differences (F : ℕ → ℂ → E) (a : E)
    (hinit : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ k z, z ∈ s → ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
    ∃ f : ℂ → E, TendstoUniformlyOn F f atTop s := by
  have hsum : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have HU := tendstoUniformlyOn_tsum_nat hsum hbound
  have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
    tendsto_const_nhds.tendstoUniformlyOn_const s
  have H := HC.add HU
  refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  funext k z
  simp only [Pi.add_apply]
  rw [Finset.sum_range_sub (fun i => F i z), hinit]
  abel
theorem exists_holomorphic_ode_of_bounds (V : E → E) (hV : Differentiable ℂ V) (a : E)
    (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R) (hcontract : L * r < 1)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
  obtain ⟨F, hinit, hzero, hhol, hderiv⟩ := exists_entire_picard_iterates V hV a
  have hdiff := picard_iterates_difference V a F hinit hzero hderiv r R M L
    hr.le hR hM hL hsize hbound hlip
  obtain ⟨f, HU⟩ := uniform_limit_of_geometric_differences F a hinit (closedBall (0 : ℂ) r)
    (M * r) (L * r) (mul_nonneg hL hr.le) hcontract
    (fun k z hz => hdiff k z (by simpa using hz))
  have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hhol' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
    Eventually.of_forall (fun k => (hhol k).differentiableOn)
  have hfhol := HL.differentiableOn hhol' isOpen_ball
  refine ⟨f, ?_, ?_, ?_⟩
  · have H := HU.tendsto_at (mem_closedBall_self hr.le)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
  · intro z hz
    have HD := (HL.deriv hhol' isOpen_ball).tendsto_at hz
    have HD' := HD.comp (tendsto_add_atTop_nat 1)
    have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
    have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
      funext (fun k => (hderiv k z).deriv)
    change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
    rw [he] at HD'
    have hvalue : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
    rw [← hvalue]
    exact (hfhol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  · intro z hz
    have H := (HU.tendsto_at hz).sub_const a |>.norm
    apply le_of_tendsto H
    exact Eventually.of_forall (fun k =>
      picard_iterates_range V a F hinit hzero hderiv r R M hr.le hR hM hsize hbound
        k z (by simpa using hz))
theorem exists_holomorphic_ode (V : E → E) (hV : AnalyticOnNhd ℂ V Set.univ) (a : E) :
    ∃ r > (0 : ℝ), ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨L, s, hs, hLs⟩ := (hV a (Set.mem_univ a)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
  let R := R₀ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hsubset : closedBall a R ⊆ s := by
    apply Set.Subset.trans _ hRs
    exact closedBall_subset_ball (by dsimp [R]; linarith)
  have hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R →
      ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    simpa only [dist_eq_norm] using hLs.dist_le_mul x
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hy))
  let M : ℝ := L * R + ‖V a‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M := by
    intro x hx
    calc
      ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
        add_le_add (hlip x a hx (by simpa using hR.le)) le_rfl
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
  let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ R := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (M + 1) ≤ R at H
    nlinarith
  have hcontract : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
  obtain ⟨f, hf0, hf, _⟩ := exists_holomorphic_ode_of_bounds V hd a r R M L hr hR.le hM
    L.coe_nonneg hsize hcontract hbound hlip
  exact ⟨r, hr, f, hf0, hf⟩
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem holomorphic_ode_unique_on_closedBall (V : ℂ → E → E) (f g : ℂ → E)
    (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hsmall : L * r < 1)
    (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
    (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
    (hfg : f 0 = g 0)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
    Set.EqOn f g (closedBall (0 : ℂ) r) := by
  have hcontf : ContinuousOn f (closedBall (0 : ℂ) r) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (closedBall (0 : ℂ) r) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
    (hcontf.sub hcontg).norm
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hcont
  have hnormc : ‖c‖ ≤ r := by simpa using hc
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
    (fun z hz => (hbound z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
    (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
  simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
  have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
    calc
      _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
      _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left hnormc (by positivity)
      _ = _ := by ring
  have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
  intro z hzr
  have Hlast := hmax hzr
  change ‖f z - g z‖ ≤ ‖f c - g c‖ at Hlast
  rw [hz] at Hlast
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Hlast (norm_nonneg _)))
theorem holomorphic_ode_eventually_unique (V : E → E) (a : E)
    (hV : AnalyticAt ℂ V a) (f g : ℂ → E)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  obtain ⟨L, U, hU, hLip⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
  have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ U :=
    hf.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (f 0)
      rw [hf0]
      exact hU)
  have hgr : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ U :=
    hg.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (g 0)
      rw [hg0]
      exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
  let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
      (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
    hball z (closedBall_subset_ball hre hz)
  have H := holomorphic_ode_unique_on_closedBall (fun _ => V) f g r L hr.le
    L.coe_nonneg hsmall (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
    (hf0.trans hg0.symm) (fun z hz => by
      simpa only [dist_eq_norm] using hLip.dist_le_mul (f z) (hb z hz).2.1
        (g z) (hb z hz).2.2)
  exact Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) hr) H
theorem holomorphic_ode_unique (V : E → E) (a : E) (hV : AnalyticAt ℂ V a)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : Set.EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  apply hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc h0
  exact holomorphic_ode_eventually_unique V a hV f g
    (Filter.mem_of_superset (hU.mem_nhds h0) hf)
    (Filter.mem_of_superset (hU.mem_nhds h0) hg) hf0 hg0
end EHP
end
section
open Metric
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
theorem exists_uniform_holomorphic_ode_radius_with_bounds (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) r, ‖f z - a‖ ≤ M * ‖z‖) := by
  have hK := isCompact_closedBall (0 : E) (B + 1)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (hV.continuousOn.mono (Set.subset_univ _))
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (Set.subset_univ _))
  let M : ℝ := max M₀ 0
  let L : ℝ := max L₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  let r : ℝ := min (1 / (M + 1)) (1 / (2 * (L + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
      (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (M + 1) ≤ 1 at H
    nlinarith
  have hcontract : L * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
      (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (2 * (L + 1)) ≤ 1 at H
    nlinarith
  refine ⟨r, hr, M, hM, fun a ha => ?_⟩
  have hsub (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
    simp only [mem_closedBall, dist_zero_right]
    calc
      ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + B := add_le_add hx ha
      _ = B + 1 := by ring
  have hbound (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
    (hM₀ x (hsub x hx)).trans (le_max_left _ _)
  have hlip (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
    exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hV z (Set.mem_univ _)).differentiableAt)
      (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (hsub y hy) (hsub x hx)
  obtain ⟨f, hf0, hf, hfb⟩ := exists_holomorphic_ode_of_bounds V
    (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
    hsize hcontract hbound hlip
  refine ⟨f, hf0, hf, hfb, ?_⟩
  intro z hz
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => hbound (f t) (hfb t (ball_subset_closedBall ht)))
    (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
  simpa only [hf0, sub_zero] using H
theorem exists_uniform_holomorphic_ode_radius (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨r, hr, _, _, H⟩ := exists_uniform_holomorphic_ode_radius_with_bounds V hV B hB
  refine ⟨r, hr, fun a ha => ?_⟩
  obtain ⟨f, h0, hf, _, _⟩ := H a ha
  exact ⟨f, h0, hf⟩
end EHP
end
section
open Metric Filter Set
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem holomorphic_ode_unique_at (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (c : ℂ) (hc : c ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hfg : f c = g c) : EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
    have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
      have H : Continuous (fun z : ℂ => c + z) := by fun_prop
      simpa only [add_zero] using H.tendsto 0
    exact ht.eventually (hU.mem_nhds hc)
  have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have H := holomorphic_ode_eventually_unique V (f c) (hV (f c) (mem_univ _))
    (fun t => f (c + t)) (fun t => g (c + t)) hf' hg'
    (by simp) (by simpa using hfg.symm)
  have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => z - c) := by fun_prop
    simpa only [sub_self] using H.tendsto c
  have H' : f =ᶠ[𝓝 c] g := by
    filter_upwards [H.comp_tendsto ht] with z hz
    change f (c + (z - c)) = g (c + (z - c)) at hz
    have he : c + (z - c) = z := by ring
    simpa only [he] using hz
  exact hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc hc H'
theorem glue_holomorphic_ode {ι : Type*} (V : E → E)
    (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι → ℂ → E)
    (hf : ∀ i z, z ∈ U i → HasDerivAt (f i) (V (f i z)) z)
    (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z) :
    ∃ g : ℂ → E, (∀ i, EqOn g (f i) (U i)) ∧
      ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
  classical
  let g : ℂ → E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
  have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
    have H : ∃ j, z ∈ U j := ⟨i, hz⟩
    dsimp [g]
    rw [dif_pos H]
    exact hcompat H.choose i z H.choose_spec hz
  refine ⟨g, heq, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have H : g =ᶠ[𝓝 z] f i := Filter.mem_of_superset ((hU i).mem_nhds hi) (heq i)
  rw [heq i z hi]
  exact (hf i z hi).congr_of_eventuallyEq H
theorem extend_holomorphic_ode_ball (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f : ℂ → E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
    (hbound : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hex : ∀ a : E, ‖a‖ ≤ B → ∃ g : ℂ → E, g 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
    ∃ g : ℂ → E, EqOn g f (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
  classical
  choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (hbound c c.property)
  let H : ball (0 : ℂ) r → ℂ → E := fun c z => G c (z - c)
  have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
      HasDerivAt (H c) (V (H c z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
    simpa only [H, one_smul, Function.comp_apply] using!
      (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
  have hcenter (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
  have hlocal (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
    holomorphic_ode_unique_at V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
      ⟨mem_ball_self hδ, c.property⟩
      (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (hcenter c)
  have hcompat (c d : ball (0 : ℂ) r) (z : ℂ)
      (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
    let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
    have hdist : dist (c : ℂ) (d : ℂ) < 2 * δ := by
      have := dist_triangle (c : ℂ) z (d : ℂ)
      rw [dist_comm (c : ℂ) z] at this
      simp only [mem_ball] at hc hd
      linarith
    have hmc : m ∈ ball (c : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmd : m ∈ ball (d : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmr : m ∈ ball (0 : ℂ) r := (convex_ball (0 : ℂ) r).midpoint_mem c.property d.property
    have he := holomorphic_ode_unique_at V hV (H c) (H d) _
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
      (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
      ((hlocal c ⟨hmc, hmr⟩).trans (hlocal d ⟨hmd, hmr⟩).symm)
    exact he ⟨hc, hd⟩
  obtain ⟨g, heq, hg⟩ := glue_holomorphic_ode V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
    (fun _ => isOpen_ball) H hH hcompat
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (hcenter ⟨z, hz⟩)
  · intro z hz
    apply hg z
    obtain ⟨c, hc, hcz⟩ := exists_dist_lt_lt (x := (0 : ℂ)) (z := z) hr hδ (by
      simpa only [mem_ball, dist_comm, add_comm] using hz)
    exact mem_iUnion.mpr ⟨⟨c, by simpa only [mem_ball, dist_comm] using hc⟩,
      by simpa only [mem_ball, dist_comm] using hcz⟩
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
theorem exists_holomorphic_ode_on_ball_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
  obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := exists_holomorphic_ode V hV a
  have hab : ‖a‖ ≤ B := by
    have H := hbound (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
      (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
      (mem_ball_self (lt_min hr₀ hR))
    simpa only [hf₀0] using H
  obtain ⟨δ, hδ, hex⟩ := exists_uniform_holomorphic_ode_radius V hV B
    ((norm_nonneg a).trans hab)
  have H (k : ℕ) : ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) (min (((k : ℝ) + 1) * δ) R), HasDerivAt f (V (f z)) z := by
    induction k with
    | zero =>
      obtain ⟨f, hf0, hf⟩ := hex a hab
      refine ⟨f, hf0, fun z hz => hf z ?_⟩
      apply ball_subset_ball (min_le_left δ R)
      simpa only [Nat.cast_zero, zero_add, one_mul] using hz
    | succ k ih =>
      obtain ⟨f, hf0, hf⟩ := ih
      let r : ℝ := min (((k : ℝ) + 1) * δ) R
      have hr : 0 < r := lt_min (mul_pos (by positivity) hδ) hR
      obtain ⟨g, hgf, hg⟩ := extend_holomorphic_ode_ball V hV f r δ B hr hδ hf
        (hbound r hr (min_le_right _ _) f hf0 hf) hex
      refine ⟨g, (hgf (mem_ball_self hr)).trans hf0, fun z hz => hg z ?_⟩
      apply ball_subset_ball (show min (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R ≤ r + δ from ?_) hz
      dsimp [r]
      by_cases hk : ((k : ℝ) + 1) * δ ≤ R
      · rw [min_eq_left hk]
        have H := min_le_left (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R
        push_cast at H ⊢
        nlinarith
      · rw [min_eq_right (le_of_not_ge hk)]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
  obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
  have hkR : R ≤ ((k : ℝ) + 1) * δ := by
    have H := (div_lt_iff₀ hδ).mp hk
    nlinarith
  simpa only [min_eq_right hkR] using H k
theorem exists_holomorphic_ode_on_unitDisk_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ,
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (V (f z)) z := by
  classical
  have hex (R : {r : ℝ // 0 < r ∧ r < 1}) :
      ∃ f : ℂ → E, f 0 = a ∧
        ∀ z ∈ ball (0 : ℂ) R.val, HasDerivAt f (V (f z)) z := by
    obtain ⟨B, hB⟩ := hbound R R.property.1 R.property.2
    exact exists_holomorphic_ode_on_ball_of_bound V hV a R B R.property.1 hB
  choose F hF0 hF using hex
  have hcompat (R S : {r : ℝ // 0 < r ∧ r < 1}) (z : ℂ)
      (hRz : z ∈ ball (0 : ℂ) R.val) (hSz : z ∈ ball (0 : ℂ) S.val) : F R z = F S z := by
    have hmin : 0 < min R.val S.val := lt_min R.property.1 S.property.1
    have heq := holomorphic_ode_unique V a (hV a (mem_univ _)) (F R) (F S)
      (ball (0 : ℂ) (min R.val S.val)) isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self hmin)
      (fun w hw => hF R w (ball_subset_ball (min_le_left _ _) hw))
      (fun w hw => hF S w (ball_subset_ball (min_le_right _ _) hw)) (hF0 R) (hF0 S)
    exact heq (by simpa only [mem_ball, lt_min_iff] using And.intro hRz hSz)
  obtain ⟨f, heq, hf⟩ := glue_holomorphic_ode V
    (fun R : {r : ℝ // 0 < r ∧ r < 1} => ball (0 : ℂ) R.val) (fun _ => isOpen_ball)
    F hF hcompat
  refine ⟨f, ?_, ?_⟩
  · let R : {r : ℝ // 0 < r ∧ r < 1} := ⟨1 / 2, by norm_num⟩
    exact (heq R (mem_ball_self R.property.1)).trans (hF0 R)
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    let R : {r : ℝ // 0 < r ∧ r < 1} :=
      ⟨(‖z‖ + 1) / 2, by constructor <;> linarith [norm_nonneg z]⟩
    exact hf z (mem_iUnion.mpr ⟨R, by simp only [mem_ball, dist_zero_right, R]; linarith⟩)
end EHP
end
section
namespace EHP
theorem holomorphic_linear_ode_zero (A f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hA : AnalyticAt ℂ A 0)
    (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
    ∀ z ∈ U, f z = 0 := by
  let V : ℂ × ℂ → ℂ × ℂ := fun x => (1, A x.1 * x.2)
  have hV : AnalyticAt ℂ V (0, 0) := by
    have hAfst : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
      hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
    exact analyticAt_const.prod (hAfst.mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
  have H := holomorphic_ode_unique V (0, 0) hV
    (fun z : ℂ => (z, f z)) (fun z : ℂ => (z, 0)) U hU hUc h0
    (fun z hz => (hasDerivAt_id z).prodMk (hf z hz))
    (fun z _ => by simpa only [V, mul_zero] using!
      (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
    (by simp only [hf0]) rfl
  intro z hz
  exact congrArg Prod.snd (H hz)
end EHP
end
section
open MvPolynomial Metric Set
open scoped Topology
namespace EHP
def implicitPolynomialVectorField (P : MvPolynomial (Fin 2) ℂ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let A := bivariateEval (pderiv 0 P) (x 0) (x 1)
  let B₀ := bivariateEval (pderiv 0 (pderiv 1 P)) (x 0) (x 1)
  let B₁ := bivariateEval (pderiv 1 (pderiv 1 P)) (x 0) (x 1)
  ![1, -A * x 2, -(x 2)^2 * (B₀ + B₁ * (-A * x 2))]
theorem implicitPolynomialVectorField_analytic (P : MvPolynomial (Fin 2) ℂ) :
    AnalyticOnNhd ℂ (implicitPolynomialVectorField P) univ := by
  intro x hx
  apply AnalyticAt.pi
  intro i
  have ht := (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hy := (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hq := (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hA := bivariateEval_analyticAt (pderiv 0 P) (fun x : Fin 3 → ℂ => x 0)
    (fun x => x 1) x ht hy
  have hB₀ := bivariateEval_analyticAt (pderiv 0 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  have hB₁ := bivariateEval_analyticAt (pderiv 1 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  fin_cases i
  · exact analyticAt_const
  · exact hA.neg.mul hq
  · exact (hq.pow 2).neg.mul (hB₀.add (hB₁.mul (hA.neg.mul hq)))
theorem implicitPolynomialFlow_invariants (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (f : ℂ → Fin 3 → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf0 : f 0 = ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹])
    (hf : ∀ z ∈ U, HasDerivAt f (implicitPolynomialVectorField P (f z)) z) :
    ∀ z ∈ U, f z 0 = z ∧ bivariateEval P z (f z 1) = bivariateEval P 0 a ∧
      f z 2 * bivariateEval (pderiv 1 P) z (f z 1) = 1 := by
  have hcoord (i : Fin 3) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun t => f t i) (implicitPolynomialVectorField P (f z) i) z :=
    (ContinuousLinearMap.proj i : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z (hf z hz)
  have ht (z : ℂ) (hz : z ∈ U) : f z 0 = z := by
    have hd (w : ℂ) (hw : w ∈ U) : HasDerivAt (fun t => f t 0 - t) 0 w := by
      simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, sub_self] using!
        (hcoord 0 w hw).sub (hasDerivAt_id w)
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, sub_zero, sub_eq_zero] using H
  let Q := pderiv 1 P
  let W : ℂ → ℂ := fun z => bivariateEval (pderiv 0 Q) (f z 0) (f z 1) +
    bivariateEval (pderiv 1 Q) (f z 0) (f z 1) *
      (-bivariateEval (pderiv 0 P) (f z 0) (f z 1) * f z 2)
  have hQ (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval Q (f z 0) (f z 1)) (W z) z := by
    simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, W, Q] using
      bivariateEval_hasDerivAt Q (fun z => f z 0) (fun z => f z 1) _ _ z
        (hcoord 0 z hz) (hcoord 1 z hz)
  have hprod (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
        ((-f z 2 * W z) * (f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)) z := by
    convert! ((hcoord 2 z hz).mul (hQ z hz)).sub_const 1 using 1
    simp [implicitPolynomialVectorField, W, Q]
    ring
  have ha (i : Fin 3) : AnalyticAt ℂ (fun z => f z i) 0 :=
    ((show DifferentiableOn ℂ (fun z => f z i) U from
      fun z hz => (hcoord i z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU) 0 h0
  have hWa : AnalyticAt ℂ W 0 :=
    (bivariateEval_analyticAt (pderiv 0 Q) _ _ _ (ha 0) (ha 1)).add
      ((bivariateEval_analyticAt (pderiv 1 Q) _ _ _ (ha 0) (ha 1)).mul
        ((bivariateEval_analyticAt (pderiv 0 P) _ _ _ (ha 0) (ha 1)).neg.mul (ha 2)))
  have hzero := holomorphic_linear_ode_zero (fun z => -f z 2 * W z)
    (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
    U hU hUc h0 ((ha 2).neg.mul hWa) hprod
    (by simp [hf0, Q, hpartial])
  have hmul (z : ℂ) (hz : z ∈ U) :
      f z 2 * bivariateEval Q (f z 0) (f z 1) = 1 := sub_eq_zero.mp (hzero z hz)
  have hPder (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval P (f z 0) (f z 1)) 0 z := by
    convert bivariateEval_hasDerivAt P (fun z => f z 0) (fun z => f z 1) _ _ z
      (hcoord 0 z hz) (hcoord 1 z hz) using 1
    simp only [implicitPolynomialVectorField, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    have H := hmul z hz
    dsimp only [Q] at H
    linear_combination bivariateEval (pderiv 0 P) (f z 0) (f z 1) * H
  intro z hz
  refine ⟨ht z hz, ?_, ?_⟩
  · have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hPder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hPder w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, Matrix.cons_val_one, ht z hz] using H
  · simpa only [Q, ht z hz] using hmul z hz
theorem exists_polynomial_implicit_function_on_disk (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t y : ℂ, ‖t‖ ≤ R → bivariateEval P t y = bivariateEval P 0 a →
        ‖y‖ ≤ B ∧ ‖(bivariateEval (pderiv 1 P) t y)⁻¹‖ ≤ B) :
    ∃ g : ℂ → ℂ, g 0 = a ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval P t (g t) = bivariateEval P 0 a ∧
        bivariateEval (pderiv 1 P) t (g t) ≠ 0 := by
  let init : Fin 3 → ℂ := ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹]
  obtain ⟨f, hf0, hf⟩ := exists_holomorphic_ode_on_unitDisk_of_bound
    (implicitPolynomialVectorField P) (implicitPolynomialVectorField_analytic P) init (by
      intro R hR hR1
      obtain ⟨B, hB, hBbound⟩ := hbound R hR hR1
      refine ⟨max 1 B, ?_⟩
      intro r hr hrR f hf0 hf z hz
      have hinv := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) r)
        isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf0 hf z hz
      have hzR : ‖z‖ ≤ R := (show ‖z‖ < r by simpa only [mem_ball, dist_zero_right] using hz).le.trans hrR
      obtain ⟨hy, hq⟩ := hBbound z (f z 1) hzR hinv.2.1
      have hqeq : f z 2 = (bivariateEval (pderiv 1 P) z (f z 1))⁻¹ := by
        have hne : bivariateEval (pderiv 1 P) z (f z 1) ≠ 0 := by
          intro he; rw [he, mul_zero] at hinv; exact zero_ne_one hinv.2.2
        apply (mul_eq_one_iff_eq_inv₀ hne).mp
        exact hinv.2.2
      apply (pi_norm_le_iff_of_nonneg (le_max_left 1 B |>.trans' zero_le_one)).mpr
      intro i
      fin_cases i
      · change ‖f z 0‖ ≤ max 1 B
        rw [hinv.1]
        exact (hzR.trans hR1.le).trans (le_max_left _ _)
      · exact hy.trans (le_max_right _ _)
      · change ‖f z 2‖ ≤ max 1 B
        rw [hqeq]
        exact hq.trans (le_max_right _ _))
  have hd (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
  refine ⟨fun t => f t 1, ?_, ?_, ?_⟩
  · simp [hf0, init]
  · exact (show DifferentiableOn ℂ (fun t => f t 1) (ball (0 : ℂ) 1) from
      fun t ht => (hd t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  · intro t ht
    have H := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) 1)
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hf0 hf t ht
    refine ⟨H.2.1, ?_⟩
    intro he
    have heq := H.2.2
    rw [he, mul_zero] at heq
    exact zero_ne_one heq
end EHP
end
section
open MvPolynomial Metric Set Filter
open scoped Topology
namespace EHP
def implicitRootState (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ) (z : ℂ) : Fin 3 → ℂ :=
  ![z, g z, (bivariateEval (pderiv 1 P) z (g z))⁻¹]
theorem implicit_root_hasDerivAt (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ)
    (b z : ℂ) (hg : AnalyticAt ℂ g z)
    (heq : ∀ᶠ t in 𝓝 z, bivariateEval P t (g t) = b)
    (hne : bivariateEval (pderiv 1 P) z (g z) ≠ 0) :
    HasDerivAt g (-bivariateEval (pderiv 0 P) z (g z) *
      (bivariateEval (pderiv 1 P) z (g z))⁻¹) z := by
  have hd := bivariateEval_hasDerivAt P (fun t => t) g 1 (deriv g z) z
    (hasDerivAt_id z) hg.differentiableAt.hasDerivAt
  have hz := (hasDerivAt_const z b).congr_of_eventuallyEq heq
  have H := hd.unique hz
  simp only [mul_one] at H
  have hder : deriv g z = -bivariateEval (pderiv 0 P) z (g z) *
      (bivariateEval (pderiv 1 P) z (g z))⁻¹ := by
    apply (mul_right_cancel₀ hne)
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    linear_combination H
  rw [← hder]
  exact hg.differentiableAt.hasDerivAt
theorem implicitRootState_hasDerivAt (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ)
    (b z : ℂ) (hg : AnalyticAt ℂ g z)
    (heq : ∀ᶠ t in 𝓝 z, bivariateEval P t (g t) = b)
    (hne : bivariateEval (pderiv 1 P) z (g z) ≠ 0) :
    HasDerivAt (implicitRootState P g)
      (implicitPolynomialVectorField P (implicitRootState P g z)) z := by
  have hd := implicit_root_hasDerivAt P g b z hg heq hne
  have hQ := bivariateEval_hasDerivAt (pderiv 1 P) (fun t => t) g 1 _ z
    (hasDerivAt_id z) hd
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [implicitRootState, implicitPolynomialVectorField] using! hasDerivAt_id z
  · simpa [implicitRootState, implicitPolynomialVectorField] using hd
  · convert! hQ.inv hne using 1
    simp [implicitRootState, implicitPolynomialVectorField, mul_one, inv_pow, div_eq_mul_inv]
    ring
theorem polynomial_implicit_root_unique (P : MvPolynomial (Fin 2) ℂ)
    (g h : ℂ → ℂ) (b : ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hg : AnalyticOnNhd ℂ g U) (hh : AnalyticOnNhd ℂ h U)
    (hgP : ∀ z ∈ U, bivariateEval P z (g z) = b)
    (hhP : ∀ z ∈ U, bivariateEval P z (h z) = b)
    (hgQ : ∀ z ∈ U, bivariateEval (pderiv 1 P) z (g z) ≠ 0)
    (hhQ : ∀ z ∈ U, bivariateEval (pderiv 1 P) z (h z) ≠ 0)
    (c : ℂ) (hc : c ∈ U) (hgh : g c = h c) : EqOn g h U := by
  have H := holomorphic_ode_unique_at (implicitPolynomialVectorField P)
    (implicitPolynomialVectorField_analytic P) (implicitRootState P g) (implicitRootState P h)
    U hU hUc c hc
    (fun z hz => implicitRootState_hasDerivAt P g b z (hg z hz)
      (Filter.mem_of_superset (hU.mem_nhds hz) hgP) (hgQ z hz))
    (fun z hz => implicitRootState_hasDerivAt P h b z (hh z hz)
      (Filter.mem_of_superset (hU.mem_nhds hz) hhP) (hhQ z hz))
    (by simp only [implicitRootState, hgh])
  intro z hz
  exact congrArg (fun x : Fin 3 → ℂ => x 1) (H hz)
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem lemniscate_eq_preimage_sphere (p : ℂ[X]) :
    lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp [lemniscate]
theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCompact (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
    (isCompact_sphere 0 1)
theorem hausdorffMeasure_unitCircle_le :
    μH[1] (Metric.sphere (0 : ℂ) 1) ≤ ENNReal.ofReal (2 * Real.pi) := by
  have h := (lipschitzWith_circleMap (0 : ℂ) 1).hausdorffMeasure_image_le
    (d := 1) (by positivity) (Set.Ioc (-Real.pi) Real.pi)
  have hf : circleMap (0 : ℂ) 1 = fun θ : ℝ => Complex.exp (θ * Complex.I) := by
    funext θ
    simp [circleMap]
  rw [hf, Complex.image_exp_Ioc_eq_sphere] at h
  simpa [hausdorffMeasure_real, Real.volume_Ioc, sub_neg_eq_add, two_mul] using h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem finiteAtFilter_preimage_of_nonzero_derivative
    (f : ℂ → ℂ) (a d : ℂ) (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
    (S : Set ℂ) (hS : μH[1] S < ⊤) :
    (μH[1] : Measure ℂ).FiniteAtFilter (𝓝[f ⁻¹' S] a) := by
  let g := hf.localInverse f d a hd
  have hg : HasStrictDerivAt g d⁻¹ (f a) := hf.to_localInverse hd
  obtain ⟨K, V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨g '' (V ∩ S), ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hf.eventually_left_inverse hd, hf.hasDerivAt.continuousAt.preimage_mem_nhds hV]
      with z hz hzV
    intro hzS
    exact ⟨f z, ⟨hzV, hzS⟩, hz⟩
  · have hmeasure := (hLip.mono (show V ∩ S ⊆ V from Set.inter_subset_left)).hausdorffMeasure_image_le
      (d := 1) (by norm_num)
    apply hmeasure.trans_lt
    rw [ENNReal.rpow_one]
    exact ENNReal.mul_lt_top (by simp) ((measure_mono Set.inter_subset_right).trans_lt hS)
end EHP
end
section
open Polynomial
namespace EHP
theorem exists_local_power_coordinate (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    ∃ (m : ℕ) (φ : ℂ → ℂ) (b : ℂ),
      0 < m ∧ b ≠ 0 ∧ φ ζ = 0 ∧ HasStrictDerivAt φ b ζ ∧
      ∀ z, p.eval z = φ z ^ m + p.eval ζ := by
  classical
  let q : ℂ[X] := p - C (p.eval ζ)
  have hq : q ≠ 0 := by
    intro hq
    have hp : p = C (p.eval ζ) := sub_eq_zero.mp hq
    have hdeg := congrArg Polynomial.natDegree hp
    rw [natDegree_C] at hdeg
    omega
  let m : ℕ := q.rootMultiplicity ζ
  have hm : 0 < m := (rootMultiplicity_pos hq).mpr (by simp [IsRoot, q])
  obtain ⟨g, hg, hgn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq ζ
  have hgv : g.eval ζ ≠ 0 := by
    intro hz
    exact hgn (dvd_iff_isRoot.mpr hz)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval ζ) hm
  have hbne : b ≠ 0 := by
    intro h
    simp [h, hm.ne'] at hb
    exact hgv hb.symm
  let φ : ℂ → ℂ := fun z => (z - ζ) * b * ((g.eval z / g.eval ζ) ^ ((m : ℂ)⁻¹))
  have hroot := ((g.hasStrictDerivAt ζ).div_const (g.eval ζ)).cpow_const
    (c := (m : ℂ)⁻¹) (by simp [hgv, Complex.slitPlane])
  have hlinear : HasStrictDerivAt (fun z : ℂ => z - ζ) 1 ζ := by
    simpa using! (hasStrictDerivAt_id ζ).sub (hasStrictDerivAt_const ζ ζ)
  have hd : HasStrictDerivAt φ b ζ := by
    convert (hlinear.mul_const b).mul hroot using 1
    all_goals try with_reducible_and_instances rfl
    all_goals try with_reducible_and_instances rfl
    simp [hgv]
  refine ⟨m, φ, b, hm, hbne, by simp [φ], hd, ?_⟩
  intro z
  have he := congrArg (fun r : ℂ[X] => r.eval z) hg
  simp only [q, eval_sub, eval_C, eval_mul, eval_pow, eval_X] at he
  have hp : φ z ^ m = (z - ζ) ^ m * g.eval z := by
    dsimp [φ]
    rw [mul_pow, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne', hb]
    field_simp [hgv]
  rw [hp]
  exact sub_eq_iff_eq_add.mp he
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
theorem exists_exterior_multiplier_on_unitDisk (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ g : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval (homogenizedPolynomial p) t (g t) = 1 ∧
        bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t (g t) ≠ 0 := by
  have hinit : bivariateEval (homogenizedPolynomial p) 0 1 = 1 := by
    rw [homogenizedPolynomial_eval_zero p hp, one_pow]
  have hpartial := homogenizedPolynomial_partial_ne_zero p hp hn hcv 0 1
    (by norm_num) hinit
  obtain ⟨g, hg0, hga, hg⟩ := exists_polynomial_implicit_function_on_disk
    (homogenizedPolynomial p) 1 hpartial (by
      intro R hR hR1
      simpa only [hinit] using homogenized_implicit_bounds p hp hn hcv R hR hR1)
  exact ⟨g, hg0, hga, by simpa only [hinit] using hg⟩
theorem homogenizedPolynomial_homogeneous (p : ℂ[X]) (s t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) (s * t) (s * y) =
      s ^ p.natDegree * bivariateEval (homogenizedPolynomial p) t y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ p.natDegree := le_natDegree_of_ne_zero (mem_support_iff.mp hj)
  calc
    p.coeff j * (s * t) ^ (p.natDegree - j) * (s * y) ^ j =
        s ^ (p.natDegree - j + j) * (p.coeff j * t ^ (p.natDegree - j) * y ^ j) := by
      rw [pow_add, mul_pow, mul_pow]
      ring
    _ = _ := by rw [Nat.sub_add_cancel hjn]
theorem exterior_multiplier_rotated_branch_eq (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (ω : ℂ) (hω : ω ^ p.natDegree = 1) (t : ℂ) (ht : ‖t‖ < 1)
    (he : g t = ω * g (t / ω)) : ω = 1 := by
  have hωnorm : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one hω hn.ne'
  have hω0 : ω ≠ 0 := by intro h; rw [h, zero_pow hn.ne'] at hω; exact zero_ne_one hω
  have hdiv (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : z / ω ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_div, hωnorm, div_one] using hz
  let h : ℂ → ℂ := fun z => ω * g (z / ω)
  have hha : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := by
    intro z hz
    have hd : AnalyticAt ℂ (fun z : ℂ => z / ω) z :=
      analyticAt_id.div analyticAt_const hω0
    exact analyticAt_const.mul ((hga _ (hdiv z hz)).comp
      (f := fun z : ℂ => z / ω) (x := z) hd)
  have hh (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      bivariateEval (homogenizedPolynomial p) z (h z) = 1 := by
    have H := homogenizedPolynomial_homogeneous p ω (z / ω) (g (z / ω))
    have hez : ω * (z / ω) = z := by field_simp
    rw [hez, hω, hg _ (hdiv z hz), one_mul] at H
    exact H
  have H := polynomial_implicit_root_unique (homogenizedPolynomial p) g h 1
    (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hga hha hg hh
    (fun z hz => homogenizedPolynomial_partial_ne_zero p hp hn hcv z (g z)
      (by simpa only [mem_ball, dist_zero_right] using hz) (hg z hz))
    (fun z hz => homogenizedPolynomial_partial_ne_zero p hp hn hcv z (h z)
      (by simpa only [mem_ball, dist_zero_right] using hz) (hh z hz))
    t (by simpa only [mem_ball, dist_zero_right] using ht) he
  have H0 := H (mem_ball_self zero_lt_one : (0 : ℂ) ∈ ball 0 1)
  simpa only [h, hg0, zero_div, mul_one] using H0.symm
end EHP
end
section
open Polynomial
namespace EHP
theorem criticalValues_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (criticalValues p).Finite := by
  apply Set.Finite.image
  simpa [IsCriticalPoint, IsRoot] using
    finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0)
theorem fiber_polynomial_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    p - C w ≠ 0 := by
  apply ne_zero_of_natDegree_gt (n := 0)
  simpa only [natDegree_sub_C] using hn
theorem regular_fiber_nodup (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : (p - C w).roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_contra h
  have hmult : 1 < (p - C w).rootMultiplicity z := by omega
  obtain ⟨hz, hdz⟩ := (one_lt_rootMultiplicity_iff_isRoot (fiber_polynomial_ne_zero p hn w)).mp hmult
  apply hw
  refine ⟨z, ?_, ?_⟩
  · simpa [IsCriticalPoint, IsRoot] using hdz
  · simpa [IsRoot, sub_eq_zero] using hz
theorem fiber_finite (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    Set.Finite {z : ℂ | p.eval z = w} := by
  simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot (fiber_polynomial_ne_zero p hn w)
theorem regular_fiber_ncard (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : {z : ℂ | p.eval z = w}.ncard = p.natDegree := by
  classical
  have hset : {z : ℂ | p.eval z = w} = ↑(p - C w).roots.toFinset := by
    ext z
    simp [mem_roots (fiber_polynomial_ne_zero p hn w), IsRoot, sub_eq_zero]
  rw [hset, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (regular_fiber_nodup p hn w hw),
    ← (IsAlgClosed.splits (p - C w)).natDegree_eq_card_roots, natDegree_sub_C]
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem hausdorffMeasure_image_lt_top_of_strictDerivAt
    (f : ℂ → ℂ) (S : Set ℂ) (hcompact : IsCompact S)
    (hfinite : μH[1] S < ⊤)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    μH[1] (f '' S) < ⊤ := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hcompact
  apply (hK.hausdorffMeasure_image_le (d := 1) (by norm_num)).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hfinite
theorem complex_sqrt_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    (s : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt s : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs]
  norm_num
def radialBase (m : ℕ) (σ z : ℂ) : ℂ :=
  -(z ^ m) / 2 + σ * (1 - z ^ (2 * m) / 4) ^ (2⁻¹ : ℂ)
def radialArm (m : ℕ) (σ z : ℂ) : ℂ :=
  z * radialBase m σ z ^ ((m : ℂ)⁻¹)
theorem radialBase_real (m : ℕ) (σ : ℂ) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r = -(r : ℂ) ^ m / 2 +
      σ * (Real.sqrt (1 - r ^ (2 * m) / 4) : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 ≤ 1 - r ^ (2 * m) / 4 := by linarith
  unfold radialBase
  rw [show (1 - (r : ℂ) ^ (2 * m) / 4) =
    ((1 - r ^ (2 * m) / 4 : ℝ) : ℂ) by push_cast; rfl,
    complex_sqrt_of_nonneg _ hs]
theorem radialBase_mem_slitPlane (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r ∈ Complex.slitPlane := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 < Real.sqrt (1 - r ^ (2 * m) / 4) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [radialBase_real m σ r hr, Complex.mem_slitPlane_iff]
  right
  rcases hσ with rfl | rfl <;> simpa [← Complex.ofReal_pow] using hs.ne'
theorem radialArm_hasStrictDerivAt (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d, HasStrictDerivAt (radialArm m σ) d (r : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hinner : (1 - (r : ℂ) ^ (2 * m) / 4) ∈ Complex.slitPlane := by
    left
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hpow := (hasStrictDerivAt_id (r : ℂ)).pow (2 * m)
  have hroot := (hpow.div_const (4 : ℂ)).const_sub (1 : ℂ)
  have hroot' := hroot.cpow_const (c := (2⁻¹ : ℂ)) hinner
  have hb := (((hasStrictDerivAt_id (r : ℂ)).pow m).neg.div_const (2 : ℂ)).add
    (hroot'.const_mul σ)
  have hb' : ∃ d, HasStrictDerivAt (radialBase m σ) d (r : ℂ) := by
    exact ⟨_, hb⟩
  obtain ⟨d, hd⟩ := hb'
  have ha := hd.cpow_const (c := ((m : ℂ)⁻¹)) (radialBase_mem_slitPlane m σ hσ r hr)
  exact ⟨_, (hasStrictDerivAt_id (r : ℂ)).mul ha⟩
theorem radialArm_image_finite (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    μH[1] ((radialArm m σ) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) < ⊤ := by
  apply hausdorffMeasure_image_lt_top_of_strictDerivAt
  · exact isCompact_Icc.image Complex.continuous_ofReal
  · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  · rintro z ⟨r, hr, rfl⟩
    exact radialArm_hasStrictDerivAt m σ hσ r hr
theorem exists_radialArm_representation (m : ℕ) (hm : 0 < m) (z : ℂ)
    (hz : ‖z ^ m + 1‖ = 1) (hzbound : ‖z‖ ≤ 1) :
    ∃ σ u : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧ u ^ m = 1 ∧
      z = u * radialArm m σ (‖z‖ : ℂ) := by
  let r : ℝ := ‖z‖
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hzbound⟩
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hsq : (Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 =
      1 - r ^ (2 * m) / 4 := Real.sq_sqrt (by linarith)
  have hnorm := Complex.normSq_eq_norm_sq (z ^ m)
  have hcircle := Complex.normSq_eq_norm_sq (z ^ m + 1)
  rw [hz] at hcircle
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im] at hcircle hnorm
  rw [norm_pow] at hnorm
  change (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = (r ^ m) ^ 2 at hnorm
  have hre : (z ^ m).re = -(r ^ m) ^ 2 / 2 := by nlinarith
  have hpow : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have him : (z ^ m).im ^ 2 =
      (r ^ m * Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 := by
    rw [mul_pow, hsq, hpow]
    rw [hre] at hnorm
    nlinarith
  obtain ⟨σ, hσ, hbase⟩ : ∃ σ : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧
      z ^ m = (r : ℂ) ^ m * radialBase m σ r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him | him
    · refine ⟨Complex.I, Or.inl rfl, ?_⟩
      rw [radialBase_real m Complex.I r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
    · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
      rw [radialBase_real m (-Complex.I) r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
  have ha : (radialArm m σ r) ^ m = z ^ m := by
    rw [radialArm, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne']
    exact hbase.symm
  by_cases hz0 : z = 0
  · refine ⟨σ, 1, hσ, by simp, ?_⟩
    simp [hz0, radialArm]
  · have hane : radialArm m σ r ≠ 0 := by
      intro h
      rw [h, zero_pow hm.ne'] at ha
      exact pow_ne_zero _ hz0 ha.symm
    refine ⟨σ, z / radialArm m σ r, hσ, ?_, ?_⟩
    · rw [div_pow, ha, div_self (pow_ne_zero _ hz0)]
    · exact (div_mul_cancel₀ z hane).symm
theorem hausdorffMeasure_mul_image_lt_top (u : ℂ) (S : Set ℂ)
    (hS : μH[1] S < ⊤) : μH[1] ((fun z : ℂ => u * z) '' S) < ⊤ := by
  have hLip : LipschitzWith ‖u‖₊ (fun z : ℂ => u * z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm, ← mul_sub]
  apply (hLip.hausdorffMeasure_image_le (d := 1) (by norm_num) S).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hS
theorem power_curve_in_unitDisk_finite (m : ℕ) (hm : 0 < m) :
    μH[1] {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1} < ⊤ := by
  let A : Set ℂ := (radialArm m Complex.I '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) ∪
    (radialArm m (-Complex.I) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1))
  have hA : μH[1] A < ⊤ := measure_union_lt_top
    (radialArm_image_finite m Complex.I (Or.inl rfl))
    (radialArm_image_finite m (-Complex.I) (Or.inr rfl))
  have hroots : Set.Finite {u : ℂ | u ^ m = 1} := by
    have hpoly : (X ^ m - 1 : ℂ[X]) ≠ 0 := by
      apply ne_zero_of_natDegree_gt (n := 0)
      simpa only [← C_1, natDegree_X_pow_sub_C] using hm
    simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot hpoly
  have hU : μH[1] (⋃ u ∈ {u : ℂ | u ^ m = 1}, (fun z => u * z) '' A) < ⊤ :=
    measure_biUnion_lt_top hroots (fun u _ => hausdorffMeasure_mul_image_lt_top u A hA)
  apply lt_of_le_of_lt (measure_mono ?_) hU
  rintro z ⟨hzbound, hz⟩
  obtain ⟨σ, u, hσ, hu, heq⟩ := exists_radialArm_representation m hm z hz hzbound
  refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, ?_⟩⟩
  refine ⟨radialArm m σ (‖z‖ : ℂ), ?_, heq.symm⟩
  have hmem : (‖z‖ : ℂ) ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
    ⟨‖z‖, ⟨norm_nonneg _, hzbound⟩, rfl⟩
  rcases hσ with rfl | rfl
  · exact Or.inl ⟨_, hmem, rfl⟩
  · exact Or.inr ⟨_, hmem, rfl⟩
theorem length_power_add_one_lt_top (m : ℕ) (hm : 0 < m) :
    length (X ^ m + 1 : ℂ[X]) < ⊤ := by
  have hn : 0 < (X ^ m + 1 : ℂ[X]).natDegree := by rw [show (X ^ m + 1 : ℂ[X]) = X ^ m + C 1 by simp, natDegree_X_pow_add_C]; exact hm
  apply (isCompact_lemniscate (X ^ m + 1) hn).measure_lt_top_of_nhdsWithin
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    refine ⟨{z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1}, ?_,
      power_curve_in_unitDisk_finite m hm⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hzball
    intro hzcurve
    exact ⟨le_of_lt (by simpa using hzball), by simpa [lemniscate] using hzcurve⟩
  · have hderiv : (X ^ m + 1 : ℂ[X]).derivative.eval z ≠ 0 := by
      simpa [derivative_pow] using mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
        (pow_ne_zero (m - 1) hz0)
    have h := finiteAtFilter_preimage_of_nonzero_derivative
      (X ^ m + 1 : ℂ[X]).eval z ((X ^ m + 1 : ℂ[X]).derivative.eval z)
      ((X ^ m + 1 : ℂ[X]).hasStrictDerivAt z) hderiv (Metric.sphere 0 1)
      (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
    rwa [← lemniscate_eq_preimage_sphere] at h
theorem length_model_lt_top (m : ℕ) (hm : 0 < m) : length (model m) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-1) (by norm_num)
  have heq : length (X ^ m + 1 : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [← heq]
  exact length_power_add_one_lt_top m hm
theorem length_power_add_unit_lt_top (m : ℕ) (hm : 0 < m) (v : ℂ) (hv : ‖v‖ = 1) :
    length (X ^ m + C v : ℂ[X]) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-v) (by simpa using hv)
  have heq : length (X ^ m + C v : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [heq]
  exact length_model_lt_top m hm
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree) : length p < ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  have hv : ‖p.eval ζ‖ = 1 := hζ
  have hfinite := length_power_add_unit_lt_top m hm (p.eval ζ) hv
  have heq : φ ⁻¹' lemniscate (X ^ m + C (p.eval ζ)) = lemniscate p := by
    ext z
    simp only [Set.mem_preimage, lemniscate, Set.mem_ofPred_eq, eval_add, eval_pow,
      eval_X, eval_C]
    rw [hnormal z]
  have h := finiteAtFilter_preimage_of_nonzero_derivative φ ζ b hφ hb
    (lemniscate (X ^ m + C (p.eval ζ))) hfinite
  rwa [heq] at h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
theorem exists_local_hausdorff_upper_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
  obtain ⟨U, hU, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  refine ⟨U, hU, fun S hS => ?_⟩
  simpa using (hLip.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)
theorem exists_local_hausdorff_lower_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (K : ℝ≥0) (hK : ‖d⁻¹‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] S ≤ (K : ℝ≥0∞) * μH[1] (f '' S) := by
  let g := hf.localInverse f d x hd
  have hg : HasStrictDerivAt g d⁻¹ (f x) := hf.to_localInverse hd
  obtain ⟨V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  let U := {z | g (f z) = z} ∩ f ⁻¹' V
  have hU : U ∈ 𝓝 x := inter_mem (hf.eventually_left_inverse hd)
    (hf.hasDerivAt.continuousAt.preimage_mem_nhds hV)
  refine ⟨U, hU, fun S hS => ?_⟩
  have himage : f '' S ⊆ V := by
    rintro w ⟨z, hz, rfl⟩
    exact (hS hz).2
  have hinverse : g '' (f '' S) = S := by
    ext z
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have hyinv : g (f y) = y := (hS hy).1
      rw [hyinv]
      exact hy
    · intro hz
      exact ⟨f z, ⟨z, hz, rfl⟩, (hS hz).1⟩
  have h := (hLip.mono himage).hausdorffMeasure_image_le (d := 1) (by norm_num)
  simpa [hinverse] using h
end EHP
end
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
def imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) : Measure ℂ :=
  Measure.map (fun z : S => (z : ℂ))
    ((μH[1] : Measure ℂ).comap (fun z : S => f z))
theorem imageLengthMeasure_apply (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) :
    imageLengthMeasure f S A = μH[1] (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  unfold imageLengthMeasure
  rw [Measure.map_apply measurable_subtype_coe hA, hemb.comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
    exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
  · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
    exact ⟨⟨w, hwS⟩, hwA, rfl⟩
theorem imageLengthMeasure_le (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (K : ℝ≥0) (hLip : LipschitzOnWith K f S) :
    imageLengthMeasure f S ≤ (K : ℝ≥0∞) • (μH[1] : Measure ℂ).restrict S := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [imageLengthMeasure_apply f S hS hLip.continuousOn hinj A hA,
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  simpa using (hLip.mono (show A ∩ S ⊆ S from Set.inter_subset_right)).hausdorffMeasure_image_le
    (d := 1) (by norm_num)
theorem imageLengthMeasure_absolutelyContinuous (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    imageLengthMeasure f S ≪ (μH[1] : Measure ℂ).restrict S := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  exact Measure.absolutelyContinuous_of_le_smul (imageLengthMeasure_le f S hS hinj K hK)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem ennreal_le_coe_of_upper_bounds (a : ℝ≥0∞) (b : ℝ≥0)
    (h : ∀ K : ℝ≥0, b < K → a ≤ K) : a ≤ b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  induction c using ENNReal.recTopCoe with
  | top => exact le_top
  | coe K => exact h K (ENNReal.coe_lt_coe.mp hc)
theorem image_length_ratio_limit (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (x d : ℂ) (hderiv : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (hx : x ∈ ((μH[1] : Measure ℂ).restrict S).support)
    (L : ℝ≥0∞)
    (hlim : Tendsto (fun r : ℝ => imageLengthMeasure f S (closedBall x r) /
      ((μH[1] : Measure ℂ).restrict S) (closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
    L = (‖d‖₊ : ℝ≥0∞) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hpos (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≠ 0 := by
    exact ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
  have hupper : L ≤ (‖d‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_upper_bound f x d hderiv K hK
    apply le_of_tendsto hlim
    filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hrU hrpos
    rw [ENNReal.div_le_iff (hpos r hrpos) (measure_ne_top μ _)]
    rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
      Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hbound _ (Set.inter_subset_left.trans hrU)
  have hlower : L⁻¹ ≤ (‖d⁻¹‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    have hK0 : K ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_lower_bound f x d hderiv hd K hK
    have hlow : (K : ℝ≥0∞)⁻¹ ≤ L := by
      apply ge_of_tendsto hlim
      filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with r hrU hrpos
      apply (ENNReal.le_div_iff_mul_le (Or.inl (hpos r hrpos))
        (Or.inl (measure_ne_top μ _))).mpr
      apply (ENNReal.inv_mul_le_iff (by exact_mod_cast hK0) (by simp)).mpr
      rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
        Measure.restrict_apply isClosed_closedBall.measurableSet]
      exact hbound _ (Set.inter_subset_left.trans hrU)
    simpa using ENNReal.inv_le_inv.mpr hlow
  have hnorm : (‖d⁻¹‖₊ : ℝ≥0∞) = (‖d‖₊ : ℝ≥0∞)⁻¹ := by
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [hnorm] at hlower
  exact le_antisymm hupper (ENNReal.inv_le_inv.mp hlower)
theorem imageLengthMeasure_eq_withDensity
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    imageLengthMeasure f S =
      ((μH[1] : Measure ℂ).restrict S).withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let ν := imageLengthMeasure f S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hfiniteImage : μH[1] (f '' S) < ⊤ :=
    hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS hfinite
      (fun z hz => ⟨df z, hderiv z hz⟩)
  let : IsFiniteMeasure ν := ⟨by
    change imageLengthMeasure f S Set.univ < ⊤
    rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter]
    exact hfiniteImage⟩
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun z => (‖df z‖₊ : ℝ≥0∞) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
      ae_restrict_mem hS.measurableSet] with z hzlim hzsupport hzS
    exact image_length_ratio_limit f S hS hfinite hf hinj z (df z)
      (hderiv z hzS) (hdf z hzS) hzsupport _ hzlim
  have habs : ν ≪ μ := imageLengthMeasure_absolutelyContinuous f S hS hinj
    (fun z hz => ⟨df z, hderiv z hz⟩)
  have hmeasure : μ.withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) = ν :=
    (withDensity_congr_ae hrn.symm).trans (Measure.withDensity_rnDeriv_eq ν μ habs)
  exact hmeasure.symm
theorem hausdorffMeasure_image_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    μH[1] (f '' S) = ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ Set.univ)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf).symm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter] at hmass
  exact hmass.symm
theorem hausdorffMeasure_image_inter_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (f '' (A ∩ S)) =
      ∫⁻ z in A ∩ S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ A)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf)
  rw [imageLengthMeasure_apply f S hS hf hinj A hA, withDensity_apply _ hA,
    Measure.restrict_restrict hA] at hmass
  exact hmass
end EHP
end
section
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem hausdorffMeasure_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi) :
    μH[1] ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hmeasureS : μH[1] S = ENNReal.ofReal (b - a) := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
  have hinj : Set.InjOn f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero hdist heq')
  have h := hausdorffMeasure_image_eq_lintegral_deriv f df S hS
    (hmeasureS.trans_lt ENNReal.ofReal_lt_top) hinj (fun z _ => hderiv z)
    (fun z hz => by simp [df])
  rw [setLIntegral_congr_fun hS.measurableSet hnorm] at h
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  rw [hmeasureS] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h
theorem hausdorffMeasure_unitCircle :
    μH[1] (Metric.sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi) := by
  apply le_antisymm hausdorffMeasure_unitCircle_le
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * r)) (𝓝[<] Real.pi)
      (𝓝 (ENNReal.ofReal (2 * Real.pi))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  apply le_of_tendsto ht
  have hpositive : ∀ᶠ r : ℝ in 𝓝[<] Real.pi, 0 < r :=
    (show ∀ᶠ r : ℝ in 𝓝 Real.pi, 0 < r from Ioi_mem_nhds Real.pi_pos).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hpositive] with r hr hpos
  change r < Real.pi at hr
  have h := hausdorffMeasure_circleArc (-r) r (by linarith)
  rw [sub_neg_eq_add, ← two_mul] at h
  rw [← h]
  apply measure_mono
  rintro z ⟨t, ht, rfl⟩
  simp [Complex.norm_exp_ofReal_mul_I]
end EHP
end
section
open Polynomial Filter Metric
open scoped Topology
namespace EHP
theorem exterior_inverse_fiber (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hinj : Set.InjOn f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (w : ℂ) (hw : R ≤ ‖w‖) :
    {z : ℂ | p.eval z = w ^ p.natDegree} =
      (fun u => f (u * w)) '' (nthRootsFinset p.natDegree (1 : ℂ) : Set ℂ) := by
  classical
  let U := nthRootsFinset p.natDegree (1 : ℂ)
  let S := U.image (fun u => f (u * w))
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hR.trans_le hw)
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
  have hbound (u : ℂ) (hu : u ∈ U) : R ≤ ‖u * w‖ := by
    simpa [norm_mul, hunit u hu] using hw
  have hcard : S.card = p.natDegree := by
    rw [Finset.card_image_of_injOn]
    · exact (Complex.isPrimitiveRoot_exp p.natDegree hn.ne').card_nthRootsFinset
    · intro u hu v hv heq
      exact mul_right_cancel₀ hw0 (hinj (hbound u hu) (hbound v hv) heq)
  have hroots : (p - C (w ^ p.natDegree)).roots = S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_sub, eval_C, hpower _ (hbound u hu), mul_pow,
        (mem_nthRootsFinset hn 1).mp hu, one_mul, sub_self]
    · rw [natDegree_sub_C, hcard]
    · exact fiber_polynomial_ne_zero p hn _
  ext z
  have hmem : (p.eval z = w ^ p.natDegree) ↔ z ∈ (p - C (w ^ p.natDegree)).roots := by
    rw [mem_roots (fiber_polynomial_ne_zero p hn _)]
    simp only [IsRoot, eval_sub, eval_C, sub_eq_zero]
  change (p.eval z = w ^ p.natDegree) ↔ _
  rw [hmem, hroots]
  simp [S, U]
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
def inverseFromMultiplier (g : ℂ → ℂ) (w : ℂ) : ℂ := w * g w⁻¹
theorem inverseFromMultiplier_analyticAt (g : ℂ → ℂ) (w : ℂ) (hw : 1 < ‖w‖)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticAt ℂ (inverseFromMultiplier g) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hw0
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  exact analyticAt_id.mul ((hg _ ht).comp hi)
theorem inverseFromMultiplier_power (p : ℂ[X]) (g : ℂ → ℂ)
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (w : ℂ) (hw : 1 < ‖w‖) : p.eval (inverseFromMultiplier g w) = w ^ p.natDegree := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have H := hg w⁻¹ ht
  rw [homogenizedPolynomial_eval_nonzero p w⁻¹ (g w⁻¹) (inv_ne_zero hw0)] at H
  simp only [div_inv_eq_mul, inv_pow] at H
  have H' := ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hw0)).mp H).symm
  simpa only [inverseFromMultiplier, mul_comm] using H'
theorem inverseFromMultiplier_injOn (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    InjOn (inverseFromMultiplier g) {w : ℂ | 1 < ‖w‖} := by
  intro w hw v hv heq
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv)
  have hpw := inverseFromMultiplier_power p g hg w hw
  have hpv := inverseFromMultiplier_power p g hg v hv
  have hpowers : v ^ p.natDegree = w ^ p.natDegree := by rw [← hpv, ← hpw, heq]
  have hω : (v / w) ^ p.natDegree = 1 := by
    rw [div_pow, hpowers, div_self (pow_ne_zero _ hw0)]
  have ht : ‖w⁻¹‖ < 1 := by
    rw [norm_inv]
    exact (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have he : g w⁻¹ = (v / w) * g (w⁻¹ / (v / w)) := by
    have hi : w⁻¹ / (v / w) = v⁻¹ := by field_simp
    rw [hi]
    apply mul_left_cancel₀ hw0
    calc
      w * g w⁻¹ = v * g v⁻¹ := heq
      _ = w * (v / w * g v⁻¹) := by field_simp
  have H := exterior_multiplier_rotated_branch_eq p hp hn hcv g hg0 hga hg
    (v / w) hω w⁻¹ ht he
  exact ((div_eq_one_iff_eq hw0).mp H).symm
end EHP
end
section
open Polynomial Complex Filter Metric Set Asymptotics
open scoped Topology
namespace EHP
theorem exterior_inverse_level_image (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (hinj : InjOn f {w : ℂ | 1 < ‖w‖})
    (hpower : ∀ w, 1 < ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (r : ℝ) (hr : 1 < r) :
    {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} = f '' sphere (0 : ℂ) r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hi : InjOn f {w : ℂ | r ≤ ‖w‖} := hinj.mono (fun _ hw => hr.trans_le hw)
  have hpw : ∀ w, r ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => hpower w (hr.trans_le hw)
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval z) hn
    have hnorm : ‖w‖ ^ p.natDegree = r ^ p.natDegree := by
      rw [← norm_pow, hw]
      exact hz
    have hwr : ‖w‖ = r := le_antisymm
      (le_of_pow_le_pow_left₀ hn.ne' hr0.le hnorm.le)
      (le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg w) hnorm.ge)
    have hzfiber : z ∈ {z : ℂ | p.eval z = w ^ p.natDegree} := hw.symm
    rw [exterior_inverse_fiber p hn f r hr0 hi hpw w hwr.ge] at hzfiber
    obtain ⟨u, hu, hzu⟩ := hzfiber
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
    refine ⟨u * w, ?_, hzu⟩
    simp only [mem_sphere, dist_zero_right, norm_mul, hunorm, one_mul, hwr]
  · rintro ⟨w, hw, rfl⟩
    have hwr : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hw
    change ‖p.eval (f w)‖ = r ^ p.natDegree
    rw [hpower w (by simpa only [hwr] using hr), norm_pow, hwr]
end EHP
end
section
open Polynomial
namespace EHP
def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative
def deformationRemainder (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative
theorem deformation_division (p : ℂ[X]) :
    p ^ 2 = p.derivative * deformationQuotient p + deformationRemainder p := by
  exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm
theorem deformationRemainder_natDegree_lt (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (deformationRemainder p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa [deformationRemainder, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd
end EHP
end
section
open Polynomial
namespace EHP
def universalMonic (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  X ^ n + Polynomial.ofFn n (fun j => MvPolynomial.X j)
theorem universalMonic_monic (n : ℕ) : (universalMonic n).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
    (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_natDegree (n : ℕ) : (universalMonic n).natDegree = n := by
  rw [universalMonic, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
      (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalMonic n).map (MvPolynomial.eval a) = monicFromCoefficients n a := by
  ext j
  by_cases hj : j < n
  · simp [universalMonic, monicFromCoefficients, coeff_X_pow, hj.ne,
      Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
  · simp [universalMonic, monicFromCoefficients,
      Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : n ≤ j)]
def universalNormalizedDerivative (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) * (universalMonic n).derivative
theorem universalNormalizedDerivative_monic (n : ℕ) (hn : 0 < n) :
    (universalNormalizedDerivative n).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_derivative, (universalMonic_monic n).leadingCoeff,
    universalMonic_natDegree, one_mul]
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ),
    ← map_mul, inv_mul_cancel₀ hnc, map_one]
theorem universalNormalizedDerivative_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalNormalizedDerivative n).map (MvPolynomial.eval a) =
      C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative := by
  simp only [universalNormalizedDerivative, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, ← derivative_map, universalMonic_specialize]
theorem polynomial_mod_C_mul (p q : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
    p % (C a * q) = p % q := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div, div_C_mul]
  congr 1
  rw [mul_assoc, mul_left_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
def universalTargetRemainder (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  (G.map MvPolynomial.C).comp (universalMonic n) %ₘ universalNormalizedDerivative n
theorem universalTargetRemainder_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetRemainder n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative := by
  rw [universalTargetRemainder, map_modByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [modByMonic_eq_mod _ hmon]
  exact polynomial_mod_C_mul _ _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
theorem analytic_targetRemainder_coeff (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun a : Fin n → ℂ =>
        (G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative).coeff j)
      Set.univ := by
  have h := AnalyticOnNhd.eval_mvPolynomial ((universalTargetRemainder n G).coeff j)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext a
  have he := congrArg (fun p : ℂ[X] => p.coeff j)
    (universalTargetRemainder_specialize n hn G a)
  simpa only [coeff_map] using he.symm
end EHP
end
section
open Polynomial Metric
namespace EHP
def targetRemainder (G p : ℂ[X]) : ℂ[X] := G.comp p % p.derivative
def targetVectorField (n : ℕ) (G : ℂ[X]) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (targetRemainder G (monicFromCoefficients n a)).coeff j
theorem analytic_targetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (targetVectorField n G) Set.univ :=
  AnalyticOnNhd.pi (fun j : Fin n => analytic_targetRemainder_coeff n hn G j)
theorem targetRemainder_natDegree_lt (G p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (targetRemainder G p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa only [targetRemainder, natDegree_derivative] using natDegree_mod_lt (G.comp p) hd
theorem targetVectorField_top (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X]) (a : Fin n → ℂ) :
    targetVectorField n G a ⟨n - 1, by omega⟩ = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  simpa only [monicFromCoefficients_natDegree] using targetRemainder_natDegree_lt G
    (monicFromCoefficients n a) (by simpa only [monicFromCoefficients_natDegree])
theorem exists_local_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r →
        HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : monicFromCoefficients n a₀ = p := by
    subst n
    exact monicFromCoefficients_toFn p hp
  obtain ⟨r, hr, a, ha0, ha⟩ := exists_holomorphic_ode (targetVectorField n G)
    (analytic_targetVectorField n (by omega) G) a₀
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β := by
    exact (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  have htop (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
    have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
        HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
    rw [ha0] at H
    have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
      change p.coeff (n - 1) = 0
      simpa only [IsCentered, hd] using hc
    exact H.trans hc0
  refine ⟨r, hr, (fun β => monicFromCoefficients n (a β)), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _,
      (monicFromCoefficients_centered n (by omega) _).mpr (htop β hβ)⟩
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
          (by simpa only [monicFromCoefficients_natDegree])
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j (by omega), hR]
      exact hasDerivAt_const β _
end EHP
end
section
open Polynomial
namespace EHP
def universalTargetQuotient (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) *
    ((G.map MvPolynomial.C).comp (universalMonic n) /ₘ universalNormalizedDerivative n)
theorem universalTargetQuotient_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetQuotient n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) / (monicFromCoefficients n a).derivative := by
  rw [universalTargetQuotient, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, map_divByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [divByMonic_eq_div _ hmon, div_C_mul, inv_inv, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), C_1, one_mul]
theorem analytic_universal_eval (n : ℕ) (Q : (MvPolynomial (Fin n) ℂ)[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => (Q.map (MvPolynomial.eval x.1)).eval x.2)
      Set.univ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.map_add, eval_add, Pi.add_apply] using! hp.add hq
  | monomial j a =>
      have ha := AnalyticOnNhd.eval_continuousLinearMap
        (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ) a
      have hz : AnalyticOnNhd ℂ (fun x : (Fin n → ℂ) × ℂ => x.2) Set.univ :=
        fun x _ => (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt x
      simpa only [map_monomial, eval_monomial, Pi.pow_apply] using! ha.mul (hz.pow j)
theorem analytic_targetQuotient_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).eval x.2) Set.univ := by
  simpa only [universalTargetQuotient_specialize n hn G] using
    analytic_universal_eval n (universalTargetQuotient n G)
end EHP
end
section
open Polynomial Metric
namespace EHP
def coupledTargetVectorField (n : ℕ) (G : ℂ[X]) (x : (Fin n → ℂ) × ℂ) :
    (Fin n → ℂ) × ℂ :=
  (targetVectorField n G x.1,
    (G.comp (monicFromCoefficients n x.1) /
      (monicFromCoefficients n x.1).derivative).eval x.2)
theorem analytic_coupledTargetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (coupledTargetVectorField n G) Set.univ := by
  have ha : AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => targetVectorField n G x.1) Set.univ :=
    (analytic_targetVectorField n hn G).comp
      (fun x _ => (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).analyticAt x)
      (Set.mapsTo_univ _ _)
  exact ha.prod (analytic_targetQuotient_eval n hn G)
theorem monicFromCoefficients_toFn_of_degree (p : ℂ[X]) (n : ℕ)
    (hp : p.Monic) (hd : p.natDegree = n) :
    monicFromCoefficients n (Polynomial.toFn n p) = p := by
  subst n
  exact monicFromCoefficients_toFn p hp
theorem exists_local_source_trajectory (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (r : ℝ) (hr : 0 < r)
    (hF : ∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) r →
      HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β)
    (z : ℂ) :
    ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
      ∀ β ∈ ball (0 : ℂ) ρ,
        HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hder j β hβ
  obtain ⟨s, hs, γ, hγ0, hγ⟩ := exists_holomorphic_ode (coupledTargetVectorField n G)
    (analytic_coupledTargetVectorField n (by omega) G) (a 0, z)
  let ρ : ℝ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have hρr : ρ ≤ r := min_le_left _ _
  have hρs : ρ ≤ s := min_le_right _ _
  have heq : Set.EqOn a (fun β => (γ β).1) (ball (0 : ℂ) ρ) := by
    apply holomorphic_ode_unique (targetVectorField n G) (a 0)
      (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
      a (fun β => (γ β).1) (ball (0 : ℂ) ρ) isOpen_ball
      (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    · intro β hβ
      exact ha β (ball_subset_ball hρr hβ)
    · intro β hβ
      exact (hγ β (ball_subset_ball hρs hβ)).fst
    · rfl
    · simpa only [hγ0]
  refine ⟨ρ, hρ, hρr, (fun β => (γ β).2), ?_, ?_⟩
  · simpa only [hγ0]
  · intro β hβ
    have H := (hγ β (ball_subset_ball hρs hβ)).snd
    change HasDerivAt (fun β => (γ β).2)
      ((G.comp (monicFromCoefficients n (γ β).1) /
        (monicFromCoefficients n (γ β).1).derivative).eval (γ β).2) β at H
    have he : a β = (γ β).1 := heq hβ
    rwa [← he, haeq β (ball_subset_ball hρr hβ)] at H
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem polynomial_family_eval_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j < N, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (F t).eval (φ t))
      (R.eval (φ β) + (F β).derivative.eval (φ β) * φ') β := by
  have H := HasDerivAt.fun_sum (u := Finset.range N)
    (fun j hj => (hF j (Finset.mem_range.mp hj)).mul (hφ.pow j))
  simp only [Pi.mul_apply, Pi.pow_apply] at H
  have he : (∑ j ∈ Finset.range N,
      (R.coeff j * φ β ^ j + (F β).coeff j * ((j : ℂ) * φ β ^ (j - 1) * φ'))) =
      R.eval (φ β) + (F β).derivative.eval (φ β) * φ' := by
    rw [Finset.sum_add_distrib, ← eval_eq_sum_range' hR,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) N hN.self_of_nhds,
      Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hN] with t ht
  exact eval_eq_sum_range' ht (φ t)
theorem polynomial_source_flow_eval (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X])
    (β : ℂ) (n : ℕ) (hn : 2 ≤ n)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
    HasDerivAt (fun t => (F t).eval (φ t)) (G.eval ((F β).eval (φ β))) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (targetRemainder G (F β)).natDegree < n + 1 := by
    have H := targetRemainder_natDegree_lt G (F β) (by omega)
    omega
  have H := polynomial_family_eval_hasDerivAt F (targetRemainder G (F β)) φ _ β (n + 1)
    (hdegree.mono (fun t ht => by omega)) hR (fun j _ => hF j) hφ
  convert H using 1
  have he := congrArg (fun p : ℂ[X] => p.eval (φ β))
    (EuclideanDomain.div_add_mod (G.comp (F β)) (F β).derivative)
  simpa only [eval_add, eval_mul, eval_comp, targetRemainder, add_comm] using he.symm
end EHP
end
section
namespace EHP
def mobius (β w : ℂ) : ℂ := w / (1 - β * w)
theorem mobius_denominator_ne_zero {β w : ℂ} (hβ : ‖β‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - β * w ≠ 0 := by
  intro h
  have hm : β * w = 1 := (sub_eq_zero.mp h).symm
  have hlt : ‖β * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg β) hw).trans_lt hβ
  simp [hm] at hlt
theorem mobius_inverse {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    mobius (-β) (mobius β w) = w := by
  have hi : 1 - (-β) * mobius β w = (1 - β * w)⁻¹ := by
    dsimp [mobius]
    field_simp
    ring
  rw [mobius, hi, div_inv_eq_mul, mobius, div_mul_cancel₀ _ hw]
theorem mobius_injOn (β : ℂ) :
    Set.InjOn (mobius β) {w | 1 - β * w ≠ 0} := by
  intro w hw v hv h
  have := congrArg (mobius (-β)) h
  simpa [mobius_inverse hw, mobius_inverse hv] using this
theorem mobius_hasDerivAt {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (mobius β) (1 / (1 - β * w) ^ 2) w := by
  have h := (hasDerivAt_id w).div
    ((hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul β)) hw
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  simp only [Pi.sub_apply, id_eq]
  ring
theorem mobius_parameter_hasDerivAt {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (fun t : ℂ => mobius t w) (mobius β w ^ 2) β := by
  have h := (hasDerivAt_const β w).div
    ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  dsimp [mobius]
  field_simp [hw]
  ring
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem riccati_solution_eq_mobius (f : ℂ → ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
    (hf0 : f 0 = w) (hpole : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
    Set.EqOn f (fun β => mobius β w) (ball (0 : ℂ) r) := by
  apply holomorphic_ode_unique (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
    f (fun β => mobius β w) (ball (0 : ℂ) r) isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
  · intro β hβ
    exact mobius_parameter_hasDerivAt (hpole β hβ)
  · exact hf0
  · simp [mobius]
theorem mobius_denominator_ne_zero_of_norm_lt (β w : ℂ)
    (hβ : ‖β‖ < 1 / (‖w‖ + 1)) : 1 - β * w ≠ 0 := by
  have H := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp hβ
  have hnorm : ‖β * w‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg β]
  intro he
  have hm : β * w = 1 := (sub_eq_zero.mp he).symm
  rw [hm, norm_one] at hnorm
  exact lt_irrefl _ hnorm
theorem exists_local_mobius_lift (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
        (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
        (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = mobius β (p.eval z)) := by
  obtain ⟨r, hr, F, hF0, hF, hder⟩ := exists_local_polynomial_flow n hn (X ^ 2) p hp hd hc
  refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
  · intro z
    obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := exists_local_source_trajectory n hn (X ^ 2) F r hr
      (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) hder z
    let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρs : ρ ≤ s := min_le_left _ _
    have hρr : ρ ≤ r := hρs.trans hsr
    have heval (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
        HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
      have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
      have hdeg : ∀ᶠ t in 𝓝 β, (F t).natDegree = n :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
      simpa only [eval_pow, eval_X] using polynomial_source_flow_eval F φ (X ^ 2) β n hn
        hdeg (fun j => hder j β hb) (hφ β (ball_subset_ball hρs hβ))
    refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
    · intro β hβ
      simpa only [pow_comp, X_comp, deformationQuotient] using
        hφ β (ball_subset_ball hρs hβ)
    · apply riccati_solution_eq_mobius (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ heval
      · simp only [hF0, hφ0]
      · intro β hβ
        apply mobius_denominator_ne_zero_of_norm_lt
        have H : ‖β‖ < ρ := by simpa using hβ
        exact H.trans_le (min_le_right _ _)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem analytic_targetQuotient_derivative_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).derivative.eval x.2) Set.univ := by
  have H := analytic_universal_eval n (universalTargetQuotient n G).derivative
  simpa only [← derivative_map, universalTargetQuotient_specialize n hn G] using H
end EHP
end
section
open Polynomial
namespace EHP
theorem polynomial_iterate_derivative_add (m : ℕ) (p q : ℂ[X]) :
    Polynomial.derivative^[m] (p + q) =
      Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]
theorem iterate_derivative_mul_eval_two (p q : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j < m - 1, (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p * q)).eval z =
      (Polynomial.derivative^[m] p).eval z * q.eval z +
        (m : ℂ) * (Polynomial.derivative^[m - 1] p).eval z * q.derivative.eval z := by
  classical
  rw [iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  rw [← Finset.sum_subset hs]
  · simp [Function.iterate_zero_apply, Function.iterate_one, mul_assoc]
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj2 : 2 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    rw [hp (m - j) (by omega)]
    simp
theorem iterate_derivative_sq_eval (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p ^ 2)).eval z =
      2 * p.eval z * (Polynomial.derivative^[m] p).eval z := by
  classical
  rw [pow_two, iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp
  rw [← Finset.sum_subset hs]
  · simp only [Finset.sum_pair (by omega : (0 : ℕ) ≠ m), Nat.choose_zero_right,
      Nat.sub_zero, Function.iterate_zero_apply, Nat.cast_one, one_mul,
      Nat.choose_self, Nat.sub_self, eval_one]
    ring
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj0 : j ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.1
    have hjne : j ≠ m := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.2
    rw [hp j (by omega) (by omega)]
    simp
theorem deformation_jet_algebra (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (deformationRemainder p)).eval z +
        (Polynomial.derivative^[m + 1] p).eval z * (deformationQuotient p).eval z =
      (2 * p.eval z - (m : ℂ) * (deformationQuotient p).derivative.eval z) *
        (Polynomial.derivative^[m] p).eval z := by
  have H := congrArg (fun q : ℂ[X] => (Polynomial.derivative^[m] q).eval z)
    (deformation_division p)
  rw [polynomial_iterate_derivative_add, eval_add,
    iterate_derivative_sq_eval p z m hm hp,
    iterate_derivative_mul_eval_two p.derivative (deformationQuotient p) z m hm] at H
  · have he (j : ℕ) : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he m, he (m - 1), Nat.sub_add_cancel hm] at H
    linear_combination -H
  · intro j hj
    have he : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he]
    exact hp (j + 1) (by omega) (by omega)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem polynomial_family_jet_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N m : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((Polynomial.derivative^[m] R).eval (φ β) +
        (Polynomial.derivative^[m + 1] (F β)).eval (φ β) * φ') β := by
  have hN' : ∀ᶠ t in 𝓝 β, (Polynomial.derivative^[m] (F t)).natDegree < N := by
    filter_upwards [hN] with t ht
    exact (natDegree_iterate_derivative (F t) m).trans_lt ((Nat.sub_le _ _).trans_lt ht)
  have hR' : (Polynomial.derivative^[m] R).natDegree < N :=
    (natDegree_iterate_derivative R m).trans_lt ((Nat.sub_le _ _).trans_lt hR)
  have hcoeff (j : ℕ) : HasDerivAt
      (fun t => (Polynomial.derivative^[m] (F t)).coeff j)
      ((Polynomial.derivative^[m] R).coeff j) β := by
    simpa only [coeff_iterate_derivative, nsmul_eq_mul] using!
      (hF (j + m)).const_mul ((j + m).descFactorial m : ℂ)
  have H := polynomial_family_eval_hasDerivAt (fun t => Polynomial.derivative^[m] (F t))
    (Polynomial.derivative^[m] R) φ φ' β N hN' hR' (fun j _ => hcoeff j) hφ
  simpa only [Function.iterate_succ_apply'] using H
theorem deformation_jet_hasDerivAt (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (β : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (hlower : ∀ j, 1 ≤ j → j < m →
      (Polynomial.derivative^[j] (F β)).eval (φ β) = 0) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((2 * (F β).eval (φ β) - (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) *
        (Polynomial.derivative^[m] (F β)).eval (φ β)) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (deformationRemainder (F β)).natDegree < n + 1 := by
    have H := deformationRemainder_natDegree_lt (F β) (by omega)
    omega
  have H := polynomial_family_jet_hasDerivAt F (deformationRemainder (F β)) φ _ β (n + 1) m
    (hdegree.mono (fun t ht => by omega)) hR hF hφ
  rwa [deformation_jet_algebra (F β) (φ β) m hm hlower] at H
theorem critical_jets_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (M : ℕ) (hinit : ∀ j, 1 ≤ j → j ≤ M →
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0) :
    ∀ m, 1 ≤ m → m ≤ M → ∀ β ∈ U,
      (Polynomial.derivative^[m] (F β)).eval (φ β) = 0 := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hφa : AnalyticOnNhd ℂ φ U :=
    (show DifferentiableOn ℂ φ U from
      fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have heval : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
    have H := (analytic_universal_eval n (universalMonic n)).comp (ha.prod hφa)
      (Set.mapsTo_univ _ _)
    simp only [universalMonic_specialize] at H
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (monicFromCoefficients n (a β)).eval (φ β) = (F β).eval (φ β)
    rw [haeq β hβ]
  have hQ : AnalyticOnNhd ℂ
      (fun β => (deformationQuotient (F β)).derivative.eval (φ β)) U := by
    have H := (analytic_targetQuotient_derivative_eval n (by omega) (X ^ 2)).comp
      (ha.prod hφa) (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change ((X ^ 2).comp (monicFromCoefficients n (a β)) /
      (monicFromCoefficients n (a β)).derivative).derivative.eval (φ β) = _
    simp only [haeq β hβ, pow_comp, X_comp, deformationQuotient]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hMm
    have hA : AnalyticAt ℂ
        (fun β => 2 * (F β).eval (φ β) -
          (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) 0 :=
      ((analyticOnNhd_const.mul heval).sub (analyticOnNhd_const.mul hQ)) 0 h0
    apply holomorphic_linear_ode_zero _ _ U hU hUc h0 hA _ (hinit m hm hMm)
    intro β hβ
    exact deformation_jet_hasDerivAt n hn F φ β m hm
      (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
      (fun j => hder j β hβ) (hφ β hβ)
      (fun j hj hjm => ih j hjm hj (by omega) β hβ)
end EHP
end
section
open Polynomial
namespace EHP
theorem critical_multiplicity_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
    ∀ β ∈ U, (F 0).derivative.rootMultiplicity (φ 0) ≤
      (F β).derivative.rootMultiplicity (φ β) := by
  let M := (F 0).derivative.rootMultiplicity (φ 0)
  have hinit (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0 := by
    have H := isRoot_iterate_derivative_of_lt_rootMultiplicity
      (p := (F 0).derivative) (t := φ 0) (n := j - 1) (by dsimp [M] at hjM; omega)
    change (Polynomial.derivative^[j - 1] (F 0).derivative).eval (φ 0) = 0 at H
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at H
    exact H
  have H := critical_jets_along_source_trajectory n hn F φ U hU hUc h0 hF hder hφ M hinit
  intro β hβ
  by_cases hM : M = 0
  · change M ≤ _
    simp only [hM, Nat.zero_le]
  · have hneq : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by
      rw [(hF β hβ).2]
      omega)
    have Hmult := lt_rootMultiplicity_of_isRoot_iterate_derivative
      (p := (F β).derivative) (t := φ β) (n := M - 1) hneq (fun j hj => by
        change (Polynomial.derivative^[j] (F β).derivative).eval (φ β) = 0
        rw [← Function.iterate_succ_apply]
        exact H (j + 1) (by omega) (by omega) β hβ)
    change M ≤ _
    omega
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem roots_map_of_multiplicity_bounds (p q : ℂ[X]) (f : ℂ → ℂ)
    (hd : p.natDegree = q.natDegree)
    (hinj : Set.InjOn f {z | z ∈ p.roots})
    (hm : ∀ z ∈ p.roots, p.rootMultiplicity z ≤ q.rootMultiplicity (f z)) :
    p.roots.map f = q.roots := by
  classical
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro w
    by_cases hw : w ∈ p.roots.map f
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      rw [Multiset.count_map_eq_count f p.roots hinj z hz, count_roots, count_roots]
      exact hm z hz
    · simp only [Multiset.count_eq_zero_of_notMem hw, Nat.zero_le]
  · rw [Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hd]
theorem finite_trajectories_eventually_injective (S : Finset ℂ) (φ : ℂ → ℂ → ℂ)
    (hinit : ∀ z ∈ S, φ z 0 = z) (hcont : ∀ z ∈ S, ContinuousAt (φ z) 0) :
    ∀ᶠ β in 𝓝 (0 : ℂ), Set.InjOn (fun z => φ z β) (S : Set ℂ) := by
  classical
  have H : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, ∀ w ∈ S, φ z β = φ w β → z = w := by
    apply (eventually_all_finset S).mpr
    intro z hz
    apply (eventually_all_finset S).mpr
    intro w hw
    by_cases hzw : z = w
    · exact Eventually.of_forall (fun _ _ => hzw)
    · have Hne := ((hcont z hz).ne_iff_eventually_ne (hcont w hw)).mp
        (by simpa only [hinit z hz, hinit w hw] using hzw)
      filter_upwards [Hne] with β hβ
      exact fun h => False.elim (hβ h)
  exact H
theorem exists_local_mobius_critical_values (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ᶠ β in 𝓝 (0 : ℂ),
        (F β).derivative.roots.map (F β).eval =
          p.derivative.roots.map (fun z => mobius β (p.eval z)) := by
  classical
  obtain ⟨r, hr, F, hF0, hF, hder, hsource⟩ := exists_local_mobius_lift n hn p hp hd hc
  choose ρ hρ hρr φ hφ0 hφ hcomp using hsource
  let S := p.derivative.roots.toFinset
  have hcont (z : ℂ) : ContinuousAt (φ z) 0 := (hφ z 0 (mem_ball_self (hρ z))).continuousAt
  have hinj := finite_trajectories_eventually_injective S φ
    (fun z _ => hφ0 z) (fun z _ => hcont z)
  have hballs : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, β ∈ ball (0 : ℂ) (ρ z) :=
    (eventually_all_finset S).mpr (fun z _ => ball_mem_nhds (0 : ℂ) (hρ z))
  refine ⟨r, hr, F, hF0, hF, hder, ?_⟩
  filter_upwards [hinj, hballs, ball_mem_nhds (0 : ℂ) hr] with β hinjβ hballsβ hβ
  have hm (z : ℂ) (hz : z ∈ p.derivative.roots) :
      p.derivative.rootMultiplicity z ≤ (F β).derivative.rootMultiplicity (φ z β) := by
    have H := critical_multiplicity_along_source_trajectory n hn F (φ z)
      (ball (0 : ℂ) (ρ z)) isOpen_ball (convex_ball (0 : ℂ) (ρ z)).isPreconnected
      (mem_ball_self (hρ z))
      (fun t ht => ⟨(hF t (ball_subset_ball (hρr z) ht)).1,
        (hF t (ball_subset_ball (hρr z) ht)).2.1⟩)
      (fun j t ht => hder j t (ball_subset_ball (hρr z) ht)) (hφ z)
      β (hballsβ z (by simpa [S] using hz))
    simpa only [hF0, hφ0 z] using H
  have hmap := roots_map_of_multiplicity_bounds p.derivative (F β).derivative
    (fun z => φ z β) (by rw [natDegree_derivative, natDegree_derivative, hd, (hF β hβ).2.1])
    (by simpa only [S, Multiset.coe_toFinset] using hinjβ) hm
  rw [← hmap, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro z hz
  exact hcomp z β (hballsβ z (by simpa [S] using hz))
end EHP
end
section
open Polynomial
namespace EHP
def universalCriticalResultant (n : ℕ) (w : ℂ) : MvPolynomial (Fin n) ℂ :=
  Polynomial.resultant (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n
def criticalResultant (n : ℕ) (p : ℂ[X]) (w : ℂ) : ℂ :=
  Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n
theorem universalCriticalResultant_specialize (n : ℕ) (a : Fin n → ℂ) (w : ℂ) :
    MvPolynomial.eval a (universalCriticalResultant n w) =
      criticalResultant n (monicFromCoefficients n a) w := by
  have h₁ := universalNormalizedDerivative_specialize n a
  have h₂ : (universalMonic n - C (MvPolynomial.C w)).map (MvPolynomial.eval a) =
      monicFromCoefficients n a - C w := by
    rw [Polynomial.map_sub, universalMonic_specialize, Polynomial.map_C, MvPolynomial.eval_C]
  exact (resultant_map_map (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n (MvPolynomial.eval a)).symm.trans
      (congrArg₂ (fun f g : ℂ[X] => Polynomial.resultant f g (n - 1) n) h₁ h₂)
theorem analytic_criticalResultant (n : ℕ) (w : ℂ) :
    AnalyticOnNhd ℂ (fun a : Fin n → ℂ => criticalResultant n (monicFromCoefficients n a) w)
      Set.univ := by
  simpa only [universalCriticalResultant_specialize] using
    AnalyticOnNhd.eval_mvPolynomial (universalCriticalResultant n w)
theorem criticalResultant_eq_product (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
    criticalResultant n p w =
      (p.derivative.roots.map (fun z => p.eval z - w)).prod := by
  have hn0 : 0 < p.natDegree := by omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm : C (n : ℂ)⁻¹ * p.derivative = normalizedDerivative p := by
    simp only [normalizedDerivative, hd]
  have hdegree : (p - C w).natDegree ≤ n := by
    simpa only [hd, natDegree_C, Nat.max_zero] using natDegree_sub_le p (C w)
  have H := resultant_eq_prod_eval (normalizedDerivative p) (p - C w) n hdegree
    (IsAlgClosed.splits _)
  rw [normalizedDerivative_natDegree p hn0, hd,
    (normalizedDerivative_monic p hp hn0).leadingCoeff, one_pow, one_mul] at H
  change Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n = _
  rw [hnorm, H]
  simp only [normalizedDerivative, hd, roots_C_mul _ (inv_ne_zero hnc),
    eval_sub, eval_C]
theorem criticalResultant_eq_zero_of_critical (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (z : ℂ) (hz : IsCriticalPoint p z) :
    criticalResultant n p (p.eval z) = 0 := by
  rw [criticalResultant_eq_product n (by omega) p hp hd]
  apply Multiset.prod_eq_zero
  apply Multiset.mem_map.mpr
  exact ⟨z, (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hz, sub_self _⟩
end EHP
end
section
open Polynomial
namespace EHP
theorem polynomial_flows_unique (n : ℕ) (hn : 1 ≤ n) (G : ℂ[X])
    (F H : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hH : ∀ β ∈ U, (H β).Monic ∧ (H β).natDegree = n)
    (hdF : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hdH : ∀ j β, β ∈ U → HasDerivAt (fun t => (H t).coeff j)
      ((targetRemainder G (H β)).coeff j) β)
    (hinit : F 0 = H 0) : Set.EqOn F H U := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  let b : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (H β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have hbeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (b β) = H β :=
    monicFromCoefficients_toFn_of_degree (H β) n (hH β hβ).1 (hH β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hdF j β hβ
  have hb (β : ℂ) (hβ : β ∈ U) : HasDerivAt b (targetVectorField n G (b β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, hbeq β hβ] using! hdH j β hβ
  have hba : b 0 = a 0 := by simp only [a, b, hinit]
  have heq := holomorphic_ode_unique (targetVectorField n G) (a 0)
    (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
    a b U hU hUc h0 ha hb rfl hba
  intro β hβ
  rw [← haeq β hβ, ← hbeq β hβ, heq hβ]
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem analytic_multiset_product (s : Multiset ℂ) (f : ℂ → ℂ → ℂ) (U : Set ℂ)
    (hf : ∀ z ∈ s, AnalyticOnNhd ℂ (f z) U) :
    AnalyticOnNhd ℂ (fun β => (s.map (fun z => f z β)).prod) U := by
  induction s using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U)
  | @cons z s ih =>
    have hz := hf z (Multiset.mem_cons_self _ _)
    have hs := ih (fun w hw => hf w (Multiset.mem_cons_of_mem hw))
    simpa only [Multiset.map_cons, Multiset.prod_cons] using! hz.mul hs
theorem mobius_flow_local_critical_values (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β) :
    ∀ᶠ β in 𝓝 (0 : ℂ), (F β).derivative.roots.map (F β).eval =
      (F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z)) := by
  obtain ⟨r, hr, H, hH0, hH, hdH, hcv⟩ := exists_local_mobius_critical_values n hn
    (F 0) (hF 0 h0).1 (hF 0 h0).2 hcenter
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let ρ : ℝ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  have hsubr : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hsubU : ball (0 : ℂ) ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
  have heq := polynomial_flows_unique n (by omega) (X ^ 2) F H
    (ball (0 : ℂ) ρ) isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    (fun β hβ => hF β (hsubU hβ))
    (fun β hβ => ⟨(hH β (hsubr hβ)).1, (hH β (hsubr hβ)).2.1⟩)
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hder j β (hsubU hβ)))
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hdH j β (hsubr hβ))) hH0.symm
  filter_upwards [hcv, ball_mem_nhds (0 : ℂ) hρ] with β hcvβ hβ
  rw [heq hβ]
  exact hcvβ
theorem mobius_flow_critical_resultant (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (w : ℂ) :
    ∀ β ∈ U, criticalResultant n (F β) w =
      ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hl : AnalyticOnNhd ℂ (fun β => criticalResultant n (F β) w) U := by
    have H := (analytic_criticalResultant n w).comp ha (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change criticalResultant n (monicFromCoefficients n (a β)) w = _
    rw [haeq β hβ]
  have hr : AnalyticOnNhd ℂ
      (fun β => ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod) U := by
    apply analytic_multiset_product
    intro z hz
    apply AnalyticOnNhd.sub _ analyticOnNhd_const
    exact (show DifferentiableOn ℂ (fun β => mobius β ((F 0).eval z)) U from
      fun β hβ => (mobius_parameter_hasDerivAt (hpole β hβ z hz)).differentiableAt.differentiableWithinAt
      ).analyticOnNhd hU
  apply hl.eqOn_of_preconnected_of_eventuallyEq hr hUc h0
  have hcv := mobius_flow_local_critical_values n hn F U hU h0 hF hcenter hder
  filter_upwards [hcv, hU.mem_nhds h0] with β hcvβ hβ
  rw [criticalResultant_eq_product n (by omega) (F β) (hF β hβ).1 (hF β hβ).2]
  have H := congrArg (fun s : Multiset ℂ => (s.map (fun v => v - w)).prod) hcvβ
  simpa only [Multiset.map_map, Function.comp_apply] using H
theorem critical_value_of_mobius_flow (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (β : ℂ) (hβ : β ∈ U) (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) :
    ∃ z, IsCriticalPoint (F 0) z ∧ (F β).eval ζ = mobius β ((F 0).eval z) := by
  have H := mobius_flow_critical_resultant n hn F U hU hUc h0 hF hcenter hder hpole
    ((F β).eval ζ) β hβ
  rw [criticalResultant_eq_zero_of_critical n hn (F β) (hF β hβ).1 (hF β hβ).2 ζ hζ] at H
  obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
  refine ⟨z, (mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega))).mp hz, ?_⟩
  exact (sub_eq_zero.mp he).symm
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E] [ProperSpace E]
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem analytic_polynomial_lift_of_regular (P : ℂ[X]) (f g : ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : AnalyticOnNhd ℂ g U) (hcomp : ∀ z ∈ U, P.eval (f z) = g z)
    (hregular : ∀ z ∈ U, P.derivative.eval (f z) ≠ 0) : AnalyticOnNhd ℂ f U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) (hregular z hz)
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz]
    exact (hp.to_localInverse (hregular z hz)).hasDerivAt.differentiableAt
  have he : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz)).tendsto.eventually
      (hp.eventually_left_inverse (hregular z hz))
    filter_upwards [H, hU.mem_nhds hz] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact ((hinv.comp z (hg z hz).differentiableAt).congr_of_eventuallyEq he).differentiableWithinAt
theorem exists_normalized_analytic_square_root (J : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hne : ∀ β ∈ ball (0 : ℂ) R, J β ≠ 0) (hJ0 : J 0 = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖J β‖ := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have : ContractibleSpace (ball (0 : ℂ) R) := contractibleSpace_ball hR
    change SimplyConnectedSpace (ball (0 : ℂ) R)
    exact inferInstance
  obtain ⟨g, hgc, hgp⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball hJ.continuousOn
    (by rintro ⟨β, hβ, he⟩; exact hne β hβ he) (by norm_num : (2 : ℕ) ≠ 0)
  have hg0p : g 0 ^ 2 = 1 := by rw [hgp, hJ0]
  have hgn (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : g β ≠ 0 := by
    intro he
    have H := hgp β
    simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at H
    exact hne β hβ H.symm
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
    apply analytic_polynomial_lift_of_regular (X ^ 2) g J _ isOpen_ball hgc hJ
    · intro β _
      simpa only [eval_pow, eval_X] using hgp β
    · intro β hβ
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hgn β hβ)
  refine ⟨fun β => g β / g 0, div_self (hgn 0 h0), hga.div_const (c := g 0), ?_⟩
  intro β hβ
  have hp : (g β / g 0) ^ 2 = J β := by rw [div_pow, hgp, hg0p, div_one]
  refine ⟨hp, div_ne_zero (hgn β hβ) (hgn 0 h0), ?_⟩
  rw [← norm_pow, hp]
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
def exteriorJacobian (g : ℂ → ℂ) (t : ℂ) : ℂ := g t - t * deriv g t
theorem exteriorJacobian_analytic (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (exteriorJacobian g) (ball (0 : ℂ) 1) := by
  intro t ht
  exact (hg t ht).sub (analyticAt_id.mul (hg t ht).deriv)
theorem inverseFromMultiplier_hasDerivAt (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (w : ℂ) (hw : 1 < ‖w‖) :
    HasDerivAt (inverseFromMultiplier g) (exteriorJacobian g w⁻¹) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have hd := (hasDerivAt_id w).mul ((hg _ ht).differentiableAt.hasDerivAt.comp w
    (hasDerivAt_inv hw0))
  convert! hd using 1
  simp only [exteriorJacobian, Function.comp_apply, one_mul, id_eq]
  field_simp
  ring
theorem exteriorJacobian_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : exteriorJacobian g t ≠ 0 := by
  by_cases ht0 : t = 0
  · simp [ht0, exteriorJacobian, hg0]
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have htn1 : ‖t‖ < 1 := by simpa only [mem_ball, dist_zero_right] using ht
  have hw : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ htn).mpr htn1
  have hcomp := (p.hasDerivAt (inverseFromMultiplier g t⁻¹)).comp t⁻¹
    (inverseFromMultiplier_hasDerivAt g hga t⁻¹ hw)
  have he : (fun w => p.eval (inverseFromMultiplier g w)) =ᶠ[𝓝 t⁻¹]
      (fun w : ℂ => w ^ p.natDegree) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with w hw
    exact inverseFromMultiplier_power p g hg w hw
  have hd := hcomp.unique (((hasDerivAt_id t⁻¹).pow p.natDegree).congr_of_eventuallyEq he)
  simp only [Function.comp_def, inv_inv, mul_one] at hd
  intro hzero
  rw [hzero, mul_zero] at hd
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    (pow_ne_zero (p.natDegree - 1) (inv_ne_zero ht0))) hd.symm
theorem exteriorJacobian_hasDerivAt_zero (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) : HasDerivAt (exteriorJacobian g) 0 0 := by
  convert! hg.differentiableAt.hasDerivAt.sub
    ((hasDerivAt_id (0 : ℂ)).mul hg.deriv.differentiableAt.hasDerivAt) using 1
  simp
theorem exists_exterior_jacobian_square_root (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        H t ^ 2 = exteriorJacobian g t ∧ H t ≠ 0 ∧ ‖H t‖ ^ 2 = ‖exteriorJacobian g t‖ := by
  obtain ⟨H, hH0, hHa, hH⟩ := exists_normalized_analytic_square_root (exteriorJacobian g) 1
    zero_lt_one (exteriorJacobian_analytic g hga)
    (exteriorJacobian_ne_zero p hn g hg0 hga hg) (by simp [exteriorJacobian, hg0])
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have he : (fun t => H t ^ 2) =ᶠ[𝓝 0] exteriorJacobian g := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    exact (hH t ht).1
  have hd := ((hHa 0 h0).differentiableAt.hasDerivAt.pow 2).unique
    ((exteriorJacobian_hasDerivAt_zero g (hga 0 h0)).congr_of_eventuallyEq he)
  have hH1 : deriv H 0 = 0 := by
    simp only [hH0, Nat.cast_ofNat, pow_one, mul_one] at hd
    linear_combination (1 / 2 : ℂ) * hd
  exact ⟨H, hH0, hH1, hHa, hH⟩
end EHP
end
section
open MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem map_imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S) (hfm : Measurable f) :
    Measure.map f (imageLengthMeasure f S) = (μH[1] : Measure ℂ).restrict (f '' S) := by
  ext A hA
  rw [Measure.map_apply hfm hA,
    imageLengthMeasure_apply f S hS hf hinj (f ⁻¹' A) (hfm hA),
    Measure.restrict_apply hA]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩
    exact ⟨hxA, x, hxS, rfl⟩
  · rintro ⟨hyA, x, hxS, rfl⟩
    exact ⟨x, ⟨hyA, hxS⟩, rfl⟩
theorem weighted_hausdorff_image (f df : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hinj : Set.InjOn f S)
    (hfm : Measurable f) (hdfc : ContinuousOn df S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  rw [← map_imageLengthMeasure f S hS hf hinj hfm, lintegral_map hg hfm,
    imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf]
  have hdmeas : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
      ((μH[1] : Measure ℂ).restrict S) := hdfc.enorm.aemeasurable hS.measurableSet
  exact lintegral_withDensity_eq_lintegral_mul₀ hdmeas ((hg.comp hfm).aemeasurable)
end EHP
end
section
open Polynomial Topology Filter
open scoped Topology
namespace EHP
theorem polynomial_isLocalHomeomorphOn_regular (p : ℂ[X]) :
    IsLocalHomeomorphOn p.eval (p.eval ⁻¹' (criticalValues p)ᶜ) := by
  intro z hz
  have hd : p.derivative.eval z ≠ 0 := by
    intro hzero
    exact hz ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  exact ⟨hf.toOpenPartialHomeomorph p.eval, hf.mem_toOpenPartialHomeomorph_source, rfl⟩
theorem polynomial_isCoveringMapOn_regular (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCoveringMapOn p.eval (criticalValues p)ᶜ := by
  have hclosed := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isClosedMap
  apply hclosed.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w hw
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  · exact polynomial_isLocalHomeomorphOn_regular p
end EHP
end
section
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology
namespace EHP
def inverseSpeed (p : ℂ[X]) (w : ℂ) : ℝ≥0∞ :=
  ∑' z : p.eval ⁻¹' {w}, (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹
section Branches
variable {I : Type*} [TopologicalSpace I] (p : ℂ[X]) (e : Bundle.Trivialization I p.eval)
def inverseBranch (i : I) (w : ℂ) : ℂ := e.toOpenPartialHomeomorph.symm (w, i)
theorem eval_inverseBranch (i : I) (w : ℂ) (hw : w ∈ e.baseSet) :
    p.eval (inverseBranch p e i w) = w := e.proj_symm_apply' hw
theorem inverseBranch_injOn (i : I) : Set.InjOn (inverseBranch p e i) e.baseSet := by
  intro w hw v hv heq
  simpa only [eval_inverseBranch p e i w hw, eval_inverseBranch p e i v hv]
    using congrArg p.eval heq
theorem inverseBranch_hasStrictDerivAt (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt (inverseBranch p e i)
      (p.derivative.eval (inverseBranch p e i w))⁻¹ w := by
  apply (p.hasStrictDerivAt (inverseBranch p e i w)).of_local_left_inverse
    (e.continuousAt_symm_prodMk_left hw)
  · intro hzero
    exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
  · filter_upwards [e.open_baseSet.mem_nhds hw] with v hv
    exact eval_inverseBranch p e i v hv
theorem inverseBranch_derivative_ne_zero (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    (p.derivative.eval (inverseBranch p e i w))⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro hzero
  exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
theorem preimage_eq_iUnion_inverseBranch (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    p.eval ⁻¹' S = ⋃ i : I, inverseBranch p e i '' S := by
  ext z
  constructor
  · intro hz
    refine Set.mem_iUnion.mpr ⟨(e z).2, p.eval z, hz, ?_⟩
    exact e.symm_apply_mk_proj (e.mem_source.mpr (hS hz))
  · intro hz
    obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
    simpa only [Set.mem_preimage, eval_inverseBranch p e i w (hS hw)] using hw
theorem inverseBranch_images_pairwiseDisjoint (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    Pairwise (fun i j : I => Disjoint (inverseBranch p e i '' S) (inverseBranch p e j '' S)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
  have h := congrArg e heq
  change e (e.toOpenPartialHomeomorph.symm (v, j)) =
    e (e.toOpenPartialHomeomorph.symm (w, i)) at h
  rw [e.apply_symm_apply' (hS hv), e.apply_symm_apply' (hS hw)] at h
  exact hij (congrArg Prod.snd h).symm
theorem inverseSpeed_eq_tsum_branches (w : ℂ) (hw : w ∈ e.baseSet) :
    inverseSpeed p w =
      ∑' i : I, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹ := by
  exact ((e.preimageSingletonHomeomorph hw).toEquiv.symm.tsum_eq
    (fun z : p.eval ⁻¹' {w} => (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹)).symm
end Branches
theorem measurableSet_image_inter_compact (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) : MeasurableSet (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  have himage : (fun z : S => f z) '' (Subtype.val ⁻¹' A) = f '' (A ∩ S) := by
    ext z
    constructor
    · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
      exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
    · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
      exact ⟨⟨w, hwS⟩, hwA, rfl⟩
  rw [← himage]
  exact hemb.measurableSet_image' (measurable_subtype_coe hA)
theorem inverse_length_inter_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ S)) =
      ∫⁻ w in A ∩ S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' (A ∩ S)) =
      ∫⁻ w in A ∩ S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_inter_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw)) A hA]
    apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw.2 ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw.2)⟩
    dsimp only
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e (A ∩ S) (Set.inter_subset_right.trans hbase),
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e (A ∩ S)
      (Set.inter_subset_right.trans hbase))
      (fun i => measurableSet_image_inter_compact _ S hS (hcont i)
        ((inverseBranch_injOn p e i).mono hbase) A hA)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw.2)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) (A ∩ S) :=
      p.derivative.continuous.comp_continuousOn ((hcont i).mono Set.inter_subset_right)
    exact hc.enorm.inv.aemeasurable (hA.inter hS.measurableSet)
end EHP
end
section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
def inverseImageLengthMeasure (p : ℂ[X]) (K : Set ℂ) : Measure ℂ :=
  Measure.map p.eval ((μH[1] : Measure ℂ).restrict (p.eval ⁻¹' K))
theorem inverseImageLengthMeasure_apply (p : ℂ[X]) (K A : Set ℂ)
    (hA : MeasurableSet A) :
    inverseImageLengthMeasure p K A = μH[1] (p.eval ⁻¹' (A ∩ K)) := by
  rw [inverseImageLengthMeasure, Measure.map_apply p.continuous.measurable hA,
    Measure.restrict_apply (p.continuous.measurable hA), Set.preimage_inter]
theorem measure_restrict_eq_of_locally_eq (μ ν : Measure ℂ) (S : Set ℂ)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ⊆ S ∧ μ.restrict U = ν.restrict U) :
    μ.restrict S = ν.restrict S := by
  choose U hU hsub heq using h
  obtain ⟨T, hTcount, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  have hUnion : (⋃ x ∈ T, U x.1 x.2) = S := by
    apply Set.Subset.antisymm _ hcover
    exact Set.iUnion₂_subset fun x _ => hsub x.1 x.2
  rw [← hUnion]
  exact (Measure.restrict_biUnion_congr hTcount).mpr (fun x hx => heq x.1 x.2)
theorem critical_fibers_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (p.eval ⁻¹' criticalValues p).Finite := by
  apply (criticalValues_finite p hn).preimage'
  intro w hw
  change Set.Finite {z : ℂ | p.eval z = w}
  exact fiber_finite p hn w
theorem inverseSpeed_continuousAt (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : ContinuousAt (inverseSpeed p) w := by
  classical
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hcont (i : p.eval ⁻¹' {w}) : ContinuousAt
      (fun v => (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    (p.derivative.continuous.continuousAt.comp (e.continuousAt_symm_prodMk_left he)).enorm.inv
  have hsum : ContinuousAt
      (fun v => ∑ i : p.eval ⁻¹' {w},
        (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    tendsto_finsetSum _ (fun i _ => hcont i)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with v hv
  simpa only [tsum_fintype] using inverseSpeed_eq_tsum_branches p e v hv
theorem inverseSpeed_measurable (p : ℂ[X]) (hn : 0 < p.natDegree) :
    Measurable (inverseSpeed p) := by
  have hc : ContinuousOn (inverseSpeed p) (criticalValues p)ᶜ :=
    fun w hw => (inverseSpeed_continuousAt p hn w hw).continuousWithinAt
  apply hc.measurable_of_countable_compl
  simpa only [compl_compl] using (criticalValues_finite p hn).countable
theorem inverseImageLengthMeasure_regular (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    (inverseImageLengthMeasure p K).restrict (criticalValues p)ᶜ =
      (((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)).restrict
        (criticalValues p)ᶜ := by
  apply measure_restrict_eq_of_locally_eq
  intro w hw
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hnhds : e.baseSet ∩ (criticalValues p)ᶜ ∈ 𝓝 w :=
    Filter.inter_mem (e.open_baseSet.mem_nhds he)
      ((criticalValues_finite p hn).isClosed.isOpen_compl.mem_nhds hw)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  refine ⟨closedBall w r, closedBall_mem_nhds w hr,
    fun z hz => (hball hz).2, ?_⟩
  ext A hA
  rw [Measure.restrict_apply hA,
    inverseImageLengthMeasure_apply p K (A ∩ closedBall w r)
      (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_apply hA,
    withDensity_apply _ (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_restrict (hA.inter isClosed_closedBall.measurableSet), Set.inter_assoc]
  exact inverse_length_inter_in_trivialization p e (closedBall w r ∩ K)
    ((isCompact_closedBall w r).inter hK)
    ((measure_mono Set.inter_subset_right).trans_lt hfinite)
    (fun z hz => (hball hz.1).1) (fun z hz => (hball hz.1).2) A hA
theorem inverseImageLengthMeasure_eq_withDensity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    inverseImageLengthMeasure p K =
      ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let ν := inverseImageLengthMeasure p K
  let ρ := ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)
  have hCV := (criticalValues_finite p hn).measurableSet
  have hnullν : ν (criticalValues p) = 0 := by
    rw [inverseImageLengthMeasure_apply p K _ hCV]
    exact measure_mono_null (Set.preimage_mono Set.inter_subset_left)
      ((critical_fibers_finite p hn).measure_zero _)
  have hnullρ : ρ (criticalValues p) = 0 := by
    rw [withDensity_apply _ hCV, Measure.restrict_restrict hCV]
    have hnull : μH[1] (criticalValues p ∩ K) = 0 :=
      measure_mono_null Set.inter_subset_left ((criticalValues_finite p hn).measure_zero _)
    rw [Measure.restrict_zero_set hnull, lintegral_zero_measure]
  calc
    ν = ν.restrict (criticalValues p)ᶜ + ν.restrict (criticalValues p) :=
      (Measure.restrict_compl_add_restrict hCV).symm
    _ = ρ.restrict (criticalValues p)ᶜ + ρ.restrict (criticalValues p) := by
      rw [Measure.restrict_zero_set hnullν, Measure.restrict_zero_set hnullρ]
      exact congrArg (fun μ : Measure ℂ => μ + 0)
        (inverseImageLengthMeasure_regular p hn K hK hfinite)
    _ = ρ := Measure.restrict_compl_add_restrict hCV
theorem inverse_length_compact (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    μH[1] (p.eval ⁻¹' K) = ∫⁻ w in K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ Set.univ)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K Set.univ MeasurableSet.univ,
    Set.univ_inter, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem map_ofReal_restrict (S : Set ℝ) :
    Measure.map Complex.ofReal (volume.restrict S) =
      (μH[1] : Measure ℂ).restrict (Complex.ofReal '' S) := by
  ext A hA
  rw [Measure.map_apply Complex.continuous_ofReal.measurable hA,
    Measure.restrict_apply (Complex.continuous_ofReal.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real]
  rw [← Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩
theorem lintegral_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b),
      g w ∂(μH[1] : Measure ℂ) =
        ∫⁻ t in Set.Icc a b, g (Complex.exp (t * Complex.I)) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] S < ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
  have hinj : Set.InjOn f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero hdist heq')
  have hfm : Measurable f := by fun_prop
  have hdfc : ContinuousOn df S := by fun_prop
  have h := weighted_hausdorff_image f df S hS hfinite hinj hfm hdfc
    (fun z _ => hderiv z) (fun z _ => by simp [df]) g hg
  have hsimp : ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, g (f z) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun hS.measurableSet
    intro z hz
    simp [hnorm z hz]
  rw [hsimp, ← map_ofReal_restrict (Set.Icc a b)] at h
  have hmap : (∫⁻ z : ℂ, g (f z) ∂Measure.map Complex.ofReal
      (volume.restrict (Set.Icc a b))) =
      ∫⁻ t in Set.Icc a b, g (f (t : ℂ)) :=
    lintegral_map (show Measurable (fun z => g (f z)) from hg.comp hfm)
      Complex.continuous_ofReal.measurable
  rw [hmap] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h
theorem semicircles_inter_subset :
    ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc (-Real.pi) 0) ∩
      ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc 0 Real.pi) ⊆
        ({1, -1} : Set ℂ) := by
  rintro z ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
  by_cases hdist : |s - t| < 2 * Real.pi
  · have hst : s = t := eq_of_circleMap_eq (c := (0 : ℂ)) (by norm_num : (1 : ℝ) ≠ 0) hdist
      (by simpa [circleMap] using heq.symm)
    have hs0 : s = 0 := by linarith [hs.2, ht.1]
    simp [hs0]
  · have hsπ : s = -Real.pi := by
      rw [abs_of_nonpos (by linarith [hs.2, ht.1])] at hdist
      linarith [hs.1, ht.2]
    simp [hsπ, Complex.exp_neg, Complex.exp_pi_mul_I]
theorem lintegral_unitCircle (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in sphere (0 : ℂ) 1, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Set.Icc (-Real.pi) Real.pi, g (Complex.exp (t * Complex.I)) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have hc : Continuous c := by fun_prop
  have hfull : c '' Set.Icc (-Real.pi) Real.pi = sphere 0 1 := by
    apply Set.Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      simp [c]
    · rw [← Complex.image_exp_Ioc_eq_sphere]
      exact Set.image_mono Set.Ioc_subset_Icc_self
  have hsplit : c '' Set.Icc (-Real.pi) Real.pi =
      c '' Set.Icc (-Real.pi) 0 ∪ c '' Set.Icc 0 Real.pi := by
    rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos])
      Real.pi_pos.le]
  have hdis : AEDisjoint (μH[1] : Measure ℂ)
      (c '' Set.Icc (-Real.pi) 0) (c '' Set.Icc 0 Real.pi) :=
    measure_mono_null semicircles_inter_subset (Set.toFinite ({1, -1} : Set ℂ) |>.measure_zero _)
  rw [← hfull, hsplit, Measure.restrict_union₀ hdis
    (isCompact_Icc.image hc).measurableSet.nullMeasurableSet, lintegral_add_measure]
  rw [lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg,
    lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg]
  have hdisR : AEDisjoint (volume : Measure ℝ)
      (Set.Icc (-Real.pi) 0) (Set.Icc 0 Real.pi) := by
    apply measure_mono_null (t := {0})
    · intro x hx
      exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.1)
    · exact measure_singleton 0
  rw [← lintegral_add_measure, ← Measure.restrict_union₀ hdisR
    measurableSet_Icc.nullMeasurableSet,
    Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos]) Real.pi_pos.le]
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real ENNReal NNReal
namespace EHP
theorem lintegral_unitCircle_norm_eq_average (f : ℂ → ℂ)
    (hf : ContinuousOn f (sphere (0 : ℂ) 1)) :
    ∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖f w‖ ∂(μH[1] : Measure ℂ) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun w => ‖f w‖) 0 1) := by
  classical
  let F := (sphere (0 : ℂ) 1).piecewise f (fun _ => 0)
  have hFm : Measurable F := hf.measurable_piecewise continuous_const.continuousOn
    isClosed_sphere.measurableSet
  have hF (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : F w = f w := piecewise_eq_of_mem _ _ _ hw
  have hangle (θ : ℝ) : Complex.exp (θ * Complex.I) ∈ sphere (0 : ℂ) 1 := by simp
  have hc : Continuous (fun θ : ℝ => f (Complex.exp (θ * Complex.I))) :=
    hf.comp_continuous (by fun_prop) hangle
  have hchange := lintegral_unitCircle (fun w => ENNReal.ofReal ‖F w‖)
    hFm.norm.ennreal_ofReal
  have hleft : (∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖F w‖ ∂(μH[1] : Measure ℂ)) =
      ∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖f w‖ ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun isClosed_sphere.measurableSet
    intro w hw
    dsimp only
    rw [hF w hw]
  rw [hleft] at hchange
  have hright : (∫⁻ θ in Icc (-Real.pi) Real.pi, ENNReal.ofReal ‖F (Complex.exp (θ * Complex.I))‖) =
      ∫⁻ θ in Icc (-Real.pi) Real.pi, ENNReal.ofReal ‖f (Complex.exp (θ * Complex.I))‖ := by
    apply lintegral_congr
    intro θ
    rw [hF _ (hangle θ)]
  rw [hright] at hchange
  have havg : Real.circleAverage (fun w => ‖f w‖) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖f (Complex.exp (θ * Complex.I))‖ := by
    rw [Real.circleAverage_eq_integral_add (-Real.pi)]
    rw [intervalIntegral.integral_comp_add_right (fun θ : ℝ => ‖f (circleMap 0 1 θ)‖)]
    simp only [zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring,
      smul_eq_mul, circleMap, Complex.ofReal_one, one_mul]
  rw [hchange, havg, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    ← integral_Icc_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal
    (hc.norm.integrableOn_Icc) (Filter.Eventually.of_forall fun θ => norm_nonneg _)).symm
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Real Topology BigOperators
namespace EHP
def circleFourierCoeff (f : ℂ → ℂ) (r : ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    (fun θ => f (circleMap 0 r θ)) k
theorem circle_parseval (f : ℂ → ℂ) (r : ℝ)
    (hf : ContinuousOn f (sphere (0 : ℂ) |r|)) :
    HasSum (fun k : ℤ => ‖circleFourierCoeff f r k‖ ^ 2)
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  have hlp : MemLp (fun θ => f (circleMap 0 r θ)) 2
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    apply MemLp.of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hB θ ⟨hθ.1.le, hθ.2⟩
  simpa only [circleFourierCoeff, Real.circleAverage, sub_zero]
    using hasSum_sq_fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hlp
theorem fourier_two_pi_one (θ : ℝ) :
    fourier 1 (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp
  <;> ring
theorem fourier_two_pi_nat (k : ℕ) (θ : ℝ) :
    fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) ^ k := by
  induction k with
  | zero => simp [fourier_zero]
  | succ k hk =>
      rw [Nat.cast_add, Nat.cast_one, fourier_add, hk, fourier_two_pi_one, pow_succ]
theorem circleFourierCoeff_nonneg_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k *
      Real.circleAverage (fun z => f z / z ^ k) 0 r := by
  have hphase (θ : ℝ) :
      fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) =
        (r : ℂ) ^ k / (circleMap 0 r θ) ^ k := by
    rw [fourier_neg, fourier_two_pi_nat, map_pow, ← Complex.exp_conj]
    simp only [map_mul, conj_ofReal, conj_I, circleMap, zero_add, smul_eq_mul]
    rw [mul_pow, mul_neg, Complex.exp_neg, inv_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r k =
        Real.circleAverage (fun z => ((r : ℂ) ^ k / z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = (r : ℂ) ^ k * Real.circleAverage (fun z => f z / z ^ k) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circle_cauchy_coefficient (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    Real.circleAverage (fun z => f z / z ^ k) 0 r =
      iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have he : (∮ z in C(0, r), (z - 0)⁻¹ • (f z / z ^ k)) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • f z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hz0 : z ≠ 0 := ne_of_mem_sphere hz hr.ne'
    simp only [sub_zero, smul_eq_mul, pow_succ]
    field_simp
  rw [he, hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr k]
  simp only [smul_eq_mul]
  field_simp
theorem circleFourierCoeff_eq_taylor (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
  rw [circleFourierCoeff_nonneg_formula f r hr.ne', circle_cauchy_coefficient f r hr hf]
theorem circleFourierCoeff_negative_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r (-(k : ℤ)) = ((r : ℂ) ^ k)⁻¹ *
      Real.circleAverage (fun z => z ^ k * f z) 0 r := by
  have hphase (θ : ℝ) :
      fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) =
        ((r : ℂ) ^ k)⁻¹ * (circleMap 0 r θ) ^ k := by
    rw [fourier_two_pi_nat]
    simp only [circleMap, zero_add, mul_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r (-(k : ℤ)) =
        Real.circleAverage (fun z => (((r : ℂ) ^ k)⁻¹ * z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul, neg_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = ((r : ℂ) ^ k)⁻¹ * Real.circleAverage (fun z => z ^ k * f z) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circleFourierCoeff_negative_eq_zero (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) (hk : 0 < k) :
    circleFourierCoeff f r (-(k : ℤ)) = 0 := by
  rw [circleFourierCoeff_negative_formula f r hr.ne']
  have hpoly : AnalyticOnNhd ℂ (fun z => z ^ k * f z) (closedBall (0 : ℂ) r) :=
    (analyticOnNhd_id.pow k).mul hf
  have H : Real.circleAverage (fun z => z ^ k * f z) 0 r = 0 := by
    have H := circleAverage_of_differentiable_on_off_countable
      (f := fun z => z ^ k * f z) (c := (0 : ℂ)) (R := r)
      (s := (∅ : Set ℂ)) countable_empty
      (by simpa only [abs_of_pos hr] using hpoly.continuousOn)
      (by intro z hz; exact (hpoly z (ball_subset_closedBall (by simpa only [abs_of_pos hr] using hz.1))).differentiableAt)
    simpa only [zero_pow hk.ne', zero_mul] using H
  rw [H, mul_zero]
theorem analytic_circle_parseval (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have H := (circle_parseval f r (by
    rw [abs_of_pos hr]
    exact hf.continuousOn.mono sphere_subset_closedBall)).nat_add_neg_add_one
  apply H.congr
  intro S
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by norm_cast,
    circleFourierCoeff_negative_eq_zero f r hr hf (k + 1) (by omega),
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
    circleFourierCoeff_eq_taylor f r hr hf, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  rw [← pow_mul]
  ring
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology Real BigOperators
namespace EHP
theorem square_root_circle_parseval (J H : ℂ → ℂ) (R r : ℝ) (hr : 0 < r)
    (hrR : r < R) (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) R))
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun β => ‖J β‖) 0 r) := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have he : Real.circleAverage (fun β => ‖H β‖ ^ 2) 0 r =
      Real.circleAverage (fun β => ‖J β‖) 0 r := by
    apply Real.circleAverage_congr_sphere
    intro β hβ
    have hb : β ∈ ball (0 : ℂ) R :=
      hsub (sphere_subset_closedBall (by simpa only [abs_of_pos hr] using hβ))
    dsimp only
    rw [← norm_pow, hpow β hb]
  rw [← he]
  exact analytic_circle_parseval H r hr (hH.mono hsub)
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real
namespace EHP
theorem mul_unitCircle_image (r : ℝ) (hr : 0 < r) :
    (fun z : ℂ => (r : ℂ) * z) '' sphere (0 : ℂ) 1 = sphere 0 r := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, hz1, mul_one]
  · intro hw
    have hw1 : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hw
    refine ⟨w / (r : ℂ), ?_, ?_⟩
    · simp only [mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, hw1, div_self hr.ne']
    · have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      field_simp
theorem exterior_level_length_eq_mean (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (r : ℝ) (hr : 1 < r) :
    μH[1] {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} =
      ENNReal.ofReal (2 * Real.pi * r * Real.circleAverage (fun t => ‖exteriorJacobian g t‖) 0 r⁻¹) := by
  let f : ℂ → ℂ := fun z => inverseFromMultiplier g ((r : ℂ) * z)
  let df : ℂ → ℂ := fun z => exteriorJacobian g (((r : ℂ) * z)⁻¹) * (r : ℂ)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hnorm (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖(r : ℂ) * z‖ = r := by
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hz1, mul_one]
  have hinv (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ((r : ℂ) * z)⁻¹ ∈ ball (0 : ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_inv, hnorm z hz]
    exact (inv_lt_one₀ hr0).mpr hr
  have hder (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : HasStrictDerivAt f (df z) z := by
    have hd := (inverseFromMultiplier_hasDerivAt g hga ((r : ℂ) * z)
      (by rw [hnorm z hz]; exact hr)).comp z ((hasDerivAt_id z).const_mul (r : ℂ))
    have hm : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) * z) z := analyticAt_const.mul analyticAt_id
    have ha : AnalyticAt ℂ f z := (inverseFromMultiplier_analyticAt g ((r : ℂ) * z)
      (by rw [hnorm z hz]; exact hr) hga).comp (f := fun z : ℂ => (r : ℂ) * z) hm
    have hd' : HasDerivAt f (df z) z := by simpa only [f, df, mul_one] using! hd
    rw [← hd'.deriv]
    exact ha.hasStrictDerivAt
  have hdf (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : df z ≠ 0 :=
    mul_ne_zero (exteriorJacobian_ne_zero p hn g hg0 hga hg _ (hinv z hz)) hrc
  have hi := inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg
  have hinj : InjOn f (sphere (0 : ℂ) 1) := by
    intro z hz w hw he
    exact mul_left_cancel₀ hrc (hi (by change 1 < ‖(r : ℂ) * z‖; rw [hnorm z hz]; exact hr)
      (by change 1 < ‖(r : ℂ) * w‖; rw [hnorm w hw]; exact hr) he)
  have him : f '' sphere (0 : ℂ) 1 = {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
    rw [exterior_inverse_level_image p hn _ hi (inverseFromMultiplier_power p g hg) r hr]
    dsimp only [f]
    rw [← image_image, mul_unitCircle_image r hr0]
  have hmeasure := hausdorffMeasure_image_eq_lintegral_deriv f df (sphere (0 : ℂ) 1)
    (isCompact_sphere 0 1) (by rw [hausdorffMeasure_unitCircle]; exact ENNReal.ofReal_lt_top)
    hinj hder hdf
  rw [him] at hmeasure
  have hdfc : ContinuousOn df (sphere (0 : ℂ) 1) := by
    intro z hz
    have hm : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) * z) z := analyticAt_const.mul analyticAt_id
    have hm0 : (r : ℂ) * z ≠ 0 := norm_pos_iff.mp (by rw [hnorm z hz]; exact hr0)
    have hdi : AnalyticAt ℂ (fun z : ℂ => ((r : ℂ) * z)⁻¹) z := hm.inv hm0
    exact (((exteriorJacobian_analytic g hga _ (hinv z hz)).comp
      (f := fun z : ℂ => ((r : ℂ) * z)⁻¹) hdi).mul analyticAt_const).continuousAt.continuousWithinAt
  have hmean : Real.circleAverage (fun z => ‖df z‖) 0 1 =
      r * Real.circleAverage (fun t => ‖exteriorJacobian g t‖) 0 r⁻¹ := by
    calc
      _ = r * Real.circleAverage (fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z⁻¹)‖) 0 1 := by
        rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
        apply Real.circleAverage_congr_sphere
        intro z _
        simp only [df, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
          mul_inv_rev, smul_eq_mul, mul_comm]
      _ = r * Real.circleAverage (fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z)‖) 0 1 := by
        rw [Real.circleAverage_zero_one_congr_inv
          (f := fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z)‖)]
      _ = _ := by
        conv_rhs => rw [Real.circleAverage_eq_circleAverage_zero_one]
        simp only [Complex.ofReal_inv, add_zero]
  rw [hmeasure]
  have hm : (∫⁻ z in sphere (0 : ℂ) 1, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖df z‖) 0 1) := by
    simpa only [← coe_nnnorm, ENNReal.ofReal_coe_nnreal] using
      lintegral_unitCircle_norm_eq_average df hdfc
  rw [hm, hmean]
  congr 1
  ring
end EHP
end
section
open Polynomial
namespace EHP
theorem monic_quartic_expansion (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 4) :
    p = X ^ 4 + C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 +
      C (p.coeff 1) * X + C (p.coeff 0) := by
  have h4 : p.coeff 4 = 1 := by simpa only [hn] using hp.coeff_natDegree
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (show p.natDegree < 5 by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one, h4, C_1, one_mul]
  ring
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Pointwise
namespace EHP
theorem scaleRoots_lemniscate_level (p : ℂ[X]) (r : ℝ) (hr : 0 < r) :
    lemniscate (p.scaleRoots ((r : ℂ)⁻¹)) =
      (fun z : ℂ => (r : ℂ)⁻¹ * z) '' {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have heval (w : ℂ) :
      ‖(p.scaleRoots ((r : ℂ)⁻¹)).eval ((r : ℂ)⁻¹ * w)‖ =
        (r ^ p.natDegree)⁻¹ * ‖p.eval w‖ := by
    rw [scaleRoots_eval_mul, norm_mul, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, inv_pow]
  ext z
  constructor
  · intro hz
    refine ⟨(r : ℂ) * z, ?_, ?_⟩
    · have H := heval ((r : ℂ) * z)
      rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul, hz] at H
      exact ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hr.ne')).mp H.symm).symm
    · simp only [← mul_assoc, inv_mul_cancel₀ hrc, one_mul]
  · rintro ⟨w, hw, rfl⟩
    change ‖(p.scaleRoots ((r : ℂ)⁻¹)).eval ((r : ℂ)⁻¹ * w)‖ = 1
    rw [heval, hw, inv_mul_cancel₀ (pow_ne_zero p.natDegree hr.ne')]
theorem length_scaleRoots_level (p : ℂ[X]) (r : ℝ) (hr : 0 < r) :
    length (p.scaleRoots ((r : ℂ)⁻¹)) =
      ENNReal.ofReal r⁻¹ * μH[1] {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
  rw [length, scaleRoots_lemniscate_level p r hr]
  change μH[1] ((r : ℂ)⁻¹ • {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree}) = _
  rw [Measure.hausdorffMeasure_smul₀ zero_le_one
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'))]
  simp only [NNReal.rpow_one, NNReal.smul_def, smul_eq_mul]
  congr 1
  apply NNReal.eq
  simp only [coe_nnnorm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Real.coe_toNNReal _ (inv_nonneg.mpr hr.le)]
class CLSH : Prop where
  out : ∀ p : ℂ[X], p.Monic → 0 < p.natDegree → Continuous (fun t : ℂ => length (p.scaleRoots t))
theorem continuous_length_scaleRoots (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) [h : CLSH] :
    Continuous (fun t : ℂ => length (p.scaleRoots t)) := h.out p hp hn
end EHP
end
section
open Filter Set
open scoped Topology BigOperators ENNReal
namespace EHP
theorem ennreal_nonnegative_series_boundary (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (L : ℝ → ℝ≥0∞) (b : ℝ≥0∞) (hlim : Tendsto L (𝓝[<] (1 : ℝ)) (𝓝 b))
    (heq : ∀ t : ℝ, 0 < t → t < 1 →
      L t = ∑' k : ℕ, ENNReal.ofReal (a k * t ^ (2 * k))) :
    b = ∑' k : ℕ, ENNReal.ofReal (a k) := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 < t :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  apply le_antisymm
  · apply le_of_tendsto hlim
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht1
    rw [heq t ht ht1]
    apply ENNReal.tsum_le_tsum
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right (ha k) (pow_le_one₀ ht.le (show t ≤ 1 from ht1.le))
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro S
    have hs : Tendsto (fun t : ℝ => ∑ k ∈ S, ENNReal.ofReal (a k * t ^ (2 * k)))
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ k ∈ S, ENNReal.ofReal (a k))) := by
      have hc : Continuous (fun t : ℝ => ∑ k ∈ S, ENNReal.ofReal (a k * t ^ (2 * k))) :=
        continuous_finset_sum S (fun k _ =>
          ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow (2 * k))))
      simpa only [one_pow, mul_one] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto hs hlim
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht1
    rw [heq t ht ht1]
    exact ENNReal.sum_le_tsum S
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real BigOperators
namespace EHP
theorem length_scaleRoots_eq_exterior_mean (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    length (p.scaleRoots (t : ℂ)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖exteriorJacobian g z‖) 0 t) := by
  have hscale := length_scaleRoots_level p t⁻¹ (inv_pos.mpr ht)
  simp only [Complex.ofReal_inv, inv_inv] at hscale
  rw [hscale, exterior_level_length_eq_mean p hp hn hcv g hg0 hga hg t⁻¹
    ((one_lt_inv₀ ht).mpr ht1), inv_inv, ← ENNReal.ofReal_mul ht.le]
  congr 1
  field_simp
theorem length_scaleRoots_eq_exterior_series (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    length (p.scaleRoots (t : ℂ)) = ∑' k : ℕ, ENNReal.ofReal
      ((2 * Real.pi * ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2) * t ^ (2 * k)) := by
  rw [length_scaleRoots_eq_exterior_mean p hp hn hcv g hg0 hga hg t ht ht1]
  have hs := (square_root_circle_parseval (exteriorJacobian g) H 1 t ht ht1 hHa hH).mul_left
    (2 * Real.pi)
  have he : (∑' k : ℕ, ENNReal.ofReal
      (2 * Real.pi * (‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * t ^ (2 * k)))) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖exteriorJacobian g z‖) 0 t) := by
    rw [← hs.tsum_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable).symm
  simpa only [mul_assoc] using he.symm
theorem exterior_length_parseval (p : ℂ[X]) [CLSH] (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    length p = ∑' k : ℕ, ENNReal.ofReal
      (2 * Real.pi * ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2) := by
  apply ennreal_nonnegative_series_boundary
    (fun k => 2 * Real.pi * ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2)
    (fun k => by positivity) (fun t : ℝ => length (p.scaleRoots (t : ℂ))) (length p)
  · have hc := (continuous_length_scaleRoots p hp hn).comp Complex.continuous_ofReal
    simpa only [Function.comp_def, Complex.ofReal_one, scaleRoots_one] using
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  · exact length_scaleRoots_eq_exterior_series p hp hn hcv g hg0 hga hg H hHa hH
end EHP
end
section
open Finset Complex AddChar
open scoped BigOperators ComplexConjugate
namespace EHP
variable (m : ℕ) [NeZero m]
theorem sum_stdAddChar_mul (r : ZMod m) :
    (∑ ν : ZMod m, ZMod.stdAddChar (r * ν)) = if r = 0 then (m : ℂ) else 0 := by
  split_ifs with hr
  · simp only [hr, zero_mul, map_zero_eq_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hr)
theorem sum_stdAddChar_mul_conj (r s : ZMod m) :
    (∑ ν : ZMod m, ZMod.stdAddChar (r * ν) * conj (ZMod.stdAddChar (s * ν))) =
      if r = s then (m : ℂ) else 0 := by
  simp_rw [← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv, ← AddChar.map_sub_eq_div,
    ← sub_mul, sum_stdAddChar_mul, sub_eq_zero]
end EHP
end
section
open Polynomial Complex Set Metric Filter
open scoped Topology BigOperators ENNReal NNReal
namespace EHP
theorem exterior_root_fiber_bijective (p : ℂ[X]) (hn : 0 < p.natDegree)
    [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (f : ℂ → ℂ) (hinj : InjOn f {w : ℂ | 1 < ‖w‖})
    (hpower : ∀ w, 1 < ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (w : ℂ) (hw : 1 < ‖w‖) :
    ∃ e : ZMod p.natDegree ≃ (p.eval ⁻¹' {w ^ p.natDegree}),
      ∀ ν, (e ν).1 = f (w * ZMod.stdAddChar ν) := by
  classical
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hnorm (ν : ZMod p.natDegree) : ‖w * ZMod.stdAddChar ν‖ = ‖w‖ := by
    rw [norm_mul, AddChar.norm_apply, mul_one]
  have hpow (ν : ZMod p.natDegree) :
      (ZMod.stdAddChar ν : ℂ) ^ p.natDegree = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  let b : ZMod p.natDegree → (p.eval ⁻¹' {w ^ p.natDegree}) := fun ν =>
    ⟨f (w * ZMod.stdAddChar ν), by
      change p.eval (f (w * ZMod.stdAddChar ν)) = w ^ p.natDegree
      rw [hpower _ (by rwa [hnorm]), mul_pow, hpow, mul_one]⟩
  have hb : Function.Injective b := by
    intro ν μ he
    have hv := congrArg Subtype.val he
    change f (w * ZMod.stdAddChar ν) = f (w * ZMod.stdAddChar μ) at hv
    exact ZMod.injective_stdAddChar (mul_left_cancel₀ hw0
      (hinj (by change 1 < ‖w * ZMod.stdAddChar ν‖; rwa [hnorm])
        (by change 1 < ‖w * ZMod.stdAddChar μ‖; rwa [hnorm]) hv))
  have hreg : w ^ p.natDegree ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    change p.eval ζ = w ^ p.natDegree at he
    have H := hcv ζ hζ
    rw [he, norm_pow] at H
    exact (one_lt_pow₀ hw hn.ne').not_ge H
  let : Fintype (p.eval ⁻¹' {w ^ p.natDegree}) := (fiber_finite p hn _).fintype
  have hcard : Fintype.card (ZMod p.natDegree) =
      Fintype.card (p.eval ⁻¹' {w ^ p.natDegree}) := by
    rw [ZMod.card, Set.fintypeCard_eq_ncard]
    exact (regular_fiber_ncard p hn _ hreg).symm
  let e := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨hb, hcard⟩)
  exact ⟨e, fun _ => rfl⟩
theorem exterior_inverse_speed_root_sum (p : ℂ[X]) (hn : 0 < p.natDegree)
    [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (hp : p.Monic) (w : ℂ) (hw : 1 < ‖w‖) :
    inverseSpeed p (w ^ p.natDegree) = ENNReal.ofReal
      ((∑ ν : ZMod p.natDegree, ‖H ((w * ZMod.stdAddChar ν)⁻¹)‖ ^ 2) /
        ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1))) := by
  classical
  let f := inverseFromMultiplier g
  have hpower := inverseFromMultiplier_power p g hg
  obtain ⟨e, he⟩ := exterior_root_fiber_bijective p hn hcv f
    (inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg) hpower w hw
  have hd (s : ℂ) (hs : 1 < ‖s‖) :
      p.derivative.eval (f s) * exteriorJacobian g s⁻¹ =
        (p.natDegree : ℂ) * s ^ (p.natDegree - 1) := by
    have hc := (p.hasDerivAt (f s)).comp s (inverseFromMultiplier_hasDerivAt g hga s hs)
    have hpw : (fun u => p.eval (f u)) =ᶠ[𝓝 s] (fun u : ℂ => u ^ p.natDegree) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hs] with u hu
      exact hpower u hu
    simpa only [Function.comp_def, mul_one, id_eq] using
      hc.unique (((hasDerivAt_id s).pow p.natDegree).congr_of_eventuallyEq hpw)
  have hterm (ν : ZMod p.natDegree) :
      (‖p.derivative.eval (f (w * ZMod.stdAddChar ν))‖₊ : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (‖H ((w * ZMod.stdAddChar ν)⁻¹)‖ ^ 2 /
          ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1))) := by
    let s : ℂ := w * ZMod.stdAddChar ν
    have hsn : ‖s‖ = ‖w‖ := by simp only [s, norm_mul, AddChar.norm_apply, mul_one]
    have hs : 1 < ‖s‖ := by rwa [hsn]
    have ht : s⁻¹ ∈ ball (0 : ℂ) 1 := by
      simp only [mem_ball, dist_zero_right, norm_inv]
      exact (inv_lt_one₀ (zero_lt_one.trans hs)).mpr hs
    have heq := congrArg norm (hd s hs)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, ← hH _ ht, norm_pow, hsn] at heq
    have hden : 0 < (p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1) := by positivity
    have hdz : 0 < ‖p.derivative.eval (f s)‖ := by
      have Hpos : 0 < ‖p.derivative.eval (f s)‖ * ‖H s⁻¹‖ ^ 2 := by rwa [heq]
      exact (mul_pos_iff.mp Hpos).resolve_right (by
        intro hh
        exact (norm_nonneg _).not_gt hh.1) |>.1
    have hv : ‖p.derivative.eval (f s)‖⁻¹ =
        ‖H s⁻¹‖ ^ 2 / ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1)) := by
      apply (eq_div_iff hden.ne').mpr
      rw [← heq]
      field_simp
    rw [← ENNReal.ofReal_coe_nnreal]
    change (ENNReal.ofReal ‖p.derivative.eval (f s)‖)⁻¹ =
      ENNReal.ofReal (‖H s⁻¹‖ ^ 2 /
        ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1)))
    rw [← ENNReal.ofReal_inv_of_pos hdz, hv]
  rw [inverseSpeed, ← e.tsum_eq]
  simp only [he, hterm, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_div]
end EHP
end
section
open Polynomial Complex Set
open scoped ENNReal NNReal BigOperators
namespace EHP
theorem inverseSpeed_eq_indicator_sum (p : ℂ[X]) (w : ℂ) :
    inverseSpeed p w = ∑' z : ℂ,
      if p.eval z = w then (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0 := by
  classical
  unfold inverseSpeed
  simpa only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff] using
    (tsum_subtype (p.eval ⁻¹' {w}) (fun z : ℂ => (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹))
end EHP
end
section
open Filter
open scoped Topology BigOperators
namespace EHP
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
end EHP
end
section
open Finset Complex
open scoped BigOperators
namespace EHP
variable (m : ℕ) [NeZero m]
end EHP
end
section
open Polynomial Complex Metric Filter Set
open scoped Topology BigOperators NNReal ENNReal
namespace EHP
theorem analytic_taylor_hasSum_on_disk (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (z : ℂ) (hz : ‖z‖ < r) :
    HasSum (fun k : ℕ => z ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ))) (f z) := by
  have hrad : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.le
  have hs := (show DifferentiableOn ℂ f (closedBall (0 : ℂ) (r.toNNReal : ℝ)) by
    simpa only [hrad] using hf.differentiableOn).hasFPowerSeriesOnBall
      (by exact_mod_cast (show (0 : ℝ) < (r.toNNReal : ℝ) by rwa [hrad]))
  have h0 := (hf 0 (mem_closedBall_self hr.le)).hasFPowerSeriesAt
  have he := hs.hasFPowerSeriesAt.eq_formalMultilinearSeries h0
  rw [he] at hs
  have H := hs.hasSum_sub (y := z) (by
    rw [Metric.eball_coe]
    simpa only [mem_ball, dist_zero_right, hrad] using hz)
  simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using H
end EHP
end
section
open Polynomial Complex Set Metric Filter
open scoped Topology BigOperators ENNReal NNReal
namespace EHP
theorem inverse_root_direction_sum (m : ℕ) [NeZero m] (H : ℂ → ℂ) (w : ℂ) :
    (∑ ν : ZMod m, ‖H ((w*ZMod.stdAddChar ν)⁻¹)‖^2) =
      ∑ ν : ZMod m, ‖H (w⁻¹*ZMod.stdAddChar ν)‖^2 := by
  classical
  apply Finset.sum_equiv (Equiv.neg (ZMod m)) (by simp)
  intro ν hν
  simp only [Equiv.neg_apply, AddChar.map_neg_eq_inv, mul_inv_rev, mul_comm]
end EHP
end
section
open Complex Metric Set
open scoped BigOperators ComplexConjugate
namespace EHP
set_option maxHeartbeats 600000 in
theorem analytic_root_pair_hasSum (n : ℕ) [NeZero n] (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (q : ℂ) (hq : ‖q‖ < 1) :
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    HasSum (fun jk : ℕ × ℕ =>
      if (jk.1 : ZMod n) = (jk.2 : ZMod n)
        then (q^jk.1*a jk.1)*conj (q^jk.2*a jk.2) else 0)
      (((∑ ν : ZMod n, ‖H (q*ZMod.stdAddChar ν)‖^2 : ℝ) : ℂ)/(n : ℂ)) := by
  classical
  dsimp only
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
  let f : ZMod n → ℕ → ℂ := fun ν j => (q*ZMod.stdAddChar ν)^j*a j
  obtain ⟨r, hqr, hr1⟩ := exists_between hq
  have hr : 0 < r := (norm_nonneg q).trans_lt hqr
  have hs (ν : ZMod n) : HasSum (f ν) (H (q*ZMod.stdAddChar ν)) := by
    apply analytic_taylor_hasSum_on_disk H r hr (hH.mono (closedBall_subset_ball hr1))
    simpa only [norm_mul, AddChar.norm_apply, mul_one] using hqr
  have hsc (ν : ZMod n) : HasSum (fun j => conj (f ν j)) (conj (H (q*ZMod.stdAddChar ν))) :=
    Complex.hasSum_conj'.mpr (hs ν)
  have hprod (ν : ZMod n) : HasSum (fun jk : ℕ × ℕ => f ν jk.1*conj (f ν jk.2))
      (H (q*ZMod.stdAddChar ν)*conj (H (q*ZMod.stdAddChar ν))) :=
    by
      have h1 := hs ν
      have h2 := hsc ν
      have hsum : Summable (fun x : ℕ × ℕ => f ν x.1 * conj (f ν x.2)) :=
        summable_mul_of_summable_norm (f := f ν) (g := fun j => conj (f ν j))
          h1.summable.norm h2.summable.norm
      exact HasSum.mul (f := f ν) (g := fun j => conj (f ν j)) h1 h2 hsum
  have havg := (hasSum_sum (s := Finset.univ) (fun ν _ => hprod ν)).div_const (n : ℂ)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hc (j : ℕ) (ν : ZMod n) : (ZMod.stdAddChar ν : ℂ)^j =
      ZMod.stdAddChar ((j : ZMod n)*ν) := by
    simpa only [nsmul_eq_mul] using (AddChar.map_nsmul_eq_pow ZMod.stdAddChar j ν).symm
  have hterm (jk : ℕ × ℕ) : (∑ ν : ZMod n, f ν jk.1*conj (f ν jk.2))/(n : ℂ) =
      if (jk.1 : ZMod n) = (jk.2 : ZMod n)
        then (q^jk.1*a jk.1)*conj (q^jk.2*a jk.2) else 0 := by
    have he : (∑ ν : ZMod n, f ν jk.1*conj (f ν jk.2)) =
        ((q^jk.1*a jk.1)*conj (q^jk.2*a jk.2)) *
          ∑ ν : ZMod n, ZMod.stdAddChar ((jk.1 : ZMod n)*ν)*
            conj (ZMod.stdAddChar ((jk.2 : ZMod n)*ν)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν hν
      simp only [f, mul_pow, hc, map_mul]
      ring
    rw [he, sum_stdAddChar_mul_conj]
    split_ifs <;> simp [hn]
  simp only [hterm, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum] at havg
  exact havg
end EHP
end
section
open Polynomial Complex Set Metric
open scoped Topology BigOperators ENNReal NNReal ComplexConjugate
namespace EHP
def polarInverseRoot (n : ℕ) (ρ θ : ℝ) : ℂ :=
  ((ρ^((n : ℝ)⁻¹) : ℝ) : ℂ)*Complex.exp (((θ*(n : ℝ)⁻¹ : ℝ) : ℂ)*I)
theorem polarInverseRoot_norm (n : ℕ) (ρ θ : ℝ) (hρ : 0 < ρ) :
    ‖polarInverseRoot n ρ θ‖ = ρ^((n : ℝ)⁻¹) := by
  simp only [polarInverseRoot, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hρ _)]
theorem polarInverseRoot_pow (n : ℕ) (hn : 0 < n) (ρ θ : ℝ) (hρ : 0 < ρ) :
    (polarInverseRoot n ρ θ)^n = (ρ : ℂ)*Complex.exp ((θ : ℂ)*I) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp : (ρ^((n : ℝ)⁻¹))^n = ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, inv_mul_cancel₀ hnR, Real.rpow_one]
  rw [polarInverseRoot, mul_pow, ← Complex.ofReal_pow, hp, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  field_simp [hnC]
theorem polarInverseRoot_inv (n : ℕ) (ρ θ : ℝ) (hρ : 0 < ρ) :
    (polarInverseRoot n ρ θ)⁻¹ =
      ((ρ^(-(n : ℝ)⁻¹) : ℝ) : ℂ)*Complex.exp (((-θ*(n : ℝ)⁻¹ : ℝ) : ℂ)*I) := by
  rw [polarInverseRoot, mul_inv_rev, ← Complex.exp_neg, ← Complex.ofReal_inv,
    ← Real.rpow_neg hρ.le]
  have he : -(((θ*(n : ℝ)⁻¹ : ℝ) : ℂ)*I) = (((-θ*(n : ℝ)⁻¹ : ℝ) : ℂ)*I) := by
    push_cast
    ring
  rw [he, mul_comm]
theorem exterior_inverse_speed_polar (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (ρ θ : ℝ) (hρ : 1 < ρ) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let q : ℂ := ((ρ^(-x) : ℝ) : ℂ)*Complex.exp (((-θ*x : ℝ) : ℂ)*I)
    inverseSpeed p ((ρ : ℂ)*Complex.exp ((θ : ℂ)*I)) =
      ENNReal.ofReal (ρ^(x-1)*((∑ ν : ZMod p.natDegree, ‖H (q*ZMod.stdAddChar ν)‖^2)/p.natDegree)) := by
  dsimp only
  have hnR : 0 < (p.natDegree : ℝ) := by exact_mod_cast hn
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hw : 1 < ‖polarInverseRoot p.natDegree ρ θ‖ := by
    rw [polarInverseRoot_norm _ _ _ hρ0]
    exact Real.one_lt_rpow hρ (inv_pos.mpr hnR)
  have hh := exterior_inverse_speed_root_sum p hn hcv g H hg0 hga hg hH hp
    (polarInverseRoot p.natDegree ρ θ) hw
  rw [polarInverseRoot_pow _ hn _ _ hρ0, inverse_root_direction_sum,
    polarInverseRoot_inv _ _ _ hρ0, polarInverseRoot_norm _ _ _ hρ0] at hh
  have he : (ρ^((p.natDegree : ℝ)⁻¹))^(p.natDegree-1) =
      ρ^(1-(p.natDegree : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le,
      Nat.cast_sub (by omega : 1 ≤ p.natDegree), Nat.cast_one]
    congr 1
    field_simp
  rw [he] at hh
  rw [hh]
  congr 1
  rw [div_eq_mul_inv, mul_inv_rev, ← Real.rpow_neg hρ0.le, neg_sub]
  ring
end EHP
end
section
open Polynomial Complex Metric Set
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace EHP
def polarTaylorPoint (x ρ θ : ℝ) : ℂ :=
  ((ρ^(-x) : ℝ) : ℂ)*Complex.exp (((-θ*x : ℝ) : ℂ)*I)
theorem polarTaylorPoint_pow (x ρ θ : ℝ) (hρ : 0 < ρ) (j : ℕ) :
    (polarTaylorPoint x ρ θ)^j =
      ((ρ^(-(j : ℝ)*x) : ℝ) : ℂ)*Complex.exp (((-(j : ℝ)*x*θ : ℝ) : ℂ)*I) := by
  have hr : (ρ^(-x))^j = ρ^(-(j : ℝ)*x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  rw [polarTaylorPoint, mul_pow, ← Complex.ofReal_pow, hr, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring
theorem polarTaylorPoint_conj (x ρ θ : ℝ) :
    conj (polarTaylorPoint x ρ θ) = polarTaylorPoint x ρ (-θ) := by
  simp only [polarTaylorPoint, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I]
  congr 1
  congr 1
  push_cast
  ring
theorem polar_pair_term (x ρ θ : ℝ) (hρ : 0 < ρ) (a b : ℂ) (j k : ℕ) :
    ((ρ^(x-1) : ℝ) : ℂ)*
      ((polarTaylorPoint x ρ θ)^j*a)*conj ((polarTaylorPoint x ρ θ)^k*b) =
      a*conj b*((ρ^(-1-((j : ℝ)+(k : ℝ)-1)*x) : ℝ) : ℂ)*
        Complex.exp (((-((j : ℝ)-(k : ℝ))*x*θ : ℝ) : ℂ)*I) := by
  rw [map_mul, map_pow, polarTaylorPoint_conj,
    polarTaylorPoint_pow x ρ θ hρ j, polarTaylorPoint_pow x ρ (-θ) hρ k]
  have hr : ρ^(x-1)*ρ^(-(j : ℝ)*x)*ρ^(-(k : ℝ)*x) =
      ρ^(-1-((j : ℝ)+(k : ℝ)-1)*x) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
    congr 1
    ring
  have he : Complex.exp (((-(j : ℝ)*x*θ : ℝ) : ℂ)*I)*
      Complex.exp (((-(k : ℝ)*x*(-θ) : ℝ) : ℂ)*I) =
      Complex.exp (((-((j : ℝ)-(k : ℝ))*x*θ : ℝ) : ℂ)*I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = a*conj b*((ρ^(x-1)*ρ^(-(j : ℝ)*x)*ρ^(-(k : ℝ)*x) : ℝ) : ℂ) *
        (Complex.exp (((-(j : ℝ)*x*θ : ℝ) : ℂ)*I)*
         Complex.exp (((-(k : ℝ)*x*(-θ) : ℝ) : ℂ)*I)) := by push_cast; ring
    _ = _ := by rw [hr, he]
theorem exterior_inverse_speed_pair_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (ρ θ : ℝ) (hρ : 1 < ρ) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    HasSum (fun jk : ℕ × ℕ =>
      if (jk.1 : ZMod p.natDegree) = (jk.2 : ZMod p.natDegree) then
        a jk.1*conj (a jk.2)*
          ((ρ^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ)*
          Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I)
      else 0)
      ((inverseSpeed p ((ρ : ℂ)*Complex.exp ((θ : ℂ)*I))).toReal : ℂ) := by
  classical
  dsimp only
  let x : ℝ := (p.natDegree : ℝ)⁻¹
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hx : 0 < x := inv_pos.mpr (by exact_mod_cast hn)
  have hq : ‖polarTaylorPoint x ρ θ‖ < 1 := by
    simp only [polarTaylorPoint, norm_mul, norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hρ0 _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hρ (neg_neg_of_pos hx)
  have hs := (analytic_root_pair_hasSum p.natDegree H hHa
    (polarTaylorPoint x ρ θ) hq).mul_left ((ρ^(x-1) : ℝ) : ℂ)
  have ht (jk : ℕ × ℕ) :
      ((ρ^(x-1) : ℝ) : ℂ)*
        (if (jk.1 : ZMod p.natDegree) = (jk.2 : ZMod p.natDegree)
        then ((polarTaylorPoint x ρ θ)^jk.1*(iteratedDeriv jk.1 H 0/(jk.1.factorial : ℂ)))*
          conj ((polarTaylorPoint x ρ θ)^jk.2*(iteratedDeriv jk.2 H 0/(jk.2.factorial : ℂ))) else 0) =
      if (jk.1 : ZMod p.natDegree) = (jk.2 : ZMod p.natDegree) then
        (iteratedDeriv jk.1 H 0/(jk.1.factorial : ℂ))*
          conj (iteratedDeriv jk.2 H 0/(jk.2.factorial : ℂ))*
          ((ρ^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ)*
          Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I) else 0 := by
    split_ifs
    · simpa only [mul_assoc] using polar_pair_term x ρ θ hρ0
        (iteratedDeriv jk.1 H 0/(jk.1.factorial : ℂ))
        (iteratedDeriv jk.2 H 0/(jk.2.factorial : ℂ)) jk.1 jk.2
    · exact mul_zero _
  simp only [ht] at hs
  have he := exterior_inverse_speed_polar p hp hn hcv g H hg0 hga hg hH ρ θ hρ
  dsimp only at he
  rw [he, ENNReal.toReal_ofReal (by positivity)]
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    x, polarTaylorPoint] using hs
end EHP
end
section
open Real Set MeasureTheory Filter
open scoped Topology
namespace EHP
def curvedRayWeight (τ v r : ℝ) : ℝ :=
  r^(-v) / Real.sqrt (1-(τ*r)^2)
def curvedRayPrimitive (τ v r : ℝ) : ℝ :=
  -r^(1-v)*Real.sqrt (1-(τ*r)^2)
def curvedRayPrimitiveDerivative (τ v r : ℝ) : ℝ :=
  curvedRayWeight τ v r * ((v-1)*(1-(τ*r)^2)+(τ*r)^2)
theorem curvedRayPrimitive_hasDerivAt (τ v r : ℝ)
    (hτ : 0 < τ) (hr : 0 < r) (hrt : r < 1/τ) :
    HasDerivAt (curvedRayPrimitive τ v) (curvedRayPrimitiveDerivative τ v r) r := by
  have htr : 0 ≤ τ*r := by positivity
  have htr1 : τ*r < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hrt]
  have hd : 0 < 1-(τ*r)^2 := by nlinarith
  have hs : Real.sqrt (1-(τ*r)^2) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hs2 := Real.sq_sqrt hd.le
  have hp : r^(1-v) = r*r^(-v) := by
    rw [show 1-v = 1+(-v) by ring, Real.rpow_add hr, Real.rpow_one]
  have hpower := Real.hasDerivAt_rpow_const (p := 1-v) (Or.inl hr.ne')
  have hroot := ((hasDerivAt_const r (1 : ℝ)).sub
    (((hasDerivAt_id r).const_mul τ).pow 2)).sqrt hd.ne'
  have hh := (hpower.neg).mul hroot
  dsimp only [Pi.sub_apply, Pi.pow_apply, Pi.neg_apply, Pi.mul_apply, id_eq] at hh
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, pow_one, zero_sub, mul_one] at hh
  convert! hh using 1
  dsimp only [curvedRayPrimitiveDerivative, curvedRayWeight]
  rw [show 1-v-1 = -v by ring, hp]
  simp only [mul_pow] at hs hs2 ⊢
  field_simp [hs]
  rw [hs2]
  ring
theorem curvedRayPrimitive_continuousOn (τ v s : ℝ) (hs : 0 < s) :
    ContinuousOn (curvedRayPrimitive τ v) (Icc s (1/τ)) := by
  intro r hr
  have hp := Real.continuousAt_rpow_const r (1-v) (Or.inl (hs.trans_le hr.1).ne')
  exact (hp.neg.mul (by fun_prop)).continuousWithinAt
theorem curvedRayWeight_nonneg (τ v r : ℝ) (hr : 0 ≤ r) :
    0 ≤ curvedRayWeight τ v r := by
  exact div_nonneg (Real.rpow_nonneg hr _) (Real.sqrt_nonneg _)
theorem curvedRayWeight_derivative_bound (τ v r : ℝ)
    (hτ : 0 < τ) (hv : 1 < v) (hr : 0 ≤ r) (hrt : r ≤ 1/τ) :
    min (v-1) 1 * curvedRayWeight τ v r ≤ curvedRayPrimitiveDerivative τ v r := by
  have htr : 0 ≤ τ*r := by positivity
  have htr1 : τ*r ≤ 1 := by nlinarith [(le_div_iff₀ hτ).mp hrt]
  have hd : 0 ≤ 1-(τ*r)^2 := by nlinarith
  have hw := curvedRayWeight_nonneg τ v r hr
  unfold curvedRayPrimitiveDerivative
  have hcoeff : min (v-1) 1 ≤ (v-1)*(1-(τ*r)^2)+(τ*r)^2 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (v-1) 1) hd
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (v-1) 1) (sq_nonneg (τ*r))
    nlinarith
  nlinarith
theorem curvedRayWeight_integral_bound (τ v s : ℝ)
    (hτ : 0 < τ) (hv : 1 < v) (hs : 0 < s) (hst : s < 1/τ) :
    IntervalIntegrable (curvedRayWeight τ v) volume s (1/τ) ∧
      (∫ r in s..(1/τ), curvedRayWeight τ v r) ≤ s^(1-v)/min (v-1) 1 := by
  let κ : ℝ := min (v-1) 1
  have hκ : 0 < κ := lt_min (sub_pos.mpr hv) zero_lt_one
  have hcont := curvedRayPrimitive_continuousOn τ v s hs
  have hder (r : ℝ) (hr : r ∈ Ioo s (1/τ)) :=
    curvedRayPrimitive_hasDerivAt τ v r hτ (hs.trans hr.1) hr.2
  have hnonneg (r : ℝ) (hr : r ∈ Icc s (1/τ)) :
      0 ≤ curvedRayPrimitiveDerivative τ v r :=
    (mul_nonneg hκ.le (curvedRayWeight_nonneg τ v r (hs.trans_le hr.1).le)).trans
      (curvedRayWeight_derivative_bound τ v r hτ hv (hs.trans_le hr.1).le hr.2)
  have hiD : IntervalIntegrable (curvedRayPrimitiveDerivative τ v) volume s (1/τ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hder
        (fun r hr => hnonneg r ⟨hr.1.le, hr.2.le⟩))
  have hm : Measurable (curvedRayWeight τ v) := by unfold curvedRayWeight; fun_prop
  have hiW : IntervalIntegrable (curvedRayWeight τ v) volume s (1/τ) := by
    apply (hiD.div_const κ).mono_fun' hm.aestronglyMeasurable
    rw [uIoc_of_le hst.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (curvedRayWeight_nonneg τ v r (hs.trans hr.1).le)]
    exact (le_div_iff₀ hκ).mpr (by
      simpa only [mul_comm] using
        curvedRayWeight_derivative_bound τ v r hτ hv (hs.trans hr.1).le hr.2)
  refine ⟨hiW, ?_⟩
  have hineq := intervalIntegral.integral_mono_on hst.le (hiW.const_mul κ) hiD
    (fun r hr => curvedRayWeight_derivative_bound τ v r hτ hv (hs.trans_le hr.1).le hr.2)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst.le hcont hder hiD] at hineq
  have hend : curvedRayPrimitive τ v (1/τ) = 0 := by
    simp [curvedRayPrimitive, hτ.ne']
  rw [hend, zero_sub] at hineq
  have hroot : Real.sqrt (1-(τ*s)^2) ≤ 1 := by
    exact (Real.sqrt_le_one).mpr (by nlinarith [sq_nonneg (τ*s)])
  have hp : 0 ≤ s^(1-v) := Real.rpow_nonneg hs.le _
  have hlast : -curvedRayPrimitive τ v s ≤ s^(1-v) := by
    unfold curvedRayPrimitive
    nlinarith
  exact (le_div_iff₀ hκ).mpr (by nlinarith)
end EHP
end
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
theorem separated_series_integral {ι α : Type*} [Countable ι]
    [MeasurableSpace α] (μ : Measure α) (F : ι → α → ℂ) (f : α → ℂ)
    (a : ι → ℝ) (b : α → ℝ) (ha : Summable a) (hb : Integrable b μ)
    (hm : ∀ i, AEStronglyMeasurable (F i) μ) (hmf : AEStronglyMeasurable f μ)
    (hbound : ∀ᵐ z ∂μ, ∀ i, ‖F i z‖ ≤ a i*b z)
    (hsum : ∀ᵐ z ∂μ, HasSum (fun i => F i z) (f z)) :
    Integrable f μ ∧ HasSum (fun i => ∫ z, F i z ∂μ) (∫ z, f z ∂μ) := by
  have hnorm : ∀ᵐ z ∂μ, ‖f z‖ ≤ (∑' i, a i)*b z := by
    filter_upwards [hbound, hsum] with z hz hs
    have hN : Summable (fun i => ‖F i z‖) :=
      Summable.of_nonneg_of_le (fun i => norm_nonneg _) hz (ha.mul_right (b z))
    calc
      ‖f z‖ = ‖∑' i, F i z‖ := by rw [hs.tsum_eq]
      _ ≤ ∑' i, ‖F i z‖ := norm_tsum_le_tsum_norm hN
      _ ≤ ∑' i, a i*b z := Summable.tsum_le_tsum hz hN (ha.mul_right (b z))
      _ = _ := tsum_mul_right
  refine ⟨(hb.const_mul (∑' i, a i)).mono' hmf hnorm, ?_⟩
  apply MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun i z => a i*b z) hm
  · intro i
    filter_upwards [hbound] with z hz
    exact hz i
  · exact Eventually.of_forall (fun z => ha.mul_right (b z))
  · simpa only [tsum_mul_right] using hb.const_mul (∑' i, a i)
  · exact hsum
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace EHP
def inversePairTerm (a : ℕ → ℂ) (x r θ : ℝ) (jk : ℕ × ℕ) : ℂ :=
  a jk.1*conj (a jk.2)*
    ((r^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ)*
    Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I)
def curvedPairTerm (n : ℕ) (a : ℕ → ℂ) (x τ θ ε : ℝ)
    (jk : ℕ × ℕ) (r : ℝ) : ℂ :=
  if (jk.1 : ZMod n) = (jk.2 : ZMod n) then
    inversePairTerm a x r (θ+ε*Real.arcsin (τ*r)) jk /
      (Real.sqrt (1-(τ*r)^2) : ℂ)
  else 0
theorem inversePairTerm_norm (a : ℕ → ℂ) (x r θ : ℝ) (hr : 0 < r) (jk : ℕ × ℕ) :
    ‖inversePairTerm a x r θ jk‖ =
      ‖a jk.1‖*‖a jk.2‖*r^(x-1)*r^(-(jk.1 : ℝ)*x)*r^(-(jk.2 : ℝ)*x) := by
  simp only [inversePairTerm, norm_mul, norm_conj, norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  have he : r^(x-1)*r^(-(jk.1 : ℝ)*x)*r^(-(jk.2 : ℝ)*x) =
      r^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    ring
  rw [← he]
  ring
theorem curvedPairTerm_measurable (n : ℕ) (a : ℕ → ℂ) (x τ θ ε : ℝ)
    (jk : ℕ × ℕ) : Measurable (curvedPairTerm n a x τ θ ε jk) := by
  unfold curvedPairTerm
  split_ifs
  · unfold inversePairTerm
    fun_prop
  · exact measurable_const
theorem curvedPairTerm_bound (n : ℕ) (a : ℕ → ℂ) (x τ θ ε s r : ℝ)
    (hx : 0 < x) (hτ : 0 < τ) (hs : 0 < s)
    (hr : s ≤ r) (hrt : r < 1/τ) (jk : ℕ × ℕ) :
    ‖curvedPairTerm n a x τ θ ε jk r‖ ≤
      (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x))*
        ((1/τ)^(x+1)*curvedRayWeight τ 2 r) := by
  have hr0 : 0 < r := hs.trans_le hr
  have hT : 0 < 1/τ := one_div_pos.mpr hτ
  have hy : 0 ≤ τ*r := by positivity
  have hy1 : τ*r < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hrt]
  have hd : 0 < 1-(τ*r)^2 := by nlinarith
  have hg : 0 < Real.sqrt (1-(τ*r)^2) := Real.sqrt_pos.mpr hd
  have hj : r^(-(jk.1 : ℝ)*x) ≤ s^(-(jk.1 : ℝ)*x) :=
    Real.rpow_le_rpow_of_nonpos hs hr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hx.le)
  have hk : r^(-(jk.2 : ℝ)*x) ≤ s^(-(jk.2 : ℝ)*x) :=
    Real.rpow_le_rpow_of_nonpos hs hr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hx.le)
  have hmain : r^(x-1) ≤ (1/τ)^(x+1)*r^(-2 : ℝ) := by
    calc
      _ = r^(x+1)*r^(-2 : ℝ) := by rw [← Real.rpow_add hr0]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hr0.le hrt.le (by linarith)) (Real.rpow_nonneg hr0.le _)
  unfold curvedPairTerm
  split_ifs
  · rw [norm_div, inversePairTerm_norm a x r _ hr0 jk,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
    calc
      _ ≤ (‖a jk.1‖*‖a jk.2‖*((1/τ)^(x+1)*r^(-2 : ℝ))*
          s^(-(jk.1 : ℝ)*x)*s^(-(jk.2 : ℝ)*x))/Real.sqrt (1-(τ*r)^2) := by
        gcongr
      _ = _ := by unfold curvedRayWeight; ring
  · rw [norm_zero]
    unfold curvedRayWeight
    positivity
theorem curved_pair_series_integral (n : ℕ) (a : ℕ → ℂ) (x τ θ ε s : ℝ)
    (hx : 0 < x) (hτ : 0 < τ) (hs : 0 < s) (hst : s < 1/τ)
    (ha : Summable (fun j => ‖a j‖*s^(-(j : ℝ)*x)))
    (f : ℝ → ℂ) (hmf : AEStronglyMeasurable f (volume.restrict (Ioo s (1/τ))))
    (hseries : ∀ r ∈ Ioo s (1/τ), HasSum (fun jk => curvedPairTerm n a x τ θ ε jk r) (f r)) :
    IntegrableOn f (Ioo s (1/τ)) ∧
      HasSum (fun jk => ∫ r in Ioo s (1/τ), curvedPairTerm n a x τ θ ε jk r)
        (∫ r in Ioo s (1/τ), f r) := by
  have hprod : Summable (fun jk : ℕ × ℕ =>
      (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x))) :=
    ha.mul_of_nonneg ha (fun j => by positivity) (fun j => by positivity)
  obtain ⟨hiW, _⟩ := curvedRayWeight_integral_bound τ 2 s hτ (by norm_num) hs hst
  have hi : IntegrableOn (fun r => (1/τ)^(x+1)*curvedRayWeight τ 2 r) (Ioo s (1/τ)) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp hiW).mono_set
      Ioo_subset_Ioc_self).const_mul _
  apply separated_series_integral (volume.restrict (Ioo s (1/τ)))
    (fun jk r => curvedPairTerm n a x τ θ ε jk r) f
    (fun jk : ℕ × ℕ => (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x)))
    (fun r => (1/τ)^(x+1)*curvedRayWeight τ 2 r) hprod hi
    (fun jk => (curvedPairTerm_measurable n a x τ θ ε jk).aestronglyMeasurable) hmf
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    intro jk
    exact curvedPairTerm_bound n a x τ θ ε s r hx hτ hs hr.1.le hr.2 jk
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hseries r hr
end EHP
end
section
open Complex
namespace EHP
theorem norm_imaginary_mobius_denominator_sq (τ r : ℝ) :
    ‖1 - (τ : ℂ) * I * (r : ℂ)‖ ^ 2 = 1 + τ ^ 2 * r ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im,
    mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring
theorem mobius_imaginary_real_im (τ r : ℝ) :
    (mobius ((τ : ℂ) * I) (r : ℂ)).im = τ * r ^ 2 / (1 + τ ^ 2 * r ^ 2) := by
  simp only [mobius, div_im, sub_re, sub_im, one_re, one_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, Complex.normSq_apply]
  congr 1 <;> ring
theorem norm_mobius_imaginary_real_le (τ r : ℝ) :
    ‖mobius ((τ : ℂ) * I) (r : ℂ)‖ ≤ |r| := by
  have hd : 1 ≤ ‖1 - (τ : ℂ) * I * (r : ℂ)‖ := by
    have hs := norm_imaginary_mobius_denominator_sq τ r
    nlinarith [norm_nonneg (1 - (τ : ℂ) * I * (r : ℂ)),
      mul_nonneg (sq_nonneg τ) (sq_nonneg r)]
  rw [mobius, norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_self (abs_nonneg r) hd
theorem mobius_imaginary_real_im_le (τ r : ℝ) (hτ : 0 ≤ τ) (hr : |r| ≤ 1) :
    (mobius ((τ : ℂ) * I) (r : ℂ)).im ≤ τ := by
  rw [mobius_imaginary_real_im]
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
  have hd : 1 ≤ 1 + τ ^ 2 * r ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg τ) (sq_nonneg r)]
  exact (div_le_self (mul_nonneg hτ (sq_nonneg r)) hd).trans
    (by nlinarith)
end EHP
end
section
open Polynomial Complex MeasureTheory Metric Set
open scoped ENNReal NNReal Topology
namespace EHP
theorem mobius_analyticAt (β w : ℂ) (hw : 1 - β * w ≠ 0) :
    AnalyticAt ℂ (mobius β) w := by
  exact analyticAt_id.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hw
theorem lintegral_mobius_real_interval (β : ℂ) (a b : ℝ)
    (hpole : ∀ t ∈ Icc a b, 1 - β * (t : ℂ) ≠ 0)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in mobius β '' (Complex.ofReal '' Icc a b), g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Icc a b, ENNReal.ofReal (1 / ‖1 - β * (t : ℂ)‖ ^ 2) *
        g (mobius β (t : ℂ)) := by
  let S : Set ℂ := Complex.ofReal '' Icc a b
  let df : ℂ → ℂ := fun w => 1 / (1 - β * w) ^ 2
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] S < ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hn (w : ℂ) (hw : w ∈ S) : 1 - β * w ≠ 0 := by
    rcases hw with ⟨t, ht, rfl⟩
    exact hpole t ht
  have hd (w : ℂ) (hw : w ∈ S) : HasStrictDerivAt (mobius β) (df w) w := by
    convert (mobius_analyticAt β w (hn w hw)).hasStrictDerivAt using 1
    all_goals try with_reducible_and_instances rfl
    exact (mobius_hasDerivAt (hn w hw)).deriv.symm
  have hdf : ContinuousOn df S := by
    exact continuousOn_const.div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
      (fun w hw => pow_ne_zero 2 (hn w hw))
  have hm : Measurable (mobius β) := by unfold mobius; fun_prop
  have h := weighted_hausdorff_image (mobius β) df S hS hfinite
    ((mobius_injOn β).mono hn) hm hdf hd
    (fun w hw => one_div_ne_zero (pow_ne_zero 2 (hn w hw))) g hg
  have hnorm (w : ℂ) : (‖df w‖₊ : ℝ≥0∞) =
      ENNReal.ofReal (1 / ‖1 - β * w‖ ^ 2) := by
    rw [ENNReal.coe_nnreal_eq, coe_nnnorm]
    simp only [df, norm_div, norm_one, norm_pow]
  simp_rw [hnorm] at h
  rw [← map_ofReal_restrict (Icc a b)] at h
  have hmeas : Measurable (fun w => ENNReal.ofReal (1 / ‖1 - β * w‖ ^ 2) *
      g (mobius β w)) := by
    exact (show Measurable (fun w : ℂ => ENNReal.ofReal
      (1 / ‖1 - β * w‖ ^ 2)) by fun_prop).mul (hg.comp hm)
  rw [lintegral_map hmeas Complex.continuous_ofReal.measurable] at h
  exact h
theorem inverse_mobius_real_interval_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (β : ℂ) (a b : ℝ)
    (hpole : ∀ t ∈ Icc a b, 1 - β * (t : ℂ) ≠ 0) :
    μH[1] (p.eval ⁻¹' (mobius β '' (Complex.ofReal '' Icc a b))) =
      ∫⁻ t in Icc a b, ENNReal.ofReal (1 / ‖1 - β * (t : ℂ)‖ ^ 2) *
        inverseSpeed p (mobius β (t : ℂ)) := by
  let S : Set ℂ := Complex.ofReal '' Icc a b
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hnS (w : ℂ) (hw : w ∈ S) : 1 - β * w ≠ 0 := by
    rcases hw with ⟨t, ht, rfl⟩
    exact hpole t ht
  have ha : ∀ w ∈ S, AnalyticAt ℂ (mobius β) w := fun w hw =>
    mobius_analyticAt β w (hnS w hw)
  have hc : ContinuousOn (mobius β) S := fun w hw => (ha w hw).continuousAt.continuousWithinAt
  have hfin : μH[1] (mobius β '' S) < ⊤ := by
    apply hausdorffMeasure_image_lt_top_of_strictDerivAt (mobius β) S hS
    · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
      simp [hausdorffMeasure_real, Real.volume_Icc]
    · exact fun w hw => ⟨_, (ha w hw).hasStrictDerivAt⟩
  rw [inverse_length_compact p hn _ (hS.image_of_continuousOn hc) hfin]
  exact lintegral_mobius_real_interval β a b hpole (inverseSpeed p)
    (inverseSpeed_measurable p hn)
theorem imaginary_mobius_real_no_pole (τ t : ℝ) :
    1 - (τ : ℂ) * I * (t : ℂ) ≠ 0 := by
  intro h
  have H := norm_imaginary_mobius_denominator_sq τ t
  rw [h, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at H
  nlinarith [mul_nonneg (sq_nonneg τ) (sq_nonneg t)]
end EHP
end
section
open Real Set MeasureTheory Filter
open scoped Topology
namespace EHP
def curvedRayStart (τ R : ℝ) : ℝ := R/Real.sqrt (1+(τ*R)^2)
theorem curvedRayStart_bounds (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R)
    (hsmall : τ*R ≤ 1/2) :
    0 < curvedRayStart τ R ∧ curvedRayStart τ R ≤ R ∧ R < 1/τ ∧
      R-curvedRayStart τ R ≤ τ*(curvedRayStart τ R)^2 := by
  let g : ℝ := Real.sqrt (1+(τ*R)^2)
  have hg : 0 < g := Real.sqrt_pos.mpr (by positivity)
  have hg2 : g^2 = 1+(τ*R)^2 := Real.sq_sqrt (by positivity)
  have hg1 : 1 ≤ g := by nlinarith
  have hs : 0 < curvedRayStart τ R := div_pos hR hg
  have hsR : curvedRayStart τ R ≤ R := by
    exact div_le_self hR.le hg1
  have hRT : R < 1/τ := (lt_div_iff₀ hτ).mpr (by nlinarith)
  refine ⟨hs, hsR, hRT, ?_⟩
  have hy : 0 ≤ τ*R := by positivity
  have hgg : g^2-g ≤ τ*R := by nlinarith [sq_nonneg (τ*R)]
  change R-R/g ≤ τ*(R/g)^2
  calc
    R-R/g = R*(g^2-g)/g^2 := by field_simp
    _ ≤ R*(τ*R)/g^2 := by gcongr
    _ = _ := by ring
theorem curvedRay_endpoint_integral_bound (τ R v : ℝ)
    (hτ : 0 < τ) (hR : 0 < R) (hv : 1 < v) (hsmall : τ*R ≤ 1/2) :
    let s := curvedRayStart τ R
    IntervalIntegrable (fun r : ℝ => r^(-1-v)) volume s R ∧
      (∫ r in s..R, r^(-1-v)) ≤ τ*s^(1-v) := by
  dsimp only
  let s := curvedRayStart τ R
  obtain ⟨hs, hsR, _, hgap⟩ := curvedRayStart_bounds τ R hτ hR hsmall
  have hcont : ContinuousOn (fun r : ℝ => r^(-1-v)) (uIcc s R) := by
    rw [uIcc_of_le hsR]
    intro r hr
    exact (Real.continuousAt_rpow_const r (-1-v) (Or.inl (hs.trans_le hr.1).ne')).continuousWithinAt
  have hi := hcont.intervalIntegrable (μ := volume)
  refine ⟨hi, ?_⟩
  have hh := intervalIntegral.integral_mono_on hsR hi intervalIntegrable_const
    (fun r hr => Real.rpow_le_rpow_of_nonpos hs hr.1 (by linarith : -1-v ≤ 0))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hh
  have hp : s^2*s^(-1-v) = s^(1-v) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs]
    congr 1
    norm_num
    ring
  calc
    _ ≤ (R-s)*s^(-1-v) := hh
    _ ≤ (τ*s^2)*s^(-1-v) := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hs.le _)
    _ = _ := by rw [mul_assoc, hp]
theorem curvedRay_infinite_tail_bound (τ s v : ℝ)
    (hτ : 0 < τ) (hs : 0 < s) (hv : 1 < v) (hst : s ≤ 1/τ) :
    IntegrableOn (fun r : ℝ => r^(-1-v)) (Ioi (1/τ)) ∧
      (∫ r in Ioi (1/τ), r^(-1-v)) ≤ τ*s^(1-v)/v := by
  have hT : 0 < 1/τ := one_div_pos.mpr hτ
  have he : -1-v < -1 := by linarith
  refine ⟨integrableOn_Ioi_rpow_of_lt he hT, ?_⟩
  rw [integral_Ioi_rpow_of_lt he hT, show -1-v+1 = -v by ring]
  have hp : (1/τ)^(-v) = τ*(1/τ)^(1-v) := by
    rw [show 1-v = 1+(-v) by ring, Real.rpow_add hT, Real.rpow_one]
    field_simp
  rw [hp]
  have hh := Real.rpow_le_rpow_of_nonpos hs hst (by linarith : 1-v ≤ 0)
  have hpos : 0 < v := by linarith
  calc
    -(τ*(1/τ)^(1-v))/(-v) = τ*(1/τ)^(1-v)/v := by ring
    _ ≤ _ := by gcongr
end EHP
end
section
open Real Complex Set
open scoped Topology ComplexConjugate
namespace EHP
def curvedTargetArm (τ ρ : ℝ) : ℂ :=
  ((ρ*Real.sqrt (1-(τ*ρ)^2) : ℝ) : ℂ) + ((τ*ρ^2 : ℝ) : ℂ)*I
theorem curvedTargetArm_eq_polar (τ ρ : ℝ) (hτρ : |τ*ρ| ≤ 1) :
    curvedTargetArm τ ρ =
      (ρ : ℂ)*Complex.exp ((Real.arcsin (τ*ρ) : ℂ)*I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arcsin, Real.sin_arcsin (neg_le_of_abs_le hτρ) (le_of_abs_le hτρ)]
  unfold curvedTargetArm
  push_cast
  ring
theorem curvedTargetArm_negative_eq_polar (τ ρ : ℝ) (hτρ : |τ*ρ| ≤ 1) :
    -conj (curvedTargetArm τ ρ) =
      (ρ : ℂ)*Complex.exp (((Real.pi-Real.arcsin (τ*ρ) : ℝ) : ℂ)*I) := by
  rw [curvedTargetArm_eq_polar τ ρ hτρ]
  have he : (((Real.pi-Real.arcsin (τ*ρ) : ℝ) : ℂ)*I) =
      (Real.pi : ℂ)*I - (Real.arcsin (τ*ρ) : ℂ)*I := by push_cast; ring
  rw [he, sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I,
    map_mul, ← Complex.exp_conj]
  simp only [Complex.conj_ofReal, map_mul, Complex.conj_I]
  congr 1
  ring
theorem curvedTargetArm_eq_mobius (τ ρ : ℝ)
    (hτ : 0 < τ) (hρ : 0 < ρ) (hρt : ρ < 1/τ) :
    mobius ((τ : ℂ)*I) ((ρ/Real.sqrt (1-(τ*ρ)^2) : ℝ) : ℂ) =
      curvedTargetArm τ ρ := by
  have hy : 0 ≤ τ*ρ := by positivity
  have hy1 : τ*ρ < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hρt]
  have hd : 0 < 1-(τ*ρ)^2 := by nlinarith
  have hg := Real.sqrt_pos.mpr hd
  have hg2 := Real.sq_sqrt hd.le
  unfold mobius
  apply (div_eq_iff (imaginary_mobius_real_no_pole τ _)).mpr
  unfold curvedTargetArm
  generalize hgdef : Real.sqrt (1-(τ*ρ)^2) = g at hg hg2 ⊢
  apply Complex.ext
  · simp only [curvedTargetArm, add_re, add_im, mul_re, mul_im, sub_re, sub_im,
      ofReal_re, ofReal_im, I_re, I_im, one_re, one_im, mul_zero, zero_mul,
      sub_zero, zero_sub, add_zero, zero_add, one_mul, mul_one]
    field_simp [hg.ne']
    nlinarith only [hg2]
  · simp only [curvedTargetArm, add_re, add_im, mul_re, mul_im, sub_re, sub_im,
      ofReal_re, ofReal_im, I_re, I_im, one_re, one_im, mul_zero, zero_mul,
      sub_zero, zero_sub, add_zero, zero_add, one_mul, mul_one]
    field_simp [hg.ne']
    ring
end EHP
end
section
open Real Complex Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem curvedRayStart_hasDerivAt (τ r : ℝ) :
    HasDerivAt (curvedRayStart τ) (1/(Real.sqrt (1+(τ*r)^2))^3) r := by
  have hd : 0 < 1+(τ*r)^2 := by positivity
  have hg := Real.sqrt_pos.mpr hd
  have hg2 := Real.sq_sqrt hd.le
  have hroot := ((hasDerivAt_const r (1 : ℝ)).add
    (((hasDerivAt_id r).const_mul τ).pow 2)).sqrt hd.ne'
  have hh := (hasDerivAt_id r).div hroot hg.ne'
  dsimp only [Pi.add_apply, Pi.pow_apply, id_eq] at hh
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, pow_one, zero_add, mul_one, one_mul] at hh
  change HasDerivAt (fun s : ℝ => s/Real.sqrt (1+(τ*s)^2)) _ r
  convert! hh using 1
  simp only [mul_pow] at hg hg2 ⊢
  field_simp [hg.ne']
  nlinarith only [hg2]
theorem curvedRayStart_strictMono (τ : ℝ) : StrictMono (curvedRayStart τ) :=
  strictMono_of_hasDerivAt_pos (curvedRayStart_hasDerivAt τ)
    (fun r => by positivity)
theorem curvedRayStart_mem (τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    curvedRayStart τ r ∈ Ioo (0 : ℝ) (1/τ) := by
  have hg := Real.sqrt_pos.mpr (show 0 < 1+(τ*r)^2 by positivity)
  have hg2 := Real.sq_sqrt (show 0 ≤ 1+(τ*r)^2 by positivity)
  have hb : τ*r < Real.sqrt (1+(τ*r)^2) := by nlinarith
  refine ⟨div_pos hr hg, ?_⟩
  change r/Real.sqrt (1+(τ*r)^2) < 1/τ
  apply (div_lt_div_iff₀ hg hτ).mpr
  nlinarith only [hb]
theorem curvedRayStart_inverse (τ ρ : ℝ) (hτ : 0 < τ)
    (hρ : 0 < ρ) (hρt : ρ < 1/τ) :
    curvedRayStart τ (ρ/Real.sqrt (1-(τ*ρ)^2)) = ρ := by
  have hy : 0 < τ*ρ := mul_pos hτ hρ
  have hy1 : τ*ρ < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hρt]
  have hd : 0 < 1-(τ*ρ)^2 := by nlinarith
  have hg := Real.sqrt_pos.mpr hd
  have hg2 := Real.sq_sqrt hd.le
  have he : 1+(τ*(ρ/Real.sqrt (1-(τ*ρ)^2)))^2 =
      (1/Real.sqrt (1-(τ*ρ)^2))^2 := by
    generalize hdef : Real.sqrt (1-(τ*ρ)^2) = g at hg hg2 ⊢
    field_simp [hg.ne']
    nlinarith only [hg2]
  unfold curvedRayStart
  rw [he, Real.sqrt_sq (by positivity)]
  rw [div_div_div_cancel_right₀ hg.ne', div_one]
theorem curvedRayStart_image_Ioi (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) :
    curvedRayStart τ '' Ioi R = Ioo (curvedRayStart τ R) (1/τ) := by
  ext ρ
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨curvedRayStart_strictMono τ hr, (curvedRayStart_mem τ r hτ (hR.trans hr)).2⟩
  · intro hρ
    have hρ0 : 0 < ρ := (curvedRayStart_mem τ R hτ hR).1.trans hρ.1
    let r := ρ/Real.sqrt (1-(τ*ρ)^2)
    have he : curvedRayStart τ r = ρ := curvedRayStart_inverse τ ρ hτ hρ0 hρ.2
    exact ⟨r, (curvedRayStart_strictMono τ).lt_iff_lt.mp (he ▸ hρ.1), he⟩
theorem curvedRayStart_sqrt_identity (τ r : ℝ) :
    Real.sqrt (1-(τ*curvedRayStart τ r)^2) = 1/Real.sqrt (1+(τ*r)^2) := by
  have hg := Real.sqrt_pos.mpr (show 0 < 1+(τ*r)^2 by positivity)
  have hg2 := Real.sq_sqrt (show 0 ≤ 1+(τ*r)^2 by positivity)
  have he : 1-(τ*curvedRayStart τ r)^2 = (1/Real.sqrt (1+(τ*r)^2))^2 := by
    unfold curvedRayStart
    generalize hdef : Real.sqrt (1+(τ*r)^2) = g at hg hg2 ⊢
    field_simp [hg.ne']
    nlinarith only [hg2]
  rw [he, Real.sqrt_sq (by positivity)]
theorem mobius_eq_curvedTargetArm (τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    mobius ((τ : ℂ)*I) (r : ℂ) = curvedTargetArm τ (curvedRayStart τ r) := by
  obtain ⟨hρ, hρt⟩ := curvedRayStart_mem τ r hτ hr
  have he := curvedTargetArm_eq_mobius τ (curvedRayStart τ r) hτ hρ hρt
  rw [curvedRayStart_sqrt_identity] at he
  have hg : Real.sqrt (1+(τ*r)^2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hi : curvedRayStart τ r / (1/Real.sqrt (1+(τ*r)^2)) = r := by
    unfold curvedRayStart
    field_simp [hg]
  rw [hi] at he
  exact he
theorem lintegral_mobius_ray_radial (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R)
    (f : ℂ → ℝ≥0∞) :
    (∫⁻ r in Ioi R, ENNReal.ofReal (1/‖1-(τ : ℂ)*I*(r : ℂ)‖^2)*
      f (mobius ((τ : ℂ)*I) (r : ℂ))) =
    ∫⁻ ρ in Ioo (curvedRayStart τ R) (1/τ),
      ENNReal.ofReal (1/Real.sqrt (1-(τ*ρ)^2))*f (curvedTargetArm τ ρ) := by
  have hh := lintegral_image_eq_lintegral_abs_deriv_mul (f := curvedRayStart τ) (s := Ioi R)
    (f' := fun r => 1/(Real.sqrt (1+(τ*r)^2))^3) measurableSet_Ioi
    (fun r _ => (curvedRayStart_hasDerivAt τ r).hasDerivWithinAt)
    (curvedRayStart_strictMono τ).injective.injOn
    (fun ρ => ENNReal.ofReal (1/Real.sqrt (1-(τ*ρ)^2))*f (curvedTargetArm τ ρ))
  rw [curvedRayStart_image_Ioi τ R hτ hR] at hh
  rw [hh]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [mobius_eq_curvedTargetArm τ r hτ (hR.trans hr),
    norm_imaginary_mobius_denominator_sq, curvedRayStart_sqrt_identity,
    abs_of_nonneg (by positivity : 0 ≤ 1/(Real.sqrt (1+(τ*r)^2))^3)]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hg := Real.sqrt_pos.mpr (show 0 < 1+(τ*r)^2 by positivity)
  have hg2 := Real.sq_sqrt (show 0 ≤ 1+(τ*r)^2 by positivity)
  generalize hdef : Real.sqrt (1+(τ*r)^2) = g at hg hg2 ⊢
  field_simp [hg.ne']
  nlinarith only [hg2]
end EHP
end
section
open Polynomial Complex MeasureTheory Set
open scoped Topology ENNReal
namespace EHP
theorem inverse_mobius_real_Ici_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ R : ℝ) :
    μH[1] (p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ici R))) =
      ∫⁻ r in Ici R, ENNReal.ofReal (1/‖1-(τ : ℂ)*I*(r : ℂ)‖^2)*
        inverseSpeed p (mobius ((τ : ℂ)*I) (r : ℂ)) := by
  let S : ℕ → Set ℝ := fun k => Icc R (R+(k : ℝ))
  have hm : Monotone S := by
    intro j k hjk
    have h : (j : ℝ) ≤ k := by exact_mod_cast hjk
    exact Icc_subset_Icc le_rfl (by linarith)
  have hcover : (⋃ k, S k) = Ici R := by
    apply iUnion_Icc_eq_Ici_self_iff.mpr
    intro r hr
    obtain ⟨k, hk⟩ := exists_nat_ge (r-R)
    exact ⟨k, by linarith⟩
  let T : ℕ → Set ℂ := fun k =>
    p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' S k))
  have hTm : Monotone T := fun j k hjk => preimage_mono (image_mono (image_mono (hm hjk)))
  have hTcover : (⋃ k, T k) =
      p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ici R)) := by
    simp only [T, ← preimage_iUnion, ← image_iUnion, hcover]
  have hh := setLIntegral_iUnion_of_directed (μ := volume)
    (fun r : ℝ => ENNReal.ofReal (1/‖1-(τ : ℂ)*I*(r : ℂ)‖^2)*
      inverseSpeed p (mobius ((τ : ℂ)*I) (r : ℂ))) hm.directed_le
  rw [hcover] at hh
  calc
    _ = ⨆ k, μH[1] (T k) := by rw [← hTcover]; exact hTm.measure_iUnion
    _ = ⨆ k, ∫⁻ r in S k, ENNReal.ofReal (1/‖1-(τ : ℂ)*I*(r : ℂ)‖^2)*
        inverseSpeed p (mobius ((τ : ℂ)*I) (r : ℂ)) := by
      apply iSup_congr
      intro k
      exact inverse_mobius_real_interval_length p hn ((τ : ℂ)*I) R (R+(k : ℝ))
        (fun r _ => imaginary_mobius_real_no_pole τ r)
    _ = _ := hh.symm
theorem inverse_mobius_real_Ioi_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ R : ℝ) :
    μH[1] (p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ioi R))) =
      ∫⁻ r in Ioi R, ENNReal.ofReal (1/‖1-(τ : ℂ)*I*(r : ℂ)‖^2)*
        inverseSpeed p (mobius ((τ : ℂ)*I) (r : ℂ)) := by
  letI : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hset : Ici R = {R} ∪ Ioi R := by
    ext r
    simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi, le_iff_eq_or_lt]
    tauto
  have hnull : μH[1] (p.eval ⁻¹' {mobius ((τ : ℂ)*I) (R : ℂ)}) = 0 :=
    (fiber_finite p hn _).measure_zero _
  have he := inverse_mobius_real_Ici_length p hn τ R
  rw [hset, image_union, image_union, image_singleton, image_singleton, preimage_union] at he
  have hmeasure : μH[1] ((p.eval ⁻¹' {mobius ((τ : ℂ)*I) (R : ℂ)}) ∪
      (p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ioi R)))) =
      μH[1] (p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ioi R))) := by
    apply le_antisymm
    · exact (measure_union_le _ _).trans_eq (by rw [hnull, zero_add])
    · exact measure_mono subset_union_right
  rw [hmeasure] at he
  rw [← hset] at he
  exact he.trans (setLIntegral_congr (Ioi_ae_eq_Ici (μ := volume) (a := R)).symm)
theorem inverse_mobius_ray_radial_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) :
    μH[1] (p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ioi R))) =
    ∫⁻ ρ in Ioo (curvedRayStart τ R) (1/τ),
      ENNReal.ofReal (1/Real.sqrt (1-(τ*ρ)^2))*inverseSpeed p (curvedTargetArm τ ρ) := by
  rw [inverse_mobius_real_Ioi_length p hn τ R]
  exact lintegral_mobius_ray_radial τ R hτ hR (inverseSpeed p)
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace EHP
def curvedInverseDensity (p : ℂ[X]) (τ θ ε r : ℝ) : ℝ :=
  (inverseSpeed p ((r : ℂ)*Complex.exp
    (((θ+ε*Real.arcsin (τ*r) : ℝ) : ℂ)*I))).toReal /
      Real.sqrt (1-(τ*r)^2)
theorem analytic_exterior_weight_summable (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (s x : ℝ) (hs : 1 < s) (hx : 0 < x) :
    Summable (fun j : ℕ => ‖iteratedDeriv j H 0/(j.factorial : ℂ)‖*s^(-(j : ℝ)*x)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hq0 : 0 < s^(-x) := Real.rpow_pos_of_pos hs0 _
  have hq : s^(-x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hs (neg_neg_of_pos hx)
  obtain ⟨r, hqr, hr⟩ := exists_between hq
  have hh := (analytic_taylor_hasSum_on_disk H r (hq0.trans hqr)
    (hH.mono (closedBall_subset_ball hr)) ((s^(-x) : ℝ) : ℂ)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hqr)).summable.norm
  have he (j : ℕ) : (s^(-x))^j = s^(-(j : ℝ)*x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    congr 1
    ring
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hq0, he, mul_comm] using hh
theorem exterior_curved_integral_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ θ ε s : ℝ) (hτ : 0 < τ) (hs : 1 < s) (hst : s < 1/τ) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    IntegrableOn (curvedInverseDensity p τ θ ε) (Ioo s (1/τ)) ∧
      HasSum (fun jk => ∫ r in Ioo s (1/τ), curvedPairTerm p.natDegree a x τ θ ε jk r)
        ((∫ r in Ioo s (1/τ), curvedInverseDensity p τ θ ε r : ℝ) : ℂ) := by
  dsimp only
  let x : ℝ := (p.natDegree : ℝ)⁻¹
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
  have hx : 0 < x := inv_pos.mpr (by exact_mod_cast hn)
  have hmf : Measurable (fun r => ((curvedInverseDensity p τ θ ε r : ℝ) : ℂ)) := by
    have hmi : Measurable (fun r : ℝ => inverseSpeed p ((r : ℂ)*Complex.exp
        (((θ+ε*Real.arcsin (τ*r) : ℝ) : ℂ)*I))) :=
      (inverseSpeed_measurable p hn).comp (by fun_prop)
    unfold curvedInverseDensity
    exact Complex.continuous_ofReal.measurable.comp (hmi.ennreal_toReal.div (by fun_prop))
  have hseries (r : ℝ) (hr : r ∈ Ioo s (1/τ)) :
      HasSum (fun jk => curvedPairTerm p.natDegree a x τ θ ε jk r)
        ((curvedInverseDensity p τ θ ε r : ℝ) : ℂ) := by
    have hh := (exterior_inverse_speed_pair_hasSum p hp hn hcv g H hg0 hga hg hHa hH
      r (θ+ε*Real.arcsin (τ*r)) (hs.trans hr.1)).div_const
      (Real.sqrt (1-(τ*r)^2) : ℂ)
    simpa only [curvedPairTerm, inversePairTerm, ite_div, zero_div,
      curvedInverseDensity, Complex.ofReal_div, a, x] using hh
  obtain ⟨hi, hh⟩ := curved_pair_series_integral p.natDegree a x τ θ ε s hx hτ
    (zero_lt_one.trans hs) hst (analytic_exterior_weight_summable H hHa s x hs hx)
    (fun r => ((curvedInverseDensity p τ θ ε r : ℝ) : ℂ))
    hmf.aestronglyMeasurable hseries
  refine ⟨?_, ?_⟩
  · have h := hi.re
    simp only [RCLike.re_eq_complex_re] at h
    exact h
  · simpa only [integral_complex_ofReal, a, x] using hh
theorem curvedInverseDensity_nonneg (p : ℂ[X]) (τ θ ε r : ℝ) :
    0 ≤ curvedInverseDensity p τ θ ε r := by unfold curvedInverseDensity; positivity
theorem exterior_curved_ray_length_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hs : 1 < curvedRayStart τ R) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    HasSum (fun jk => ∫ r in Ioo (curvedRayStart τ R) (1/τ),
        curvedPairTerm p.natDegree a x τ 0 1 jk r)
      (((μH[1] (p.eval ⁻¹' (mobius ((τ : ℂ)*I) ''
        (Complex.ofReal '' Ioi R)))).toReal : ℝ) : ℂ) := by
  dsimp only
  let s := curvedRayStart τ R
  have hst := (curvedRayStart_mem τ R hτ hR).2
  obtain ⟨hi, hsum⟩ := exterior_curved_integral_hasSum p hp hn hcv g H hg0 hga hg hHa hH
    τ 0 1 s hτ hs hst
  have hpoint (r : ℝ) (hr : r ∈ Ioo s (1/τ)) :
      ENNReal.ofReal (curvedInverseDensity p τ 0 1 r) =
        ENNReal.ofReal (1/Real.sqrt (1-(τ*r)^2))*inverseSpeed p (curvedTargetArm τ r) := by
    have hr0 : 0 < r := zero_lt_one.trans (hs.trans hr.1)
    have htr : |τ*r| ≤ 1 := by
      rw [abs_of_pos (mul_pos hτ hr0)]
      nlinarith [(lt_div_iff₀ hτ).mp hr.2]
    have hfinite : inverseSpeed p (curvedTargetArm τ r) ≠ ⊤ := by
      rw [curvedTargetArm_eq_polar τ r htr,
        exterior_inverse_speed_polar p hp hn hcv g H hg0 hga hg hH r _ (hs.trans hr.1)]
      exact ENNReal.ofReal_ne_top
    unfold curvedInverseDensity
    rw [one_mul, zero_add, ← curvedTargetArm_eq_polar τ r htr]
    rw [div_eq_mul_inv, mul_comm, ← one_div, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hfinite]
  have he : μH[1] (p.eval ⁻¹' (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Ioi R))) =
      ENNReal.ofReal (∫ r in Ioo s (1/τ), curvedInverseDensity p τ 0 1 r) := by
    rw [inverse_mobius_ray_radial_length p hn τ R hτ hR,
      ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (curvedInverseDensity_nonneg p τ 0 1))]
    exact setLIntegral_congr_fun measurableSet_Ioo (fun r hr => (hpoint r hr).symm)
  rw [he, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
    (fun r _ => curvedInverseDensity_nonneg p τ 0 1 r))]
  exact hsum
end EHP
end
section
open Polynomial Complex Set MeasureTheory
open scoped Topology ENNReal ComplexConjugate
namespace EHP
theorem inverseSpeed_neg_polynomial (p : ℂ[X]) (w : ℂ) :
    inverseSpeed (-p) w = inverseSpeed p (-w) := by
  simp only [inverseSpeed_eq_indicator_sum, eval_neg, derivative_neg,
    nnnorm_neg, neg_eq_iff_eq_neg]
theorem mobius_neg_target (β w : ℂ) : mobius (-β) w = -mobius β (-w) := by
  simp only [mobius, neg_mul, mul_neg, sub_neg_eq_add, neg_div, neg_neg]
theorem mobius_imaginary_real_reflection (τ r : ℝ) :
    mobius ((τ : ℂ)*I) (-r : ℂ) = -conj (mobius ((τ : ℂ)*I) (r : ℂ)) := by
  simp only [Pi.neg_apply, mobius, map_div₀, map_sub, map_mul, map_one,
    conj_ofReal, conj_I, mul_neg, neg_mul, neg_div]
theorem inverse_mobius_negative_ray_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ R : ℝ) :
    μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R)) =
      ∫⁻ r in Ioi R, ENNReal.ofReal (1/‖1-(τ : ℂ)*I*(r : ℂ)‖^2)*
        inverseSpeed p (mobius ((τ : ℂ)*I) (-r : ℂ)) := by
  have hd : 0 < (-p).natDegree := by simpa only [natDegree_neg] using hn
  have hh := inverse_mobius_real_Ioi_length (-p) hd (-τ) R
  have hm (r : ℝ) : mobius (((-τ : ℝ) : ℂ)*I) (r : ℂ) =
      -mobius ((τ : ℂ)*I) (-r : ℂ) := by
    rw [Complex.ofReal_neg, neg_mul]
    exact mobius_neg_target _ _
  have hset : (-p).eval ⁻¹' (mobius (((-τ : ℝ) : ℂ)*I) '' (Complex.ofReal '' Ioi R)) =
      p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R) := by
    ext z
    simp only [mem_preimage, mem_image, eval_neg]
    constructor
    · rintro ⟨w, ⟨r, hr, rfl⟩, he⟩
      rw [hm] at he
      exact ⟨r, hr, neg_injective he⟩
    · rintro ⟨r, hr, he⟩
      exact ⟨r, ⟨r, hr, rfl⟩, by rw [hm, he]⟩
  rw [hset] at hh
  refine hh.trans (setLIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_))
  rw [inverseSpeed_neg_polynomial, hm, neg_neg,
    norm_imaginary_mobius_denominator_sq, norm_imaginary_mobius_denominator_sq, neg_sq]
theorem inverse_mobius_negative_ray_radial_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) :
    μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R)) =
    ∫⁻ ρ in Ioo (curvedRayStart τ R) (1/τ),
      ENNReal.ofReal (1/Real.sqrt (1-(τ*ρ)^2))*inverseSpeed p (-conj (curvedTargetArm τ ρ)) := by
  rw [inverse_mobius_negative_ray_length p hn τ R]
  simp_rw [mobius_imaginary_real_reflection]
  exact lintegral_mobius_ray_radial τ R hτ hR (fun w => inverseSpeed p (-conj w))
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace EHP
theorem exterior_curved_negative_ray_length_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hs : 1 < curvedRayStart τ R) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    HasSum (fun jk => ∫ r in Ioo (curvedRayStart τ R) (1/τ),
        curvedPairTerm p.natDegree a x τ Real.pi (-1) jk r)
      (((μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R))).toReal : ℝ) : ℂ) := by
  dsimp only
  let s := curvedRayStart τ R
  have hst := (curvedRayStart_mem τ R hτ hR).2
  obtain ⟨hi, hsum⟩ := exterior_curved_integral_hasSum p hp hn hcv g H hg0 hga hg hHa hH
    τ Real.pi (-1) s hτ hs hst
  have hpoint (r : ℝ) (hr : r ∈ Ioo s (1/τ)) :
      ENNReal.ofReal (curvedInverseDensity p τ Real.pi (-1) r) =
        ENNReal.ofReal (1/Real.sqrt (1-(τ*r)^2))*inverseSpeed p (-conj (curvedTargetArm τ r)) := by
    have hr0 : 0 < r := zero_lt_one.trans (hs.trans hr.1)
    have htr : |τ*r| ≤ 1 := by
      rw [abs_of_pos (mul_pos hτ hr0)]
      nlinarith [(lt_div_iff₀ hτ).mp hr.2]
    have hfinite : inverseSpeed p (-conj (curvedTargetArm τ r)) ≠ ⊤ := by
      rw [curvedTargetArm_negative_eq_polar τ r htr,
        exterior_inverse_speed_polar p hp hn hcv g H hg0 hga hg hH r _ (hs.trans hr.1)]
      exact ENNReal.ofReal_ne_top
    unfold curvedInverseDensity
    rw [neg_one_mul, ← sub_eq_add_neg, ← curvedTargetArm_negative_eq_polar τ r htr]
    rw [div_eq_mul_inv, mul_comm, ← one_div, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hfinite]
  have he : μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R)) =
      ENNReal.ofReal (∫ r in Ioo s (1/τ), curvedInverseDensity p τ Real.pi (-1) r) := by
    rw [inverse_mobius_negative_ray_radial_length p hn τ R hτ hR,
      ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (curvedInverseDensity_nonneg p τ Real.pi (-1)))]
    exact setLIntegral_congr_fun measurableSet_Ioo (fun r hr => (hpoint r hr).symm)
  rw [he, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
    (fun r _ => curvedInverseDensity_nonneg p τ Real.pi (-1) r))]
  exact hsum
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace EHP
def straightPairTerm (n : ℕ) (a : ℕ → ℂ) (x θ : ℝ)
    (jk : ℕ × ℕ) (r : ℝ) : ℂ :=
  if jk = (0,0) then 0 else
    if (jk.1 : ZMod n) = (jk.2 : ZMod n) then inversePairTerm a x r θ jk else 0
theorem nonzero_congruent_pair_sum_ge_two (n : ℕ) (hn : 2 ≤ n) (jk : ℕ × ℕ)
    (hjk : jk ≠ (0,0)) (hc : (jk.1 : ZMod n) = (jk.2 : ZMod n)) :
    2 ≤ jk.1+jk.2 := by
  have he := (ZMod.natCast_eq_natCast_iff' jk.1 jk.2 n).mp hc
  by_contra h
  have hj : jk.1 < n := by omega
  have hk : jk.2 < n := by omega
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at he
  apply hjk
  apply Prod.ext <;> dsimp only <;> omega
theorem straightPairTerm_bound (n : ℕ) (hn : 2 ≤ n) (a : ℕ → ℂ)
    (x θ s r : ℝ) (hx : 0 < x) (hs : 0 < s) (hr : s ≤ r) (jk : ℕ × ℕ) :
    ‖straightPairTerm n a x θ jk r‖ ≤
      (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x))*
        (s^(2*x)*r^(-1-x)) := by
  have hr0 : 0 < r := hs.trans_le hr
  unfold straightPairTerm
  split_ifs with hzero hc
  · rw [norm_zero]; positivity
  · have hsum : (2 : ℝ) ≤ (jk.1 : ℝ)+(jk.2 : ℝ) := by
      exact_mod_cast nonzero_congruent_pair_sum_ge_two n hn jk hzero hc
    have hp : r^((2-(jk.1 : ℝ)-(jk.2 : ℝ))*x) ≤ s^((2-(jk.1 : ℝ)-(jk.2 : ℝ))*x) :=
      Real.rpow_le_rpow_of_nonpos hs hr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le)
    have he : r^(x-1)*r^(-(jk.1 : ℝ)*x)*r^(-(jk.2 : ℝ)*x) =
        r^(-1-x)*r^((2-(jk.1 : ℝ)-(jk.2 : ℝ))*x) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
      congr 1
      ring
    have hf : s^((2-(jk.1 : ℝ)-(jk.2 : ℝ))*x) =
        s^(2*x)*s^(-(jk.1 : ℝ)*x)*s^(-(jk.2 : ℝ)*x) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1
      ring
    rw [inversePairTerm_norm a x r θ hr0 jk]
    calc
      _ = (‖a jk.1‖*‖a jk.2‖)*(r^(x-1)*r^(-(jk.1 : ℝ)*x)*r^(-(jk.2 : ℝ)*x)) := by ring
      _ = (‖a jk.1‖*‖a jk.2‖)*r^(-1-x)*r^((2-(jk.1 : ℝ)-(jk.2 : ℝ))*x) := by rw [he]; ring
      _ ≤ (‖a jk.1‖*‖a jk.2‖)*r^(-1-x)*s^((2-(jk.1 : ℝ)-(jk.2 : ℝ))*x) := by gcongr
      _ = _ := by rw [hf]; ring
  · rw [norm_zero]; positivity
theorem straightPairTerm_measurable (n : ℕ) (a : ℕ → ℂ) (x θ : ℝ)
    (jk : ℕ × ℕ) : Measurable (straightPairTerm n a x θ jk) := by
  unfold straightPairTerm
  split_ifs
  · exact measurable_const
  · unfold inversePairTerm
    fun_prop
  · exact measurable_const
def straightInverseRelativeDensity (p : ℂ[X]) (θ r : ℝ) : ℝ :=
  (inverseSpeed p ((r : ℂ)*Complex.exp ((θ : ℂ)*I))).toReal -
    r^((p.natDegree : ℝ)⁻¹-1)
set_option maxHeartbeats 3000000 in
theorem exterior_straight_pair_integral_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (θ s : ℝ) (hs : 1 < s) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    IntegrableOn (straightInverseRelativeDensity p θ) (Ioi s) ∧
      HasSum (fun jk => ∫ r in Ioi s, straightPairTerm p.natDegree a x θ jk r)
        ((∫ r in Ioi s, straightInverseRelativeDensity p θ r : ℝ) : ℂ) := by
  dsimp only
  let x : ℝ := (p.natDegree : ℝ)⁻¹
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
  have hn0 : 0 < p.natDegree := by omega
  have hx : 0 < x := inv_pos.mpr (by exact_mod_cast hn0)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have ha := analytic_exterior_weight_summable H hHa s x hs hx
  have hprod : Summable (fun jk : ℕ × ℕ =>
      (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x))) :=
    ha.mul_of_nonneg ha (fun j => by positivity) (fun j => by positivity)
  have hmi := ((inverseSpeed_measurable p hn0).comp
    (show Measurable (fun r : ℝ => (r : ℂ)*Complex.exp ((θ : ℂ)*I)) by fun_prop)).ennreal_toReal
  have hmf : Measurable (fun r => ((straightInverseRelativeDensity p θ r : ℝ) : ℂ)) := by
    exact Complex.continuous_ofReal.measurable.comp (hmi.sub (by fun_prop))
  have hsum (r : ℝ) (hr : r ∈ Ioi s) :
      HasSum (fun jk => straightPairTerm p.natDegree a x θ jk r)
        ((straightInverseRelativeDensity p θ r : ℝ) : ℂ) := by
    have hh := hasSum_ite_sub_hasSum
      (exterior_inverse_speed_pair_hasSum p hp hn0 hcv g H hg0 hga hg hHa hH r θ (hs.trans hr)) (0,0)
    have hpow : -1-((0 : ℝ)-1)*(p.natDegree : ℝ)⁻¹ = (p.natDegree : ℝ)⁻¹-1 := by ring
    simpa only [straightPairTerm, inversePairTerm, straightInverseRelativeDensity,
      iteratedDeriv_zero, hH0, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
      div_one, map_one, mul_one, one_mul, zero_add, sub_self, neg_zero, zero_mul,
      Complex.ofReal_zero, Complex.exp_zero, ite_true, hpow, Complex.ofReal_sub, a, x] using hh
  have hiB : IntegrableOn (fun r : ℝ => s^(2*x)*r^(-1-x)) (Ioi s) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1-x < -1) hs0).const_mul _
  obtain ⟨hi, hiS⟩ := separated_series_integral (volume.restrict (Ioi s))
    (fun jk r => straightPairTerm p.natDegree a x θ jk r)
    (fun r => ((straightInverseRelativeDensity p θ r : ℝ) : ℂ))
    (fun jk : ℕ × ℕ => (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x)))
    (fun r => s^(2*x)*r^(-1-x)) hprod hiB
    (fun jk => (straightPairTerm_measurable p.natDegree a x θ jk).aestronglyMeasurable)
    hmf.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact fun jk => straightPairTerm_bound p.natDegree hn a x θ s r hx hs0 hr.le jk)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hsum r hr)
  refine ⟨?_, ?_⟩
  · change Integrable (straightInverseRelativeDensity p θ) (volume.restrict (Ioi s))
    simpa using hi.re
  · simpa only [integral_complex_ofReal, a, x] using hiS
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace EHP
theorem curvedPairTerm_integrable (n : ℕ) (a : ℕ → ℂ) (x τ θ ε s : ℝ)
    (hx : 0 < x) (hτ : 0 < τ) (hs : 0 < s) (hst : s < 1/τ) (jk : ℕ × ℕ) :
    IntegrableOn (curvedPairTerm n a x τ θ ε jk) (Ioo s (1/τ)) := by
  obtain ⟨hiW, _⟩ := curvedRayWeight_integral_bound τ 2 s hτ (by norm_num) hs hst
  have hi := (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp hiW).mono_set
    Ioo_subset_Ioc_self).const_mul ((1/τ)^(x+1))
  have hm := (hi.const_mul
    ((‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x))))
  apply Integrable.mono' hm (curvedPairTerm_measurable n a x τ θ ε jk).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact curvedPairTerm_bound n a x τ θ ε s r hx hτ hs hr.1.le hr.2 jk
theorem curvedPairTerm_zero_pair (n : ℕ) (a : ℕ → ℂ) (x τ θ ε r : ℝ)
    (ha0 : a 0 = 1) :
    curvedPairTerm n a x τ θ ε (0,0) r =
      ((r^(x-1)/Real.sqrt (1-(τ*r)^2) : ℝ) : ℂ) := by
  simp only [curvedPairTerm, inversePairTerm, ha0, Nat.cast_zero, ite_true,
    map_one, one_mul, zero_add, sub_self, neg_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, mul_one]
  rw [show -1-((0 : ℝ)-1)*x = x-1 by ring, Complex.ofReal_div]
def relativeCurvedPairTerm (n : ℕ) (a : ℕ → ℂ) (x τ θ ε : ℝ)
    (jk : ℕ × ℕ) (r : ℝ) : ℂ :=
  if jk = (0,0) then 0 else curvedPairTerm n a x τ θ ε jk r
def curvedInverseRelativeDensity (p : ℂ[X]) (τ θ ε r : ℝ) : ℝ :=
  curvedInverseDensity p τ θ ε r - r^((p.natDegree : ℝ)⁻¹-1)/Real.sqrt (1-(τ*r)^2)
theorem exterior_curved_relative_integral_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ θ ε s : ℝ) (hτ : 0 < τ) (hs : 1 < s) (hst : s < 1/τ) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    IntegrableOn (curvedInverseRelativeDensity p τ θ ε) (Ioo s (1/τ)) ∧
      HasSum (fun jk => ∫ r in Ioo s (1/τ), relativeCurvedPairTerm p.natDegree a x τ θ ε jk r)
        ((∫ r in Ioo s (1/τ), curvedInverseRelativeDensity p τ θ ε r : ℝ) : ℂ) := by
  dsimp only
  let x : ℝ := (p.natDegree : ℝ)⁻¹
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
  have ha0 : a 0 = 1 := by simp [a, hH0]
  have hx : 0 < x := inv_pos.mpr (by exact_mod_cast hn)
  obtain ⟨hi, hsum⟩ := exterior_curved_integral_hasSum p hp hn hcv g H hg0 hga hg hHa hH
    τ θ ε s hτ hs hst
  have hi0 := curvedPairTerm_integrable p.natDegree a x τ θ ε s hx hτ
    (zero_lt_one.trans hs) hst (0,0)
  have hfun0 : curvedPairTerm p.natDegree a x τ θ ε (0,0) =
      fun r : ℝ => ((r^(x-1)/Real.sqrt (1-(τ*r)^2) : ℝ) : ℂ) := by
    funext r
    exact curvedPairTerm_zero_pair _ _ _ _ _ _ _ ha0
  rw [hfun0] at hi0
  have hiM : IntegrableOn (fun r : ℝ => r^(x-1)/Real.sqrt (1-(τ*r)^2)) (Ioo s (1/τ)) := by
    (have h := hi0.re; simp only [RCLike.re_eq_complex_re] at h; exact h)
  refine ⟨hi.sub hiM, ?_⟩
  have hh := hasSum_ite_sub_hasSum hsum (0,0)
  have hzero : (∫ r in Ioo s (1/τ), curvedPairTerm p.natDegree a x τ θ ε (0,0) r) =
      ((∫ r in Ioo s (1/τ), r^(x-1)/Real.sqrt (1-(τ*r)^2) : ℝ) : ℂ) := by
    simp_rw [curvedPairTerm_zero_pair _ _ _ _ _ _ _ ha0]
    rw [integral_complex_ofReal]
  have he (jk : ℕ × ℕ) :
      (if jk = (0,0) then 0 else ∫ r in Ioo s (1/τ), curvedPairTerm p.natDegree a x τ θ ε jk r) =
        ∫ r in Ioo s (1/τ), relativeCurvedPairTerm p.natDegree a x τ θ ε jk r := by
    unfold relativeCurvedPairTerm
    by_cases h : jk = (0,0) <;> simp only [h, ite_true, ite_false, integral_zero]
  change HasSum (fun jk : ℕ × ℕ => if jk = (0,0) then 0 else
    ∫ r in Ioo s (1/τ), curvedPairTerm p.natDegree a x τ θ ε jk r)
    (((∫ r in Ioo s (1/τ), curvedInverseDensity p τ θ ε r : ℝ) : ℂ) -
    (∫ r in Ioo s (1/τ), curvedPairTerm p.natDegree a x τ θ ε (0,0) r)) at hh
  simp only [he, hzero, ← Complex.ofReal_sub, ← integral_sub hi hiM] at hh
  exact hh
end EHP
end
section
open Real Complex Set MeasureTheory Filter
open scoped Topology
namespace EHP
theorem arcsin_linear_upper (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.arcsin y ≤ Real.pi/2*y := by
  have hh := Real.mul_le_sin (Real.arcsin_nonneg.mpr hy) (Real.arcsin_le_pi_div_two y)
  rw [Real.sin_arcsin (by linarith) hy1] at hh
  have h2 : 2*Real.arcsin y ≤ y*Real.pi := by
    apply (div_le_iff₀ Real.pi_pos).mp
    simpa only [div_mul_eq_mul_div] using hh
  nlinarith
theorem curved_phase_error (m y : ℝ) (hy : 0 ≤ y) (hy1 : y < 1) :
    ‖Complex.exp (Complex.I*((m*Real.arcsin y : ℝ) : ℂ)) /
        (Real.sqrt (1-y^2) : ℂ) - 1‖ ≤
      (1+Real.pi*|m|/2)*y/Real.sqrt (1-y^2) := by
  let g : ℝ := Real.sqrt (1-y^2)
  let e : ℂ := Complex.exp (Complex.I*((m*Real.arcsin y : ℝ) : ℂ))
  have hd : 0 < 1-y^2 := by nlinarith
  have hg : 0 < g := Real.sqrt_pos.mpr hd
  have hg1 : g ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg y])
  have hg2 : g^2 = 1-y^2 := Real.sq_sqrt hd.le
  have hgap : 1-g ≤ y := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1.le)]
  have hphase : ‖e-1‖ ≤ |m| *Real.arcsin y := by
    have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x := m*Real.arcsin y)
    simpa only [e, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.arcsin_nonneg.mpr hy)] using hh
  have hphase' : ‖e-1‖ ≤ Real.pi*|m|/2*y :=
    hphase.trans (by nlinarith [mul_le_mul_of_nonneg_left (arcsin_linear_upper y hy hy1.le) (abs_nonneg m)])
  have he : e/(g : ℂ)-1 = (e-1)/(g : ℂ)+((1-g : ℝ) : ℂ)/(g : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hg.ne']
    ring
  change ‖e/(g : ℂ)-1‖ ≤ (1+Real.pi*|m|/2)*y/g
  rw [he]
  calc
    _ ≤ ‖(e-1)/(g : ℂ)‖+‖((1-g : ℝ) : ℂ)/(g : ℂ)‖ := norm_add_le _ _
    _ = (‖e-1‖+(1-g))/g := by
      simp only [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hg,
        abs_of_nonneg (sub_nonneg.mpr hg1)]
      ring
    _ ≤ _ := (div_le_div_iff_of_pos_right hg).mpr (by nlinarith)
def curvedRayIntegrand (τ v m r : ℝ) : ℂ :=
  Complex.exp (Complex.I*((m*Real.arcsin (τ*r) : ℝ) : ℂ)) *
    ((r^(-1-v) : ℝ) : ℂ) / (Real.sqrt (1-(τ*r)^2) : ℂ)
theorem curvedRayIntegrand_error_bound (τ v m r : ℝ)
    (hτ : 0 < τ) (hr : 0 < r) (hrt : r < 1/τ) :
    ‖curvedRayIntegrand τ v m r-((r^(-1-v) : ℝ) : ℂ)‖ ≤
      (1+Real.pi*|m|/2)*τ*curvedRayWeight τ v r := by
  have htr : 0 ≤ τ*r := by positivity
  have htr1 : τ*r < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hrt]
  have hpow : r^(-1-v)*r = r^(-v) := by
    calc
      r^(-1-v)*r = r^(-1-v)*r^(1 : ℝ) := by rw [Real.rpow_one]
      _ = r^(-1-v+1) := (Real.rpow_add hr _ _).symm
      _ = _ := by congr 1; ring
  have he : curvedRayIntegrand τ v m r-((r^(-1-v) : ℝ) : ℂ) =
      ((r^(-1-v) : ℝ) : ℂ)*(Complex.exp (Complex.I*((m*Real.arcsin (τ*r) : ℝ) : ℂ)) /
        (Real.sqrt (1-(τ*r)^2) : ℂ)-1) := by unfold curvedRayIntegrand; ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  calc
    _ ≤ r^(-1-v)*((1+Real.pi*|m|/2)*(τ*r)/Real.sqrt (1-(τ*r)^2)) :=
      mul_le_mul_of_nonneg_left (curved_phase_error m (τ*r) htr htr1)
        (Real.rpow_nonneg hr.le _)
    _ = _ := by
      unfold curvedRayWeight
      calc
        _ = (1+Real.pi*|m|/2)*τ*(r^(-1-v)*r)/Real.sqrt (1-(τ*r)^2) := by ring
        _ = _ := by rw [hpow]; ring
theorem curvedRayIntegrand_error_integral (τ v m s : ℝ)
    (hτ : 0 < τ) (hv : 1 < v) (hs : 0 < s) (hst : s < 1/τ) :
    IntervalIntegrable (fun r => curvedRayIntegrand τ v m r-((r^(-1-v) : ℝ) : ℂ)) volume s (1/τ) ∧
      ‖∫ r in s..(1/τ), curvedRayIntegrand τ v m r-((r^(-1-v) : ℝ) : ℂ)‖ ≤
        (1+Real.pi*|m|/2)*τ*s^(1-v)/min (v-1) 1 := by
  obtain ⟨hiW, hW⟩ := curvedRayWeight_integral_bound τ v s hτ hv hs hst
  have hC : 0 ≤ (1+Real.pi*|m|/2)*τ := by positivity
  have hiB := hiW.const_mul ((1+Real.pi*|m|/2)*τ)
  have hm : Measurable (fun r => curvedRayIntegrand τ v m r-((r^(-1-v) : ℝ) : ℂ)) := by
    unfold curvedRayIntegrand
    fun_prop
  have hbound : ∀ᵐ r : ℝ ∂volume, r ∈ Ioc s (1/τ) →
      ‖curvedRayIntegrand τ v m r-((r^(-1-v) : ℝ) : ℂ)‖ ≤
        (1+Real.pi*|m|/2)*τ*curvedRayWeight τ v r := by
    filter_upwards [volume.ae_ne (1/τ)] with r hr0
    intro hr
    exact curvedRayIntegrand_error_bound τ v m r hτ (hs.trans hr.1)
      (hr.2.lt_of_ne hr0)
  refine ⟨hiB.mono_fun' hm.aestronglyMeasurable ?_, ?_⟩
  · rw [uIoc_of_le hst.le]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr hbound
  · have hh := intervalIntegral.norm_integral_le_of_norm_le hst.le hbound hiB
    rw [intervalIntegral.integral_const_mul] at hh
    exact hh.trans (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hW hC)
end EHP
end
section
open Real Complex Set MeasureTheory Filter
open scoped Topology
namespace EHP
def curvedRayKernelBound (v m : ℝ) : ℝ :=
  1+1/v+(1+Real.pi*m/2)/min (v-1) 1
theorem curvedRay_one_arm_bound (R τ v m : ℝ)
    (hR : 0 < R) (hτ : 0 < τ) (hv : 1 < v) (hsmall : τ*R ≤ 1/2) :
    let s := curvedRayStart τ R
    IntervalIntegrable (curvedRayIntegrand τ v m) volume s (1/τ) ∧
      ‖(∫ r in s..(1/τ), curvedRayIntegrand τ v m r) -
        ((∫ r in Ioi R, r^(-1-v) : ℝ) : ℂ)‖ ≤
          τ*s^(1-v)*curvedRayKernelBound v |m| := by
  dsimp only
  let s := curvedRayStart τ R
  obtain ⟨hs, hsR, hRT, _⟩ := curvedRayStart_bounds τ R hτ hR hsmall
  have hst : s < 1/τ := hsR.trans_lt hRT
  obtain ⟨hiE, hE⟩ := curvedRayIntegrand_error_integral τ v m s hτ hv hs hst
  have hcP : ContinuousOn (fun r : ℝ => ((r^(-1-v) : ℝ) : ℂ)) (uIcc s (1/τ)) := by
    rw [uIcc_of_le hst.le]
    intro r hr
    exact (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const r (-1-v) (Or.inl (hs.trans_le hr.1).ne'))).continuousWithinAt
  have hiP := hcP.intervalIntegrable (μ := volume)
  have hiC : IntervalIntegrable (curvedRayIntegrand τ v m) volume s (1/τ) := by
    have hh := hiE.add hiP
    simpa only [sub_add_cancel] using hh
  refine ⟨hiC, ?_⟩
  rw [intervalIntegral.integral_sub hiC hiP, intervalIntegral.integral_ofReal] at hE
  have hiS : IntegrableOn (fun r : ℝ => r^(-1-v)) (Ioi s) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hs
  have heST := intervalIntegral.integral_Ioi_sub_Ioi hiS hst.le
  have heSR := intervalIntegral.integral_Ioi_sub_Ioi hiS hsR
  have he : (∫ r in s..(1/τ), r^(-1-v)) - (∫ r in Ioi R, r^(-1-v)) =
      (∫ r in s..R, r^(-1-v)) - (∫ r in Ioi (1/τ), r^(-1-v)) := by linarith
  have hdecomp : (∫ r in s..(1/τ), curvedRayIntegrand τ v m r) -
      ((∫ r in Ioi R, r^(-1-v) : ℝ) : ℂ) =
      ((∫ r in s..(1/τ), curvedRayIntegrand τ v m r) -
        ((∫ r in s..(1/τ), r^(-1-v) : ℝ) : ℂ)) +
        ((∫ r in s..R, r^(-1-v) : ℝ) : ℂ) -
        ((∫ r in Ioi (1/τ), r^(-1-v) : ℝ) : ℂ) := by
    have hh := congrArg Complex.ofReal he
    push_cast at hh
    linear_combination hh
  obtain ⟨_, hsmallEnd⟩ := curvedRay_endpoint_integral_bound τ R v hτ hR hv hsmall
  obtain ⟨_, hlargeEnd⟩ := curvedRay_infinite_tail_bound τ s v hτ hs hv hst.le
  have hsmallNonneg : 0 ≤ ∫ r in s..R, r^(-1-v) :=
    intervalIntegral.integral_nonneg hsR (fun r hr => Real.rpow_nonneg (hs.trans_le hr.1).le _)
  have hlargeNonneg : 0 ≤ ∫ r in Ioi (1/τ), r^(-1-v) :=
    setIntegral_nonneg measurableSet_Ioi
      (fun r hr => Real.rpow_nonneg ((one_div_pos.mpr hτ).trans hr).le _)
  rw [hdecomp]
  calc
    _ ≤ ‖(∫ r in s..(1/τ), curvedRayIntegrand τ v m r) -
        ((∫ r in s..(1/τ), r^(-1-v) : ℝ) : ℂ)‖ +
        ‖((∫ r in s..R, r^(-1-v) : ℝ) : ℂ)‖ +
        ‖((∫ r in Ioi (1/τ), r^(-1-v) : ℝ) : ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖(∫ r in s..(1/τ), curvedRayIntegrand τ v m r) -
        ((∫ r in s..(1/τ), r^(-1-v) : ℝ) : ℂ)‖ +
        (∫ r in s..R, r^(-1-v)) + (∫ r in Ioi (1/τ), r^(-1-v)) := by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hsmallNonneg, abs_of_nonneg hlargeNonneg]
    _ ≤ (1+Real.pi*|m|/2)*τ*s^(1-v)/min (v-1) 1 +
        τ*s^(1-v) + τ*s^(1-v)/v := by gcongr
    _ = _ := by unfold curvedRayKernelBound; ring
end EHP
end
section
open Complex Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace EHP
theorem inversePairTerm_factor (a : ℕ → ℂ) (x θ r : ℝ) (jk : ℕ × ℕ) :
    inversePairTerm a x r θ jk =
      (a jk.1*conj (a jk.2)*Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I))*
        ((r^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ) := by
  unfold inversePairTerm
  ring
theorem curvedPairTerm_factor (n : ℕ) (a : ℕ → ℂ) (x τ θ ε r : ℝ)
    (jk : ℕ × ℕ) (hjk : (jk.1 : ZMod n) = (jk.2 : ZMod n)) :
    curvedPairTerm n a x τ θ ε jk r =
      (a jk.1*conj (a jk.2)*Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I))*
        curvedRayIntegrand τ (((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x)
          (-((jk.1 : ℝ)-(jk.2 : ℝ))*x*ε) r := by
  simp only [curvedPairTerm, hjk, ite_true, inversePairTerm, curvedRayIntegrand]
  have he : (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*(θ+ε*Real.arcsin (τ*r)) : ℝ) : ℂ)*I) =
      (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I) +
        I*(((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*ε)*Real.arcsin (τ*r) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, Complex.exp_add]
  ring
theorem curved_pair_change_bound (n : ℕ) (a : ℕ → ℂ) (x τ θ ε R : ℝ)
    (hτ : 0 < τ) (hR : 0 < R) (hsmall : τ*R ≤ 1/2) (hε : |ε| = 1)
    (jk : ℕ × ℕ) (hjk : (jk.1 : ZMod n) = (jk.2 : ZMod n))
    (hv : 1 < ((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) :
    let s := curvedRayStart τ R
    ‖(∫ r in s..(1/τ), curvedPairTerm n a x τ θ ε jk r) -
      (∫ r in Ioi R, inversePairTerm a x r θ jk)‖ ≤
      τ*s^(1+x)*‖a jk.1‖*‖a jk.2‖*
        curvedRayKernelBound (((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x)
          |((jk.1 : ℝ)-(jk.2 : ℝ))*x| * s^(-((jk.1 : ℝ)+(jk.2 : ℝ))*x) := by
  dsimp only
  let s := curvedRayStart τ R
  let v := ((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x
  let m := ((jk.1 : ℝ)-(jk.2 : ℝ))*x
  let C : ℂ := a jk.1*conj (a jk.2)*Complex.exp (((-m*θ : ℝ) : ℂ)*I)
  have hC : ‖C‖ = ‖a jk.1‖*‖a jk.2‖ := by
    simp only [C, norm_mul, norm_conj, norm_exp_ofReal_mul_I, mul_one]
  have hcurved : (∫ r in s..(1/τ), curvedPairTerm n a x τ θ ε jk r) =
      C*∫ r in s..(1/τ), curvedRayIntegrand τ v (-m*ε) r := by
    simp_rw [curvedPairTerm_factor n a x τ θ ε _ jk hjk]
    rw [intervalIntegral.integral_const_mul]
    simp only [C, m, v, neg_mul]
  have hstraight : (∫ r in Ioi R, inversePairTerm a x r θ jk) =
      C*((∫ r in Ioi R, r^(-1-v) : ℝ) : ℂ) := by
    simp_rw [inversePairTerm_factor]
    rw [integral_const_mul, integral_complex_ofReal]
    simp only [C, m, v, neg_mul]
  obtain ⟨_, hbound⟩ := curvedRay_one_arm_bound R τ v (-m*ε) hR hτ hv hsmall
  have hm : |-m*ε| = |m| := by rw [abs_mul, abs_neg, hε, mul_one]
  rw [hm] at hbound
  have hs : 0 < s := (curvedRayStart_bounds τ R hτ hR hsmall).1
  have hp : s^(1-v) = s^(1+x)*s^(-((jk.1 : ℝ)+(jk.2 : ℝ))*x) := by
    rw [← Real.rpow_add hs]
    congr 1
    dsimp only [v]
    ring
  rw [hcurved, hstraight, ← mul_sub, norm_mul, hC]
  calc
    _ ≤ (‖a jk.1‖*‖a jk.2‖)*(τ*s^(1-v)*curvedRayKernelBound v |m|) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [hp]; dsimp only [v, m, s]; ring
end EHP
end
section
open scoped BigOperators
namespace EHP
set_option maxHeartbeats 800000 in
theorem symmetric_row_sum_bound {ι : Type*} (K : ι → ι → ℝ) (a : ι → ℝ) (T : ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hKs : ∀ i j, K i j = K j i)
    (hrow : ∀ i, Summable (K i)) (hT : ∀ i, (∑' j, K i j) ≤ T)
    (ha : ∀ i, 0 ≤ a i) (ha2 : Summable (fun i => (a i)^2)) :
    Summable (fun ij : ι × ι => K ij.1 ij.2*a ij.1*a ij.2) ∧
      (∑' ij : ι × ι, K ij.1 ij.2*a ij.1*a ij.2) ≤ T*(∑' i, (a i)^2) := by
  let A : ι × ι → ℝ := fun ij => (a ij.1)^2*K ij.1 ij.2
  have hA0 (ij : ι × ι) : 0 ≤ A ij := by
    change 0 ≤ (a ij.1)^2*K ij.1 ij.2
    exact mul_nonneg (sq_nonneg (a ij.1)) (hK ij.1 ij.2)
  have hrows (i : ι) : Summable (fun j => A (i,j)) := by
    change Summable (fun j => (a i)^2*K i j)
    exact (hrow i).mul_left ((a i)^2)
  have hrowBound (i : ι) : (∑' j, A (i,j)) ≤ T*(a i)^2 := by
    simp only [A, tsum_mul_left]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hT i) (sq_nonneg (a i))
  have houter : Summable (fun i => ∑' j, A (i,j)) :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg (fun j => hA0 (i,j)))
      hrowBound (ha2.mul_left T)
  have hA : Summable A := (summable_prod_of_nonneg hA0).mpr ⟨hrows, houter⟩
  have hABound : (∑' ij, A ij) ≤ T*(∑' i, (a i)^2) := by
    rw [hA.tsum_prod]
    have hh := Summable.tsum_le_tsum hrowBound houter (ha2.mul_left T)
    simpa only [tsum_mul_left] using hh
  let B : ι × ι → ℝ := fun ij => A (ij.2,ij.1)
  have hB : Summable B := (Equiv.prodComm ι ι).summable_iff.mpr hA
  have hBsum : (∑' ij, B ij) = ∑' ij, A ij := (Equiv.prodComm ι ι).tsum_eq A
  let C : ι × ι → ℝ := fun ij => (A ij+B ij)/2
  have hC : Summable C := (hA.add hB).div_const 2
  have hbound (ij : ι × ι) : K ij.1 ij.2*a ij.1*a ij.2 ≤ C ij := by
    have hsq := mul_nonneg (hK ij.1 ij.2) (sq_nonneg (a ij.1-a ij.2))
    dsimp only [C, B, A]
    rw [← hKs ij.1 ij.2]
    nlinarith only [hsq]
  have hnonneg (ij : ι × ι) : 0 ≤ K ij.1 ij.2*a ij.1*a ij.2 := by
    exact mul_nonneg (mul_nonneg (hK _ _) (ha _)) (ha _)
  have hsum := Summable.of_nonneg_of_le hnonneg hbound hC
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' ij, C ij := Summable.tsum_le_tsum hbound hsum hC
    _ = ∑' ij, A ij := by
      simp only [C, tsum_div_const, hA.tsum_add hB, hBsum]
      ring
    _ ≤ _ := hABound
end EHP
end
section
open scoped BigOperators
namespace EHP
theorem nonnegative_cauchy_sum {ι : Type*} (a b : ι → ℝ) (H A : ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable (fun i => (a i)^2)) (hb : Summable (fun i => (b i)^2))
    (hH : 0 ≤ H) (hA : 0 ≤ A)
    (haH : (∑' i, (a i)^2) ≤ H^2) (hbA : (∑' i, (b i)^2) ≤ A^2) :
    Summable (fun i => a i*b i) ∧ (∑' i, a i*b i) ≤ H*A := by
  have hbound (s : Finset ι) : (∑ i ∈ s, a i*b i) ≤ H*A := by
    have haS : Real.sqrt (∑ i ∈ s, (a i)^2) ≤ H := by
      have hh := Real.sqrt_le_sqrt ((ha.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans haH)
      simpa only [Real.sqrt_sq hH] using hh
    have hbS : Real.sqrt (∑ i ∈ s, (b i)^2) ≤ A := by
      have hh := Real.sqrt_le_sqrt ((hb.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans hbA)
      simpa only [Real.sqrt_sq hA] using hh
    exact (Real.sum_mul_le_sqrt_mul_sqrt s a b).trans
      (mul_le_mul haS hbS (Real.sqrt_nonneg _) hH)
  have hnonneg (i : ι) : 0 ≤ a i*b i := mul_nonneg (ha0 i) (hb0 i)
  have hs := summable_of_sum_le hnonneg hbound
  exact ⟨hs, hs.tsum_le_of_sum_le hbound⟩
end EHP
end
section
open scoped BigOperators
namespace EHP
def highPairKernel (n : ℕ) (x s : ℝ) (j k : ℕ) : ℝ :=
  if (j : ZMod n) = (k : ZMod n) ∧ 1 < ((j : ℝ)+(k : ℝ)-1)*x then
    curvedRayKernelBound (((j : ℝ)+(k : ℝ)-1)*x) |((j : ℝ)-(k : ℝ))*x| *
      s^(-((j : ℝ)+(k : ℝ))*x)
  else 0
theorem curvedRayKernelBound_nonneg (v m : ℝ) (hv : 1 < v) (hm : 0 ≤ m) :
    0 ≤ curvedRayKernelBound v m := by
  have hv0 : 0 < v := by linarith
  have hden : 0 < min (v-1) 1 := lt_min (by linarith) zero_lt_one
  unfold curvedRayKernelBound
  positivity
theorem highPairKernel_nonneg (n : ℕ) (x s : ℝ) (hs : 0 ≤ s) (j k : ℕ) :
    0 ≤ highPairKernel n x s j k := by
  unfold highPairKernel
  split_ifs with h
  · exact mul_nonneg (curvedRayKernelBound_nonneg _ _ h.2 (abs_nonneg _))
      (Real.rpow_nonneg hs _)
  · rfl
theorem highPairKernel_symm (n : ℕ) (x s : ℝ) (j k : ℕ) :
    highPairKernel n x s j k = highPairKernel n x s k j := by
  have hc : ((j : ZMod n) = (k : ZMod n) ∧ 1 < ((j : ℝ)+(k : ℝ)-1)*x) ↔
      ((k : ZMod n) = (j : ZMod n) ∧ 1 < ((k : ℝ)+(j : ℝ)-1)*x) := by
    simp only [eq_comm, add_comm]
  have hm : |((j : ℝ)-(k : ℝ))*x| = |((k : ℝ)-(j : ℝ))*x| := by
    rw [abs_mul, abs_mul, abs_sub_comm]
  unfold highPairKernel
  by_cases h : (j : ZMod n) = (k : ZMod n) ∧ 1 < ((j : ℝ)+(k : ℝ)-1)*x
  · rw [if_pos h, if_pos (hc.mp h), hm, add_comm (j : ℝ) (k : ℝ)]
  · rw [if_neg h, if_neg (fun hh => h (hc.mpr hh))]
theorem high_pair_quadratic_bound (n : ℕ) (x s T H : ℝ) (a : ℕ → ℂ)
    (hs : 0 ≤ s) (hT0 : 0 ≤ T)
    (hrow : ∀ j, Summable (fun k => highPairKernel n x s (j+2) (k+2)))
    (hT : ∀ j, (∑' k, highPairKernel n x s (j+2) (k+2)) ≤ T)
    (ha : Summable (fun j => ‖a (j+2)‖^2))
    (haH : (∑' j, ‖a (j+2)‖^2) ≤ H^2) :
    Summable (fun jk : ℕ × ℕ => highPairKernel n x s (jk.1+2) (jk.2+2)*
      ‖a (jk.1+2)‖*‖a (jk.2+2)‖) ∧
      (∑' jk : ℕ × ℕ, highPairKernel n x s (jk.1+2) (jk.2+2)*
        ‖a (jk.1+2)‖*‖a (jk.2+2)‖) ≤ T*H^2 := by
  obtain ⟨hS, hb⟩ := symmetric_row_sum_bound
    (fun j k => highPairKernel n x s (j+2) (k+2))
    (fun j => ‖a (j+2)‖) T
    (fun j k => highPairKernel_nonneg n x s hs (j+2) (k+2))
    (fun j k => highPairKernel_symm n x s (j+2) (k+2)) hrow hT
    (fun j => norm_nonneg _) ha
  exact ⟨hS, hb.trans (mul_le_mul_of_nonneg_left haH hT0)⟩
def curvedLinearWeight (x s : ℝ) (q : ℕ) : ℝ :=
  curvedRayKernelBound ((q : ℝ)+2-x) ((q : ℝ)+2)*s^(-((q : ℝ)+2))
theorem curvedLinearWeight_nonneg (x s : ℝ) (hx : x < 1) (hs : 0 ≤ s) (q : ℕ) :
    0 ≤ curvedLinearWeight x s q := by
  have hv : 1 < (q : ℝ)+2-x := by have hq := Nat.cast_nonneg (α := ℝ) q; linarith
  exact mul_nonneg (curvedRayKernelBound_nonneg _ _ hv (by positivity))
    (Real.rpow_nonneg hs _)
theorem multiples_square_sum_bound (n : ℕ) (hn : 0 < n) (a : ℕ → ℂ) (H : ℝ)
    (ha : Summable (fun j => ‖a (j+2)‖^2))
    (haH : (∑' j, ‖a (j+2)‖^2) ≤ H^2) :
    Summable (fun q => ‖a (n*(q+2))‖^2) ∧
      (∑' q, ‖a (n*(q+2))‖^2) ≤ H^2 := by
  let f : ℕ → ℕ := fun q => n*(q+2)-2
  have he (q : ℕ) : f q+2 = n*(q+2) := by
    dsimp only [f]
    apply Nat.sub_add_cancel
    nlinarith
  have hf : Function.Injective f := by
    intro q r h
    have hh : n*(q+2) = n*(r+2) := by rw [← he q, ← he r, h]
    have hqr : q+2 = r+2 := mul_left_cancel₀ hn.ne' hh
    omega
  have hsum : Summable (fun q => ‖a (n*(q+2))‖^2) := by
    have hh := ha.comp_injective hf
    change Summable (fun q => ‖a (f q+2)‖^2) at hh
    simpa only [he] using hh
  refine ⟨hsum, ?_⟩
  apply le_trans (Summable.tsum_le_tsum_of_inj f hf
    (fun _ _ => sq_nonneg _) (fun q => by rw [he]) hsum ha) haH
theorem high_pair_linear_bound (n : ℕ) (hn : 0 < n) (x s H A : ℝ) (a : ℕ → ℂ)
    (hx : x < 1) (hs : 0 ≤ s) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (ha : Summable (fun j => ‖a (j+2)‖^2))
    (haH : (∑' j, ‖a (j+2)‖^2) ≤ H^2)
    (hw : Summable (fun q => (curvedLinearWeight x s q)^2))
    (hwA : (∑' q, (curvedLinearWeight x s q)^2) ≤ A^2) :
    Summable (fun q => ‖a (n*(q+2))‖*curvedLinearWeight x s q) ∧
      (∑' q, ‖a (n*(q+2))‖*curvedLinearWeight x s q) ≤ H*A := by
  obtain ⟨haq, hqH⟩ := multiples_square_sum_bound n hn a H ha haH
  exact nonnegative_cauchy_sum (fun q => ‖a (n*(q+2))‖)
    (curvedLinearWeight x s) H A (fun _ => norm_nonneg _)
    (curvedLinearWeight_nonneg x s hx hs) haq hw hH hA hqH hwA
end EHP
end
section
open Complex Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace EHP
theorem low_congruent_pair_classification (n j k : ℕ) (hn : 2 ≤ n)
    (hc : (j : ZMod n) = (k : ZMod n)) (hs : j+k ≤ n+1) :
    j = k ∨ (j = 0 ∧ k = n) ∨ (j = n ∧ k = 0) := by
  have ordered (j k : ℕ) (hc : (j : ZMod n) = (k : ZMod n))
      (hs : j+k ≤ n+1) (hjk : j < k) : j = 0 ∧ k = n := by
    have he := (ZMod.natCast_eq_natCast_iff' j k n).mp hc
    have hjn : j < n := by omega
    have hkn : n ≤ k := by
      by_contra! hk
      rw [Nat.mod_eq_of_lt hjn, Nat.mod_eq_of_lt hk] at he
      omega
    have hk : k = n ∨ k = n+1 := by omega
    rcases hk with rfl | rfl
    · rw [Nat.mod_eq_of_lt hjn, Nat.mod_self] at he
      exact ⟨he, rfl⟩
    · rw [Nat.mod_eq_of_lt hjn, Nat.add_mod, Nat.mod_self,
        Nat.mod_eq_of_lt (show 1 < n by omega)] at he
      simp only [zero_add, Nat.mod_eq_of_lt (show 1 < n by omega)] at he
      omega
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact Or.inr (Or.inl (ordered j k hc hs hjk))
  · exact Or.inl hjk
  · have hh := ordered k j hc.symm (by omega) hjk
    exact Or.inr (Or.inr ⟨hh.2, hh.1⟩)
theorem pair_exponent_le_one_iff (n j k : ℕ) (hn : 0 < n) :
    ((j : ℝ)+(k : ℝ)-1)*(n : ℝ)⁻¹ ≤ 1 ↔ j+k ≤ n+1 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← div_eq_mul_inv, div_le_iff₀ hnR]
  constructor
  · intro h
    have hh : (j : ℝ)+(k : ℝ) ≤ (n : ℝ)+1 := by linarith
    exact_mod_cast hh
  · intro h
    have hh : (j : ℝ)+(k : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast h
    linarith
theorem first_pair_two_arm_phase (a : ℂ) (θ : ℝ) :
    (a*Complex.exp (((-θ : ℝ) : ℂ)*I) + conj a*Complex.exp ((θ : ℂ)*I) +
      a*Complex.exp (((-(Real.pi-θ) : ℝ) : ℂ)*I) +
      conj a*Complex.exp (((Real.pi-θ : ℝ) : ℂ)*I)).re = 4*a.im*Real.sin θ := by
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg,
    Real.cos_pi_sub, Real.sin_pi_sub]
  ring
end EHP
end
section
open Real Set MeasureTheory
open scoped Topology
namespace EHP
theorem curvedRayWeight_jacobian (τ v r : ℝ) (hr : 0 < r) :
    |1/(Real.sqrt (1+(τ*r)^2))^3| *
        curvedRayWeight τ (1+v) (curvedRayStart τ r) =
      r^(-1-v)*(Real.sqrt (1+(τ*r)^2))^(v-1) := by
  have hg := Real.sqrt_pos.mpr (show 0 < 1+(τ*r)^2 by positivity)
  rw [abs_of_pos (by positivity : 0 < 1/(Real.sqrt (1+(τ*r)^2))^3)]
  unfold curvedRayWeight
  rw [curvedRayStart_sqrt_identity]
  unfold curvedRayStart
  rw [Real.div_rpow hr.le hg.le]
  have hp : (Real.sqrt (1+(τ*r)^2))^(v-1)*
      (Real.sqrt (1+(τ*r)^2))^(-(1+v))*
      (Real.sqrt (1+(τ*r)^2))^3 = Real.sqrt (1+(τ*r)^2) := by
    rw [← Real.rpow_add hg,
      ← Real.rpow_natCast (Real.sqrt (1+(τ*r)^2)) 3, ← Real.rpow_add hg]
    norm_num
    convert! Real.rpow_one (Real.sqrt (1+(τ*r)^2)) using 1 <;> congr 1 <;> ring
  have hp0 : (Real.sqrt (1+(τ*r)^2))^(-(1+v)) ≠ 0 :=
    (Real.rpow_pos_of_pos hg _).ne'
  rw [show -(1+v) = -1-v by ring] at hp hp0 ⊢
  generalize hdef : Real.sqrt (1+(τ*r)^2) = g at hg hp hp0 ⊢
  have hp2 : g^2*g^(-1-v)*g^(v-1) = 1 := by
    apply (mul_right_cancel₀ hg.ne')
    calc
      _ = g^(v-1)*g^(-1-v)*g^3 := by ring
      _ = g := hp
      _ = 1*g := by ring
  field_simp [hg.ne', hp0]
  nlinarith only [hp2]
theorem curved_low_diagonal_integral (τ v R : ℝ)
    (hτ : 0 < τ) (hR : 0 < R) (hv : 0 < v) (hv1 : v ≤ 1) :
    IntervalIntegrable (curvedRayWeight τ (1+v)) volume (curvedRayStart τ R) (1/τ) ∧
      (∫ r in (curvedRayStart τ R)..(1/τ), curvedRayWeight τ (1+v) r) ≤
        ∫ r in Ioi R, r^(-1-v) := by
  let f : ℝ → ℝ := fun r => r^(-1-v)*(Real.sqrt (1+(τ*r)^2))^(v-1)
  have hiP : IntegrableOn (fun r : ℝ => r^(-1-v)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hR
  have hfactor (r : ℝ) : (Real.sqrt (1+(τ*r)^2))^(v-1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (τ*r)])) (by linarith)
  have hnonneg (r : ℝ) (hr : r ∈ Ioi R) : 0 ≤ f r := by
    dsimp only [f]
    have hr0 : 0 < r := hR.trans hr
    positivity
  have hbound (r : ℝ) (hr : r ∈ Ioi R) : f r ≤ r^(-1-v) := by
    have hh := mul_le_mul_of_nonneg_left (hfactor r)
      (Real.rpow_nonneg (hR.trans hr).le (-1-v))
    simpa only [mul_one] using hh
  have hf : IntegrableOn f (Ioi R) := by
    apply Integrable.mono' hiP (by dsimp only [f]; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg r hr)]
    exact hbound r hr
  have hsub := integral_image_eq_integral_abs_deriv_smul
    (f := curvedRayStart τ) (s := Ioi R)
    (f' := fun r => 1/(Real.sqrt (1+(τ*r)^2))^3) measurableSet_Ioi
    (fun r _ => (curvedRayStart_hasDerivAt τ r).hasDerivWithinAt)
    (curvedRayStart_strictMono τ).injective.injOn (curvedRayWeight τ (1+v))
  rw [curvedRayStart_image_Ioi τ R hτ hR] at hsub
  have he : (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedRayWeight τ (1+v) r) =
      ∫ r in Ioi R, f r := by
    rw [hsub]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    exact curvedRayWeight_jacobian τ v r (hR.trans hr)
  have hs := curvedRayStart_mem τ R hτ hR
  obtain ⟨hi, _⟩ := curvedRayWeight_integral_bound τ (1+v) (curvedRayStart τ R)
    hτ (by linarith) hs.1 hs.2
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_of_le hs.2.le,
    integral_Ioc_eq_integral_Ioo, he]
  exact setIntegral_mono_on hf hiP measurableSet_Ioi hbound
end EHP
end
section
open Real Set MeasureTheory
open scoped Topology
namespace EHP
theorem square_scale_hasDerivAt (τ r : ℝ) :
    HasDerivAt (fun r : ℝ => (τ*r)^2) (2*τ^2*r) r := by
  convert! (((hasDerivAt_id r).const_mul τ).pow 2) using 1 <;> simp <;> ring
theorem square_scale_image (τ : ℝ) (hτ : 0 < τ) :
    (fun r : ℝ => (τ*r)^2) '' Ioo (0 : ℝ) (1/τ) = Ioo (0 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    have ht : 0 < τ*r := mul_pos hτ hr.1
    have ht1 : τ*r < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hr.2]
    exact ⟨sq_pos_of_pos ht, by nlinarith⟩
  · intro hy
    have hg : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy.1
    have hg1 : Real.sqrt y < 1 := by nlinarith [Real.sq_sqrt hy.1.le, hy.2]
    refine ⟨Real.sqrt y/τ, ⟨div_pos hg hτ, (div_lt_div_iff_of_pos_right hτ).mpr hg1⟩, ?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ hτ.ne', Real.sq_sqrt hy.1.le]
theorem square_scale_injOn (τ : ℝ) (hτ : 0 < τ) :
    InjOn (fun r : ℝ => (τ*r)^2) (Ioo (0 : ℝ) (1/τ)) := by
  intro r hr s hs he
  have hh := (sq_eq_sq₀ (mul_nonneg hτ.le hr.1.le) (mul_nonneg hτ.le hs.1.le)).mp he
  exact mul_left_cancel₀ hτ.ne' hh
theorem square_scale_beta_kernel (τ x r : ℝ) (hτ : 0 < τ)
    (hr : r ∈ Ioo (0 : ℝ) (1/τ)) :
    |2*τ^2*r| *((τ*r)^2)^(x/2-1)*(1-(τ*r)^2)^((1 : ℝ)/2-1) =
      (2*τ^x)*(r^(x-1)/Real.sqrt (1-(τ*r)^2)) := by
  have ht : 0 < τ*r := mul_pos hτ hr.1
  have hr0 : 0 < r := hr.1
  have ht1 : τ*r < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hr.2]
  have hd : 0 ≤ 1-(τ*r)^2 := by nlinarith
  have hp : ((τ*r)^2)^(x/2-1) = τ^(x-2)*r^(x-2) := by
    rw [← Real.rpow_natCast_mul ht.le 2]
    norm_num only [Nat.cast_ofNat]
    rw [show 2*(x/2-1) = x-2 by ring, Real.mul_rpow hτ.le hr.1.le]
  have hpτ : τ^2*τ^(x-2) = τ^x := by
    rw [← Real.rpow_two, ← Real.rpow_add hτ]
    congr 1
    ring
  have hpr : r*r^(x-2) = r^(x-1) := by
    calc
      _ = r^(1 : ℝ)*r^(x-2) := by rw [Real.rpow_one]
      _ = r^(x-1) := by rw [← Real.rpow_add hr.1]; congr 1 <;> ring
  rw [abs_of_pos (by positivity), hp,
    show (1 : ℝ)/2-1 = -(1/2) by norm_num, Real.rpow_neg hd,
    ← Real.sqrt_eq_rpow]
  calc
    _ = 2*(τ^2*τ^(x-2))*(r*r^(x-2))/Real.sqrt (1-(τ*r)^2) := by ring
    _ = _ := by rw [hpτ, hpr]; ring
theorem curved_first_pair_beta_integral (τ x : ℝ) (hτ : 0 < τ) (hx : 0 < x) :
    IntegrableOn (fun r : ℝ => r^(x-1)/Real.sqrt (1-(τ*r)^2)) (Ioo 0 (1/τ)) ∧
      (∫ r in Ioo (0 : ℝ) (1/τ), r^(x-1)/Real.sqrt (1-(τ*r)^2)) =
        τ^(-x)/2*realBetaIntegral (x/2) (1/2) := by
  let w : ℝ → ℝ := fun r => r^(x-1)/Real.sqrt (1-(τ*r)^2)
  let b : ℝ → ℝ := fun y => y^(x/2-1)*(1-y)^((1 : ℝ)/2-1)
  have hb : IntegrableOn b (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (realBetaIntegral_convergent (x/2) (1/2) (by positivity) (by norm_num))
  have hj : IntegrableOn (fun r => |2*τ^2*r| • b ((τ*r)^2)) (Ioo 0 (1/τ)) := by
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioo (0 : ℝ) (1/τ)) measurableSet_Ioo
      (fun r _ => (square_scale_hasDerivAt τ r).hasDerivWithinAt)
      (square_scale_injOn τ hτ) b).mp
    rw [square_scale_image τ hτ]
    exact hb
  have hscaled : IntegrableOn (fun r => (2*τ^x)*w r) (Ioo 0 (1/τ)) := by
    apply hj.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    dsimp only [b, w, smul_eq_mul]
    simpa only [← mul_assoc] using square_scale_beta_kernel τ x r hτ hr
  have hc : 2*τ^x ≠ 0 := by positivity
  have hi : IntegrableOn w (Ioo 0 (1/τ)) := by
    apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) w).mp hscaled
  refine ⟨hi, ?_⟩
  have hh := integral_image_eq_integral_abs_deriv_smul
    (s := Ioo (0 : ℝ) (1/τ)) measurableSet_Ioo
    (fun r _ => (square_scale_hasDerivAt τ r).hasDerivWithinAt)
    (square_scale_injOn τ hτ) b
  rw [square_scale_image τ hτ] at hh
  have he : realBetaIntegral (x/2) (1/2) =
      (2*τ^x)*(∫ r in Ioo (0 : ℝ) (1/τ), w r) := by
    rw [realBetaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    change (∫ y in Ioo (0 : ℝ) 1, b y) = _
    rw [hh, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only [b, w, smul_eq_mul]
    simpa only [← mul_assoc] using square_scale_beta_kernel τ x r hτ hr
  rw [Real.rpow_neg hτ.le]
  dsimp only [w] at he
  simp only [mul_pow] at he
  field_simp [(Real.rpow_pos_of_pos hτ x).ne']
  nlinarith only [he]
end EHP
end
section
open Complex Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace EHP
theorem first_inverse_pair_sum (n : ℕ) (a : ℕ → ℂ) (x r θ : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1) :
    inversePairTerm a x r θ (n,0) + inversePairTerm a x r θ (0,n) =
      ((r^(x-2) : ℝ) : ℂ)*
        (a n*Complex.exp (((-θ : ℝ) : ℂ)*I) + conj (a n)*Complex.exp ((θ : ℂ)*I)) := by
  have he : -1-((n : ℝ)-1)*x = x-2 := by nlinarith only [hnx]
  have hp : -(n : ℝ)*x*θ = -θ := by linear_combination -θ*hnx
  have hq : -(-(n : ℝ))*x*θ = θ := by linear_combination θ*hnx
  simp only [inversePairTerm, Nat.cast_zero, add_zero, zero_add, sub_zero, zero_sub,
    ha0, map_one, one_mul, mul_one, he, hp, hq]
  ring
theorem first_inverse_pairs_two_angles (n : ℕ) (a : ℕ → ℂ) (x r θ : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1) :
    (inversePairTerm a x r θ (n,0) + inversePairTerm a x r θ (0,n) +
      (inversePairTerm a x r (Real.pi-θ) (n,0) +
        inversePairTerm a x r (Real.pi-θ) (0,n))).re =
      r^(x-2)*(4*(a n).im*Real.sin θ) := by
  rw [first_inverse_pair_sum n a x r θ ha0 hnx,
    first_inverse_pair_sum n a x r (Real.pi-θ) ha0 hnx, ← mul_add]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  simpa only [add_assoc] using first_pair_two_arm_phase (a n) θ
theorem first_inverse_pairs_straight_cancel (n : ℕ) (a : ℕ → ℂ) (x r : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1) :
    (inversePairTerm a x r 0 (n,0) + inversePairTerm a x r 0 (0,n) +
      (inversePairTerm a x r Real.pi (n,0) + inversePairTerm a x r Real.pi (0,n))).re = 0 := by
  simpa using first_inverse_pairs_two_angles n a x r 0 ha0 hnx
def firstCurvedPairContribution (n : ℕ) (a : ℕ → ℂ) (x τ r : ℝ) : ℝ :=
  (curvedPairTerm n a x τ 0 1 (n,0) r + curvedPairTerm n a x τ 0 1 (0,n) r +
    (curvedPairTerm n a x τ Real.pi (-1) (n,0) r +
      curvedPairTerm n a x τ Real.pi (-1) (0,n) r)).re
theorem first_curved_pair_density (n : ℕ) (a : ℕ → ℂ) (x τ r : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1)
    (hτ : 0 < τ) (hr : r ∈ Ioo (0 : ℝ) (1/τ)) :
    firstCurvedPairContribution n a x τ r =
      (4*(a n).im*τ)*(r^(x-1)/Real.sqrt (1-(τ*r)^2)) := by
  have htr : 0 ≤ τ*r := mul_nonneg hτ.le hr.1.le
  have htr1 : τ*r ≤ 1 := by nlinarith [(lt_div_iff₀ hτ).mp hr.2]
  unfold firstCurvedPairContribution curvedPairTerm
  simp only [ZMod.natCast_self, Nat.cast_zero, ite_true, zero_add, one_mul, neg_one_mul,
    ← sub_eq_add_neg]
  rw [← add_div, ← add_div, ← add_div]
  rw [Complex.div_ofReal_re, first_inverse_pairs_two_angles n a x r _ ha0 hnx,
    Real.sin_arcsin (by linarith) htr1]
  have hp : r^(x-2)*r = r^(x-1) := by
    calc
      _ = r^(x-2)*r^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr.1]; congr 1 <;> ring
  calc
    _ = (4*(a n).im*τ)*(r^(x-2)*r)/Real.sqrt (1-(τ*r)^2) := by ring
    _ = _ := by rw [hp]; ring
theorem first_curved_pair_integral_bound (n : ℕ) (a : ℕ → ℂ) (x τ s : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1)
    (hx : 0 < x) (hτ : 0 < τ) (hs : 0 < s) (hst : s < 1/τ) :
    IntegrableOn (firstCurvedPairContribution n a x τ) (Ioo s (1/τ)) ∧
      (∫ r in Ioo s (1/τ), firstCurvedPairContribution n a x τ r) ≤
        2*max 0 (a n).im*realBetaIntegral (x/2) (1/2)*τ^(1-x) := by
  let w : ℝ → ℝ := fun r => r^(x-1)/Real.sqrt (1-(τ*r)^2)
  obtain ⟨hiW, hbeta⟩ := curved_first_pair_beta_integral τ x hτ hx
  have hsub : Ioo s (1/τ) ⊆ Ioo (0 : ℝ) (1/τ) :=
    fun r hr => ⟨hs.trans hr.1, hr.2⟩
  have hiWs : IntegrableOn w (Ioo s (1/τ)) := hiW.mono_set hsub
  have hi : IntegrableOn (firstCurvedPairContribution n a x τ) (Ioo s (1/τ)) := by
    apply (hiWs.const_mul (4*(a n).im*τ)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (first_curved_pair_density n a x τ r ha0 hnx hτ (hsub hr)).symm
  refine ⟨hi, ?_⟩
  have he : (∫ r in Ioo s (1/τ), firstCurvedPairContribution n a x τ r) =
      (4*(a n).im*τ)*(∫ r in Ioo s (1/τ), w r) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo
      (fun r hr => first_curved_pair_density n a x τ r ha0 hnx hτ (hsub hr))
  have hnW (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (1/τ)) : 0 ≤ w r :=
    div_nonneg (Real.rpow_nonneg hr.1.le _) (Real.sqrt_nonneg _)
  have hint : 0 ≤ ∫ r in Ioo s (1/τ), w r :=
    setIntegral_nonneg measurableSet_Ioo (fun r hr => hnW r (hsub hr))
  have hmono : (∫ r in Ioo s (1/τ), w r) ≤ ∫ r in Ioo (0 : ℝ) (1/τ), w r := by
    apply setIntegral_mono_set hiW
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hnW r hr
    · exact Filter.Eventually.of_forall hsub
  have hp : τ*τ^(-x) = τ^(1-x) := by
    calc
      _ = τ^(1 : ℝ)*τ^(-x) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hτ]; congr 1 <;> ring
  rw [he]
  calc
    _ ≤ (4*max 0 (a n).im*τ)*(∫ r in Ioo s (1/τ), w r) := by gcongr; exact le_max_right _ _
    _ ≤ (4*max 0 (a n).im*τ)*(∫ r in Ioo (0 : ℝ) (1/τ), w r) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (4*max 0 (a n).im*τ)*(τ^(-x)/2*realBetaIntegral (x/2) (1/2)) := by rw [hbeta]
    _ = 2*max 0 (a n).im*realBetaIntegral (x/2) (1/2)*(τ*τ^(-x)) := by ring
    _ = _ := by rw [hp]
end EHP
end
section
open Complex Set MeasureTheory
open scoped Topology ComplexConjugate
namespace EHP
theorem inversePairTerm_diagonal (a : ℕ → ℂ) (x r θ : ℝ) (j : ℕ) :
    inversePairTerm a x r θ (j,j) =
      ((‖a j‖^2*r^(-1-((2 : ℝ)*j-1)*x) : ℝ) : ℂ) := by
  simp only [inversePairTerm, sub_self, neg_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, mul_one]
  rw [Complex.mul_conj']
  push_cast
  congr 2
  congr 1
  ring
theorem curvedPairTerm_diagonal (n : ℕ) (a : ℕ → ℂ) (x τ θ ε r : ℝ) (j : ℕ) :
    curvedPairTerm n a x τ θ ε (j,j) r =
      ((‖a j‖^2*curvedRayWeight τ (1+((2 : ℝ)*j-1)*x) r : ℝ) : ℂ) := by
  rw [curvedPairTerm, if_pos rfl, inversePairTerm_diagonal]
  unfold curvedRayWeight
  rw [show -(1+((2 : ℝ)*j-1)*x) = -1-((2 : ℝ)*j-1)*x by ring]
  push_cast
  ring
theorem diagonal_pair_change_nonpos (n : ℕ) (a : ℕ → ℂ) (x τ θ ε R : ℝ)
    (j : ℕ) (hτ : 0 < τ) (hR : 0 < R)
    (hv : 0 < ((2 : ℝ)*j-1)*x) (hv1 : ((2 : ℝ)*j-1)*x ≤ 1) :
    ((∫ r in (curvedRayStart τ R)..(1/τ), curvedPairTerm n a x τ θ ε (j,j) r) -
      (∫ r in Ioi R, inversePairTerm a x r θ (j,j))).re ≤ 0 := by
  simp_rw [curvedPairTerm_diagonal, inversePairTerm_diagonal]
  rw [intervalIntegral.integral_ofReal, integral_complex_ofReal,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
    intervalIntegral.integral_const_mul, integral_const_mul]
  have hh := (curved_low_diagonal_integral τ (((2 : ℝ)*j-1)*x) R hτ hR hv hv1).2
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖a j‖)]
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace EHP
def curvedTailPairChange (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ) (jk : ℕ × ℕ) : ℝ :=
  (((∫ r in (curvedRayStart τ R)..(1/τ), relativeCurvedPairTerm n a x τ 0 1 jk r) -
      (∫ r in Ioi R, straightPairTerm n a x 0 jk r)) +
    ((∫ r in (curvedRayStart τ R)..(1/τ), relativeCurvedPairTerm n a x τ Real.pi (-1) jk r) -
      (∫ r in Ioi R, straightPairTerm n a x Real.pi jk r))).re
def curvedTailRelativeChange (p : ℂ[X]) (τ R : ℝ) : ℝ :=
  ((∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseRelativeDensity p τ 0 1 r) -
      (∫ r in Ioi R, straightInverseRelativeDensity p 0 r)) +
    ((∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseRelativeDensity p τ Real.pi (-1) r) -
      (∫ r in Ioi R, straightInverseRelativeDensity p Real.pi r))
theorem exterior_curved_tail_change_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 1 < R) (hs : 1 < curvedRayStart τ R) :
    HasSum (curvedTailPairChange p.natDegree
      (fun j => iteratedDeriv j H 0/(j.factorial : ℂ)) (p.natDegree : ℝ)⁻¹ τ R)
      (curvedTailRelativeChange p τ R) := by
  have hst := (curvedRayStart_mem τ R hτ (zero_lt_one.trans hR)).2
  have hcp := (exterior_curved_relative_integral_hasSum p hp (by omega) hcv g H hg0 hga hg
    hHa hH0 hH τ 0 1 (curvedRayStart τ R) hτ hs hst).2
  have hcn := (exterior_curved_relative_integral_hasSum p hp (by omega) hcv g H hg0 hga hg
    hHa hH0 hH τ Real.pi (-1) (curvedRayStart τ R) hτ hs hst).2
  have hsp := (exterior_straight_pair_integral_hasSum p hp hn hcv g H hg0 hga hg
    hHa hH0 hH 0 R hR).2
  have hsn := (exterior_straight_pair_integral_hasSum p hp hn hcv g H hg0 hga hg
    hHa hH0 hH Real.pi R hR).2
  have hh := Complex.hasSum_re ((hcp.sub hsp).add (hcn.sub hsn))
  unfold curvedTailPairChange curvedTailRelativeChange
  simpa only [
    intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo,
    Complex.add_re, Complex.sub_re, Complex.ofReal_re] using hh
theorem curvedTailPairChange_zero (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ) :
    curvedTailPairChange n a x τ R (0,0) = 0 := by
  simp [curvedTailPairChange, relativeCurvedPairTerm, straightPairTerm]
theorem curvedTailPairChange_noncongruent (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (jk : ℕ × ℕ) (hc : (jk.1 : ZMod n) ≠ (jk.2 : ZMod n)) :
    curvedTailPairChange n a x τ R jk = 0 := by
  have hjk : jk ≠ (0,0) := by intro he; simp [he] at hc
  simp [curvedTailPairChange, relativeCurvedPairTerm, straightPairTerm,
    curvedPairTerm, hjk, hc]
theorem curvedTailPairChange_high_bound (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (hx : 0 < x) (hτ : 0 < τ) (hR : 0 < R) (hsmall : τ*R ≤ 1/2)
    (jk : ℕ × ℕ) (hc : (jk.1 : ZMod n) = (jk.2 : ZMod n))
    (hv : 1 < ((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) :
    curvedTailPairChange n a x τ R jk ≤
      2*τ*(curvedRayStart τ R)^(1+x)*
        (highPairKernel n x (curvedRayStart τ R) jk.1 jk.2*‖a jk.1‖*‖a jk.2‖) := by
  have hjk : jk ≠ (0,0) := by
    intro he
    simp only [he, Nat.cast_zero, zero_add, zero_sub, neg_mul, one_mul] at hv
    linarith
  have hpos := curved_pair_change_bound n a x τ 0 1 R hτ hR hsmall (by norm_num) jk hc hv
  have hneg := curved_pair_change_bound n a x τ Real.pi (-1) R hτ hR hsmall (by norm_num) jk hc hv
  unfold curvedTailPairChange
  simp only [relativeCurvedPairTerm, straightPairTerm, hjk, hc, ite_false, ite_true]
  apply le_trans (Complex.re_le_norm _)
  apply le_trans (norm_add_le _ _)
  have hb := add_le_add hpos hneg
  apply hb.trans_eq
  simp only [highPairKernel, hc, hv, and_self, ite_true]
  ring
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end EHP
end
section
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem critical_value_power_add_C (n : ℕ) (hn : 2 ≤ n) (v ζ : ℂ)
    (hζ : IsCriticalPoint (X ^ n + C v) ζ) :
    (X ^ n + C v).eval ζ = v := by
  have hnz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (n : ℂ) * ζ ^ (n - 1) = 0 := by
    simpa only [IsCriticalPoint, derivative_add, derivative_X_pow, derivative_C,
      add_zero, eval_mul, eval_C, eval_pow, eval_X] using hζ
  have hz : ζ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left hnz)
  simp [hz, show n ≠ 0 by omega]
end EHP
end
section
open Metric Set Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end EHP
end
section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem gamma_negative_inverse_degree (n : ℕ) (hn : 2 ≤ n) :
    Real.Gamma (-(n : ℝ)⁻¹) < 0 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
  have hx1 : (n : ℝ)⁻¹ < 1 := (inv_lt_one₀ hn0).mpr (by linarith)
  have hpos := Real.Gamma_pos_of_pos (show 0 < 1 - (n : ℝ)⁻¹ by linarith)
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  rw [show -(n : ℝ)⁻¹ + 1 = 1 - (n : ℝ)⁻¹ by ring] at hrec
  rw [hrec] at hpos
  nlinarith
def mobiusUniversalBound (n : ℕ) : ℝ :=
  2 * Real.pi - 2 * Real.pi *
    (Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2)
class UBound (n : ℕ) : Prop where
  out : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ ENNReal.ofReal (mobiusUniversalBound n)
theorem length_le_mobiusUniversalBound (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) [h : UBound n] :
    length p ≤ ENNReal.ofReal (mobiusUniversalBound n) := h.out p hp hd
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace EHP
theorem mobiusUniversalBound_nonneg (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ mobiusUniversalBound n := by
  unfold mobiusUniversalBound
  have hg := gamma_negative_inverse_degree n hn
  have hq : Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hg.le (sq_nonneg _)
  nlinarith [Real.pi_pos, mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hq]
theorem square_coefficients_summable_of_parseval (u : ℕ → ℂ) (L : ℝ≥0∞)
    (hL : L ≠ ⊤)
    (he : L = ∑' k : ℕ, ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)) :
    Summable (fun k => ‖u k‖ ^ 2) ∧
      2 * Real.pi * (∑' k : ℕ, ‖u k‖ ^ 2) = L.toReal := by
  have hsum : (∑' k : ℕ, ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)) ≠ ⊤ := by
    rw [← he]
    exact hL
  have hreal (k : ℕ) : (ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)).toReal =
      2 * Real.pi * ‖u k‖ ^ 2 := ENNReal.toReal_ofReal (by positivity)
  have hs : Summable (fun k : ℕ => 2 * Real.pi * ‖u k‖ ^ 2) := by
    have H := ENNReal.summable_toReal hsum
    simpa only [hreal] using H
  have hs' : Summable (fun k : ℕ => ‖u k‖ ^ 2) := by
    have H := hs.div_const (2 * Real.pi)
    convert! H using 1
    ext k
    field_simp
  have hr := ENNReal.tsum_toReal_eq (f := fun k : ℕ => ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2))
    (fun _ => ENNReal.ofReal_ne_top)
  rw [← he] at hr
  simp only [hreal] at hr
  rw [tsum_mul_left] at hr
  exact ⟨hs', hr.symm⟩
theorem exterior_coefficient_square_sum_bound (p : ℂ[X]) [UBound p.natDegree] [CLSH] (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    Summable (fun j : ℕ => ‖iteratedDeriv j H 0 / (j.factorial : ℂ)‖ ^ 2) ∧
      (∑' j : ℕ, ‖iteratedDeriv (j + 2) H 0 / ((j + 2).factorial : ℂ)‖ ^ 2) ≤
        mobiusUniversalBound p.natDegree / (2 * Real.pi) - 1 := by
  let u : ℕ → ℂ := fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)
  have hparseval := exterior_length_parseval p hp (by omega) hcv g hg0 hga hg H hHa hH
  obtain ⟨hs, he⟩ := square_coefficients_summable_of_parseval u (length p)
    (length_lt_top p (by omega)).ne hparseval
  have hu0 : u 0 = 1 := by simp [u, hH0]
  have hu1 : u 1 = 0 := by simp [u, iteratedDeriv_one, hH1]
  have hsplit := hs.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hu0, hu1, norm_one, norm_zero,
    one_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, add_zero] at hsplit
  have Hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (length_le_mobiusUniversalBound p.natDegree hn p hp rfl)
  rw [ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg p.natDegree hn)] at Hbound
  refine ⟨hs, ?_⟩
  change (∑' j : ℕ, ‖u (j + 2)‖ ^ 2) ≤ _
  have htotal : (∑' j : ℕ, ‖u j‖ ^ 2) ≤ mobiusUniversalBound p.natDegree / (2 * Real.pi) := by
    rw [le_div_iff₀ Real.two_pi_pos]
    nlinarith [he]
  linarith
end EHP
end
section
open Polynomial Complex Set Metric MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal
namespace EHP
def twoRayRelativeDensity (p : ℂ[X]) (r : ℝ) : ℝ :=
  (inverseSpeed p (r : ℂ) + inverseSpeed p (-(r : ℂ))).toReal -
    2*r^((p.natDegree : ℝ)⁻¹-1)
end EHP
end
section
open Polynomial Complex Set
open scoped ENNReal NNReal
namespace EHP
theorem inverseSpeed_X_pow (n : ℕ) (hn : 2 ≤ n) (w : ℂ) (hw : w ≠ 0) :
    inverseSpeed (X ^ n : ℂ[X]) w = ENNReal.ofReal (‖w‖ ^ ((n : ℝ)⁻¹ - 1)) := by
  classical
  let p : ℂ[X] := X ^ n
  have hn0 : 0 < n := by omega
  have hnp : 0 < p.natDegree := by simpa [p] using hn0
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hreg : w ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    have hz : (n : ℂ) * ζ ^ (n - 1) = 0 := by
      simpa [p, IsCriticalPoint, derivative_X_pow] using hζ
    have hz0 : ζ = 0 := (pow_eq_zero_iff (by omega : n - 1 ≠ 0)).mp
      ((mul_eq_zero.mp hz).resolve_left hnC)
    have he0 : w = 0 := by simpa [p, hz0, hn0.ne'] using he.symm
    exact hw he0
  let r : ℝ := ‖w‖ ^ (n : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) _
  have hrpow : r ^ n = ‖w‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hn0.ne'
  have hroot (z : ℂ) (hz : p.eval z = w) : ‖z‖ = r := by
    have H : ‖z‖ ^ n = r ^ n := by
      rw [hrpow, ← norm_pow]
      congr 1
      simpa [p] using hz
    exact le_antisymm (le_of_pow_le_pow_left₀ hn0.ne' hr.le H.le)
      (le_of_pow_le_pow_left₀ hn0.ne' (norm_nonneg _) H.ge)
  have hdnorm (z : ℂ) (hz : p.eval z = w) :
      ‖p.derivative.eval z‖ = (n : ℝ) * r ^ (n - 1) := by
    simp [p, derivative_X_pow, norm_mul, norm_pow, hroot z hz]
  have hI : (p.eval ⁻¹' {w}).Finite := fiber_finite p hnp w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  have hcard : Fintype.card (p.eval ⁻¹' {w}) = n := by
    rw [Set.fintypeCard_eq_ncard]
    change {z : ℂ | p.eval z = w}.ncard = n
    simpa only [p, natDegree_X_pow] using regular_fiber_ncard p hnp w hreg
  have hterm (z : p.eval ⁻¹' {w}) :
      ((‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    apply ENNReal.inv_ne_top.mpr
    have hd : ‖p.derivative.eval z.1‖ ≠ 0 := by rw [hdnorm z.1 z.2]; positivity
    simpa using (norm_ne_zero_iff.mp hd)
  have hfinite : inverseSpeed p w < ⊤ := by
    rw [inverseSpeed, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun z _ => (hterm z).lt_top)
  have hs : (inverseSpeed p w).toReal = 1 / r ^ (n - 1) := by
    rw [inverseSpeed, tsum_fintype, ENNReal.toReal_sum (fun z _ => hterm z)]
    simp only [ENNReal.toReal_inv, ENNReal.coe_toReal, coe_nnnorm]
    have hzval (z : p.eval ⁻¹' {w}) : ‖p.derivative.eval z.1‖ =
        (n : ℝ) * r ^ (n - 1) := hdnorm z.1 z.2
    simp_rw [hzval]
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    field_simp
  have he : 1 / r ^ (n - 1) = ‖w‖ ^ ((n : ℝ)⁻¹ - 1) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
    dsimp only [r]
    rw [← Real.rpow_mul (norm_nonneg w)]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp
    ring
  rw [← ENNReal.ofReal_toReal hfinite.ne, hs, he]
end EHP
end
section
open Polynomial Complex MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
theorem inverseSpeed_finite_of_regular (p : ℂ[X]) (hn : 0 < p.natDegree)
    (w : ℂ) (hw : w ∉ criticalValues p) : inverseSpeed p w ≠ ⊤ := by
  classical
  letI : Fintype (p.eval ⁻¹' {w}) := (fiber_finite p hn w).fintype
  unfold inverseSpeed
  rw [tsum_fintype]
  apply ENNReal.sum_ne_top.mpr
  intro z hz
  apply ENNReal.inv_ne_top.mpr
  have hd : p.derivative.eval z.1 ≠ 0 := by
    intro he
    exact hw ⟨z.1, he, z.2⟩
  simpa only [ne_eq, ENNReal.coe_eq_zero, nnnorm_eq_zero] using hd
theorem twoRayRelativeDensity_eq_sum (p : ℂ[X]) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (r : ℝ) (hr : 1 < r) :
    twoRayRelativeDensity p r = (inverseSpeed p (r:ℂ)).toReal+
      (inverseSpeed p (-r:ℂ)).toReal-2*r^((p.natDegree:ℝ)⁻¹-1) := by
  have hp : (r:ℂ) ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    dsimp only at he
    have hh := hcv ζ hζ
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr)] at hh
    linarith
  have hm : (-r:ℂ) ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    dsimp only at he
    have hh := hcv ζ hζ
    rw [he, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr)] at hh
    linarith
  unfold twoRayRelativeDensity
  rw [ENNReal.toReal_add (inverseSpeed_finite_of_regular p hn _ hp)
    (inverseSpeed_finite_of_regular p hn _ hm)]
end EHP
end
section
open Polynomial Complex MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace EHP
theorem power_critical_values_unit_bound (n : ℕ) (hn : 2 ≤ n) :
    ∀ ζ, IsCriticalPoint (X^n : ℂ[X]) ζ → ‖(X^n : ℂ[X]).eval ζ‖ ≤ 1 := by
  intro ζ hζ
  have hh := critical_value_power_add_C n hn 0 ζ (by simpa using hζ)
  simpa using congrArg norm hh |>.le.trans (by norm_num : ‖(0:ℂ)‖ ≤ 1)
theorem curvedInverseDensity_power (n : ℕ) (hn : 2 ≤ n) (τ θ ε r : ℝ) (hr : 0 < r) :
    curvedInverseDensity (X^n : ℂ[X]) τ θ ε r =
      r^((n:ℝ)⁻¹-1)/Real.sqrt (1-(τ*r)^2) := by
  have he : (r:ℂ)*Complex.exp (((θ+ε*Real.arcsin (τ*r):ℝ):ℂ)*I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  unfold curvedInverseDensity
  rw [inverseSpeed_X_pow n hn _ he]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
theorem curved_arm_length_integrals (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hs : 1 < curvedRayStart τ R) :
    IntegrableOn (curvedInverseDensity p τ 0 1) (Ioo (curvedRayStart τ R) (1/τ)) ∧
    IntegrableOn (curvedInverseDensity p τ Real.pi (-1)) (Ioo (curvedRayStart τ R) (1/τ)) ∧
    (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseDensity p τ 0 1 r) =
      (μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi R)))).toReal ∧
    (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseDensity p τ Real.pi (-1) r) =
      (μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R))).toReal := by
  have hn0 : 0 < p.natDegree := by omega
  letI : NeZero p.natDegree := ⟨hn0.ne'⟩
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn0 hcv
  obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root p hn0
    g hg0 hga (fun t ht => (hg t ht).1)
  have hst := (curvedRayStart_mem τ R hτ hR).2
  have hpos := exterior_curved_integral_hasSum p hp hn0 hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa (fun t ht => (hH t ht).1)
    τ 0 1 (curvedRayStart τ R) hτ hs hst
  have hneg := exterior_curved_integral_hasSum p hp hn0 hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa (fun t ht => (hH t ht).1)
    τ Real.pi (-1) (curvedRayStart τ R) hτ hs hst
  have hpl := exterior_curved_ray_length_hasSum p hp hn0 hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa (fun t ht => (hH t ht).1) τ R hτ hR hs
  have hnl := exterior_curved_negative_ray_length_hasSum p hp hn0 hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa (fun t ht => (hH t ht).1) τ R hτ hR hs
  exact ⟨hpos.1, hneg.1, Complex.ofReal_injective (hpos.2.unique hpl),
    Complex.ofReal_injective (hneg.2.unique hnl)⟩
theorem curved_relative_arm_lengths (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hs : 1 < curvedRayStart τ R) :
    (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseRelativeDensity p τ 0 1 r) =
      (μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi R)))).toReal -
      (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi R)))).toReal ∧
    (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseRelativeDensity p τ Real.pi (-1) r) =
      (μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R))).toReal -
      (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' ((fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R))).toReal := by
  have hpa := curved_arm_length_integrals p hp hn hcv τ R hτ hR hs
  have hqa := curved_arm_length_integrals (X^p.natDegree : ℂ[X]) (monic_X_pow _)
    (by simpa using hn) (power_critical_values_unit_bound _ hn) τ R hτ hR hs
  have he (θ ε : ℝ) : curvedInverseRelativeDensity p τ θ ε =ᵐ[volume.restrict
      (Ioo (curvedRayStart τ R) (1/τ))]
      (fun r => curvedInverseDensity p τ θ ε r-curvedInverseDensity (X^p.natDegree : ℂ[X]) τ θ ε r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [curvedInverseDensity_power p.natDegree hn τ θ ε r (zero_lt_one.trans (hs.trans hr.1))]
    rfl
  have hpos := integral_congr_ae (he 0 1)
  have hneg := integral_congr_ae (he Real.pi (-1))
  rw [integral_sub hpa.1 hqa.1, hpa.2.2.1, hqa.2.2.1] at hpos
  rw [integral_sub hpa.2.1 hqa.2.1, hpa.2.2.2, hqa.2.2.2] at hneg
  simpa only [eval_pow, eval_X] using And.intro hpos hneg
theorem straight_relative_arm_sum (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 1 < R) :
    (∫ r in Ioi R, straightInverseRelativeDensity p 0 r) +
      (∫ r in Ioi R, straightInverseRelativeDensity p Real.pi r) =
        ∫ r in Ioi R, twoRayRelativeDensity p r := by
  have hn0 : 0 < p.natDegree := by omega
  letI : NeZero p.natDegree := ⟨hn0.ne'⟩
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn0 hcv
  obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root p hn0
    g hg0 hga (fun t ht => (hg t ht).1)
  have hi (θ : ℝ) := (exterior_straight_pair_integral_hasSum p hp hn hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa hH0 (fun t ht => (hH t ht).1) θ R hR).1
  rw [← integral_add (hi 0) (hi Real.pi)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [twoRayRelativeDensity_eq_sum p hn0 hcv r (hR.trans hr)]
  simp only [straightInverseRelativeDensity, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, Complex.exp_pi_mul_I, mul_neg_one]
  ring
end EHP
end
section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
section Flow
variable (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
end Flow
end EHP
end
section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators
namespace EHP
theorem pochhammerCoefficient_succ (a : ℝ) (k : ℕ) :
    pochhammerCoefficient a (k + 1) = pochhammerCoefficient a k * (a + k) / (k + 1) := by
  unfold pochhammerCoefficient
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
theorem pochhammerCoefficient_le_one (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (k : ℕ) :
    pochhammerCoefficient a k ≤ 1 := by
  induction k with
  | zero => simp [pochhammerCoefficient]
  | succ k ih =>
    rw [pochhammerCoefficient_succ]
    apply (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (by linarith)
def betaHalfTerm (s : ℝ) (k : ℕ) : ℝ :=
  pochhammerCoefficient (1 - s) k * (1 / 2 : ℝ) ^ k / (s + k)
theorem betaHalfTerm_nonneg (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (k : ℕ) :
    0 ≤ betaHalfTerm s k := by
  unfold betaHalfTerm
  exact div_nonneg (mul_nonneg (pochhammerCoefficient_pos _ (by linarith) k).le
    (pow_nonneg (by norm_num) k)) (by positivity)
theorem betaHalfTerm_le_geometric (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (k : ℕ) :
    betaHalfTerm s k ≤ (1 / 2 : ℝ) ^ k / s := by
  unfold betaHalfTerm
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pochhammerCoefficient_le_one _ (by linarith) (by linarith) k)
    (pow_nonneg (by norm_num) k)) (by positivity)).trans
  simp only [one_mul]
  exact div_le_div_of_nonneg_left (pow_nonneg (by norm_num) k) hs (le_add_of_nonneg_right (Nat.cast_nonneg k))
theorem summable_betaHalfTerm (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    Summable (betaHalfTerm s) := by
  apply Summable.of_nonneg_of_le (betaHalfTerm_nonneg s hs hs1)
    (betaHalfTerm_le_geometric s hs hs1)
  exact (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).summable.div_const s
theorem lintegral_rpow_zero_Ioc (q s : ℝ) (hq : 0 < q) (hs : 0 < s) :
    (∫⁻ t in Ioc (0 : ℝ) q, ENNReal.ofReal (t ^ (s - 1))) =
      ENNReal.ofReal (q ^ s / s) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (s - 1)) volume 0 q :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _)]
  rw [← intervalIntegral.integral_of_le hq.le,
    integral_rpow (Or.inl (by linarith : -1 < s - 1))]
  simp only [sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]
theorem beta_half_integrand_series (s t : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (t ^ (s - 1) * (1 - t) ^ (s - 1)) =
      ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) := by
  have H := (hasSum_pochhammer_rpow (1 - s) t (by rw [abs_of_pos ht.1]; linarith [ht.2])).mul_left
    (t ^ (s - 1))
  have he (k : ℕ) : t ^ (s - 1) *
      ((ascPochhammer ℝ k).eval (1 - s) / (k.factorial : ℝ) * t ^ k) =
      pochhammerCoefficient (1 - s) k * t ^ (s + k - 1) := by
    rw [show s + (k : ℝ) - 1 = (s - 1) + k by ring, Real.rpow_add ht.1,
      Real.rpow_natCast]
    unfold pochhammerCoefficient
    ring
  have hr : 1 / (1 - t) ^ (1 - s) = (1 - t) ^ (s - 1) := by
    rw [show s - 1 = -(1 - s) by ring, Real.rpow_neg (by linarith [ht.2])]
    exact one_div _
  have H' : HasSum (fun k : ℕ => pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))
      (t ^ (s - 1) * (1 - t) ^ (s - 1)) := by simpa only [he, hr] using H
  rw [← H'.tsum_eq]
  apply ENNReal.ofReal_tsum_of_nonneg _ H'.summable
  intro k
  exact mul_nonneg (pochhammerCoefficient_pos _ (by linarith) k).le (Real.rpow_nonneg ht.1.le _)
theorem lintegral_beta_half_series (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    (∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ (s - 1) * (1 - t) ^ (s - 1))) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ s * ∑' k : ℕ, betaHalfTerm s k) := by
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => beta_half_integrand_series s t hs hs1 ht
    _ = ∑' k : ℕ, ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) := by
      apply lintegral_tsum
      intro k
      have hm : Measurable (fun t : ℝ => ENNReal.ofReal
        (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))) := by fun_prop
      exact hm.aemeasurable
    _ = ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ s * betaHalfTerm s k) := by
      apply tsum_congr
      intro k
      rw [show (fun t : ℝ => ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))) =
        (fun t : ℝ => ENNReal.ofReal (pochhammerCoefficient (1 - s) k) *
          ENNReal.ofReal (t ^ (s + k - 1))) by
        funext t; exact ENNReal.ofReal_mul (pochhammerCoefficient_pos _ (by linarith) k).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_rpow_zero_Ioc (1 / 2) (s + k) (by norm_num) (by positivity),
        ← ENNReal.ofReal_mul (pochhammerCoefficient_pos _ (by linarith) k).le,
        Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_natCast]
      congr 1
      unfold betaHalfTerm
      ring
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg
      (Real.rpow_nonneg (by norm_num) _) (betaHalfTerm_nonneg s hs hs1 k))
      ((summable_betaHalfTerm s hs hs1).mul_left _)).symm.trans (by
        rw [tsum_mul_left])
theorem realBetaIntegral_diagonal_half (s : ℝ) (hs : 0 < s) :
    realBetaIntegral s s =
      2 * ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
  have hi := realBetaIntegral_convergent s s hs hs
  have hmid : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by norm_num
  obtain ⟨hi₁, hi₂⟩ := (IntervalIntegrable.trans_iff hmid).mp hi
  have hsym : (∫ t in (1 / 2 : ℝ)..1, t ^ (s - 1) * (1 - t) ^ (s - 1)) =
      ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
    have H := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => t ^ (s - 1) * (1 - t) ^ (s - 1)) (a := (0 : ℝ)) (b := 1 / 2) 1
    norm_num only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at H
    rw [← H]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show 1 - (1 - t) = t by ring, mul_comm]
  unfold realBetaIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hsym]
  ring
theorem realBetaIntegral_diagonal_series (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    realBetaIntegral s s =
      2 * (1 / 2 : ℝ) ^ s * ∑' k : ℕ, betaHalfTerm s k := by
  rw [realBetaIntegral_diagonal_half s hs]
  have hi := ((IntervalIntegrable.trans_iff
    (show (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 by norm_num)).mp (realBetaIntegral_convergent s s hs hs)).1
  have H := lintegral_beta_half_series s hs hs1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (1 / 2))]
      (fun t : ℝ => t ^ (s - 1) * (1 - t) ^ (s - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at H
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact integral_nonneg_of_ae hn
  have he := (ENNReal.ofReal_eq_ofReal_iff hnonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (tsum_nonneg (betaHalfTerm_nonneg s hs hs1)))).mp H
  rw [he]
  ring
end EHP
end
section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators
namespace EHP
def betaHalfPartial (s : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, betaHalfTerm s k
theorem betaHalfPartial_le (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    betaHalfPartial s N ≤ ∑' k : ℕ, betaHalfTerm s k :=
  (summable_betaHalfTerm s hs hs1).sum_le_tsum _ (fun k _ => betaHalfTerm_nonneg s hs hs1 k)
theorem betaHalfSeries_le (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    (∑' k : ℕ, betaHalfTerm s k) ≤ betaHalfPartial s N + 2 * (1 / 2 : ℝ) ^ N / s := by
  have ht (k : ℕ) : betaHalfTerm s (k + N) ≤ ((1 / 2 : ℝ) ^ N / s) * (1 / 2 : ℝ) ^ k := by
    apply (betaHalfTerm_le_geometric s hs hs1 (k + N)).trans_eq
    rw [pow_add]
    ring
  have hsumm : Summable (fun k : ℕ => betaHalfTerm s (k + N)) :=
    (summable_nat_add_iff N).mpr (summable_betaHalfTerm s hs hs1)
  have hgeom := (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left
    ((1 / 2 : ℝ) ^ N / s)
  have htail := hsumm.tsum_le_tsum ht hgeom.summable
  rw [hgeom.tsum_eq] at htail
  have hsplit := (summable_betaHalfTerm s hs hs1).sum_add_tsum_nat_add N
  dsimp only [betaHalfPartial]
  rw [← hsplit]
  have he : ((1 / 2 : ℝ) ^ N / s) * (1 - 1 / 2)⁻¹ = 2 * (1 / 2 : ℝ) ^ N / s := by ring
  rw [he] at htail
  exact add_le_add le_rfl htail
theorem realBetaIntegral_diagonal_bounds (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    2 * (1 / 2 : ℝ) ^ s * betaHalfPartial s N ≤ realBetaIntegral s s ∧
    realBetaIntegral s s ≤ 2 * (1 / 2 : ℝ) ^ s *
      (betaHalfPartial s N + 2 * (1 / 2 : ℝ) ^ N / s) := by
  rw [realBetaIntegral_diagonal_series s hs hs1]
  constructor
  · exact mul_le_mul_of_nonneg_left (betaHalfPartial_le s hs hs1 N) (by positivity)
  · exact mul_le_mul_of_nonneg_left (betaHalfSeries_le s hs hs1 N) (by positivity)
end EHP
end
section
namespace EHP
theorem negative_gamma_ratio_beta (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    -Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2 =
      1 / (x * realBetaIntegral ((1 - x) / 2) ((1 - x) / 2)) := by
  have hb : 0 < (1 - x) / 2 := by linarith
  have hg := (Real.Gamma_pos_of_pos hb).ne'
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  have hgn : Real.Gamma (-x) ≠ 0 := by
    have hp := Real.Gamma_pos_of_pos (show 0 < -x + 1 by linarith)
    rw [hrec] at hp
    exact (mul_ne_zero_iff.mp hp.ne').2
  rw [realBetaIntegral_eq_gamma _ _ hb hb,
    show (1 - x) / 2 + (1 - x) / 2 = -x + 1 by ring, hrec]
  field_simp
theorem mobiusUniversalBound_beta (n : ℕ) (hn : 2 ≤ n) :
    mobiusUniversalBound n = 2 * Real.pi + 2 * Real.pi * (n : ℝ) /
      realBetaIntegral ((1 - (n : ℝ)⁻¹) / 2) ((1 - (n : ℝ)⁻¹) / 2) := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : (n : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hnR
  have H := negative_gamma_ratio_beta _ hx hx1
  unfold mobiusUniversalBound
  calc
    _ = 2 * Real.pi + 2 * Real.pi *
        (-Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2) := by ring
    _ = _ := by rw [H]; simp only [one_div, mul_inv_rev, inv_inv]; ring
end EHP
end
section
open Polynomial
open scoped BigOperators
namespace EHP
set_option maxHeartbeats 1000000 in
theorem quartic_beta_lower : (45853 / 10000 : ℝ) ≤ realBetaIntegral (3 / 8) (3 / 8) := by
  have hsum : (297323 / 100000 : ℝ) ≤ betaHalfPartial (3 / 8) 20 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (3 / 8 : ℝ)) ^ 8 = 32 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 8 : ℝ)) 8,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : (154221 / 100000 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (3 / 8 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
    rw [hpow]
    norm_num
  have hb := (realBetaIntegral_diagonal_bounds (3 / 8) (by norm_num) (by norm_num) 20).1
  have hm := mul_le_mul hpref hsum (by norm_num : (0 : ℝ) ≤ 297323 / 100000) (by positivity)
  norm_num at hm
  linarith
end EHP
end
section
open Polynomial
open scoped BigOperators
namespace EHP
theorem beta_half_from_diagonal (s : ℝ) (hs : 0 < s) :
    realBetaIntegral s (1/2) = (2:ℝ)^(2*s-1)*realBetaIntegral s s := by
  have hg1 := (Real.Gamma_pos_of_pos (show 0 < s+1/2 by linarith)).ne'
  have hg2 := (Real.Gamma_pos_of_pos (show 0 < s+s by linarith)).ne'
  have hdup := Real.Gamma_mul_Gamma_add_half s
  have hpow : (2:ℝ)^(2*s-1)*(2:ℝ)^(1-2*s) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    ring_nf
    norm_num
  rw [realBetaIntegral_eq_gamma s (1/2) hs (by norm_num),
    realBetaIntegral_eq_gamma s s hs hs, Real.Gamma_one_half_eq]
  apply (div_eq_iff hg1).mpr
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (eq_div_iff hg2).mpr
  calc
    Real.Gamma s * Real.sqrt Real.pi * Real.Gamma (s+s) =
        Real.Gamma s * (Real.Gamma s * Real.Gamma (s+1/2)) *
          (2:ℝ)^(2*s-1) := by
      rw [hdup]
      rw [show Real.Gamma (2*s) = Real.Gamma (s+s) by congr 1; ring]
      linear_combination -(Real.Gamma s * Real.sqrt Real.pi * Real.Gamma (s+s))*hpow
    _ = (2:ℝ)^(2*s-1) * (Real.Gamma s * Real.Gamma s) * Real.Gamma (s+1/2) := by ring
theorem quartic_curved_beta_bound : realBetaIntegral (1/8) (1/2) ≤ (19/2:ℝ) := by
  have hsum : betaHalfPartial (1/8) 16 + 2*(1/2:ℝ)^16/(1/8) ≤ (171/20:ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2:ℝ)^(1/8:ℝ) ≤ (11/10:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by norm_num)
    rw [← Real.rpow_natCast ((2:ℝ)^(1/8:ℝ)) 8, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hb := (realBetaIntegral_diagonal_bounds (1/8) (by norm_num) (by norm_num) 16).2
  rw [beta_half_from_diagonal (1/8) (by norm_num)]
  have hpre : (2:ℝ)^(2*(1/8:ℝ)-1)*(2*(1/2:ℝ)^(1/8:ℝ)) = (2:ℝ)^(1/8:ℝ) := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0:ℝ)≤2)]
    rw [← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    have hi : 2*(2:ℝ)^(-(1/8:ℝ)) = (2:ℝ)^(7/8:ℝ) := by
      calc
        _ = (2:ℝ)^(1:ℝ)*(2:ℝ)^(-(1/8:ℝ)) := by norm_num
        _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; norm_num
    rw [hi, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
  have hh := mul_le_mul_of_nonneg_left hb
    (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (2*(1/8:ℝ)-1))
  rw [← mul_assoc, hpre] at hh
  have hnn : 0 ≤ betaHalfPartial (1/8) 16 + 2*(1/2:ℝ)^16/(1/8) := by
    unfold betaHalfPartial
    exact add_nonneg (Finset.sum_nonneg fun k _ => betaHalfTerm_nonneg _ (by norm_num) (by norm_num) k)
      (by positivity)
  have hfin := mul_le_mul hpow hsum hnn (by norm_num : (0:ℝ)≤11/10)
  linarith
theorem quartic_universal_energy_bound :
    mobiusUniversalBound 4/(2*Real.pi)-1 ≤ (7/8:ℝ) := by
  have hb := quartic_beta_lower
  have hp := Real.pi_pos
  have hbeta := realBetaIntegral_pos (3/8) (3/8) (by norm_num) (by norm_num)
  rw [mobiusUniversalBound_beta 4 (by norm_num)]
  norm_num only [Nat.cast_ofNat, show (1-(4:ℝ)⁻¹)/2 = 3/8 by norm_num]
  have he : (2*Real.pi+2*Real.pi*4/realBetaIntegral (3/8) (3/8))/(2*Real.pi)-1 =
      4/realBetaIntegral (3/8) (3/8) := by field_simp; ring
  rw [he]
  exact (div_le_iff₀ hbeta).mpr (by linarith)
end EHP
end
section
namespace EHP
theorem quartic_curved_start_bounds (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ 1/72) :
    (625/256:ℝ) ≤ curvedRayStart τ (5/2) ∧ curvedRayStart τ (5/2) ≤ 5/2 := by
  have ht : τ*(5/2) ≤ 1/2 := by linarith
  have hgpos : 0 < Real.sqrt (1+(τ*(5/2))^2) := Real.sqrt_pos.mpr (by positivity)
  have hgsq := Real.sq_sqrt (show 0 ≤ 1+(τ*(5/2))^2 by positivity)
  have hgupper : Real.sqrt (1+(τ*(5/2))^2) ≤ 128/125 := by
    nlinarith [Real.sqrt_nonneg (1+(τ*(5/2))^2),
      mul_nonneg hτ.le (sub_nonneg.mpr hsmall)]
  refine ⟨?_, (curvedRayStart_bounds τ (5/2) hτ (by norm_num) ht).2.1⟩
  unfold curvedRayStart
  exact (le_div_iff₀ hgpos).mpr (by linarith)
theorem quartic_cutoff_rpow_bound : (5/2:ℝ)^(5/4:ℝ) ≤ 16/5 := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
  rw [← Real.rpow_natCast ((5/2:ℝ)^(5/4:ℝ)) 4,
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤5/2)]
  norm_num
theorem quartic_tau_rpow_bound (τ : ℝ) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/72) :
    τ^(3/4:ℝ) ≤ 1/24 := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
  rw [← Real.rpow_natCast (τ^(3/4:ℝ)) 4, ← Real.rpow_mul hτ]
  norm_num only [show (3/4:ℝ)*(4:ℝ) = 3 by norm_num, Real.rpow_natCast]
  have ht := pow_le_pow_left₀ hτ hsmall 3
  norm_num at ht ⊢
  linarith
theorem quartic_sqrt_energy_bound : Real.sqrt (7/8:ℝ) ≤ 15/16 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤7/8), Real.sqrt_nonneg (7/8:ℝ)]
theorem quartic_curved_error_endpoint (τ h B s : ℝ)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/72)
    (hh0 : 0 ≤ h) (hh : h ≤ 3/32+3*τ/8)
    (hB0 : 0 ≤ B) (hB : B ≤ 19/2)
    (hs0 : 0 ≤ s) (hs : s ≤ 5/2) :
    2*h*B*τ^(3/4:ℝ) +
      2*τ*s^(5/4:ℝ)*(3*(Real.sqrt (7/8:ℝ))^2+2*Real.sqrt (7/8:ℝ)*(8/5)) ≤ 29/50 := by
  have hh' : h ≤ 19/192 := by linarith
  have hfirst : 2*h*B*τ^(3/4:ℝ) ≤ 2/25 := by
    have ht := quartic_tau_rpow_bound τ hτ.le hsmall
    have hm := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ)≤2))
        hB hB0 (by norm_num : (0:ℝ)≤2*(19/192)))
      ht (Real.rpow_nonneg hτ.le _) (by norm_num : (0:ℝ)≤2*(19/192)*(19/2))
    norm_num at hm
    linarith
  have hp : s^(5/4:ℝ) ≤ 16/5 :=
    (Real.rpow_le_rpow hs0 hs (by norm_num)).trans quartic_cutoff_rpow_bound
  have he : 3*(Real.sqrt (7/8:ℝ))^2+2*Real.sqrt (7/8:ℝ)*(8/5) ≤ 45/8 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤7/8)]
    linarith [quartic_sqrt_energy_bound]
  have he0 : 0 ≤ 3*(Real.sqrt (7/8:ℝ))^2+2*Real.sqrt (7/8:ℝ)*(8/5) := by positivity
  have hlast : 2*τ*s^(5/4:ℝ)*(3*(Real.sqrt (7/8:ℝ))^2+2*Real.sqrt (7/8:ℝ)*(8/5)) ≤ 1/2 := by
    have hm := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ)≤2))
        hp (Real.rpow_nonneg hs0 _) (by norm_num : (0:ℝ)≤2*(1/72)))
      he he0 (by norm_num : (0:ℝ)≤2*(1/72)*(16/5))
    norm_num at hm ⊢
    exact hm
  linarith
end EHP
end
section
open scoped BigOperators
namespace EHP
def quarticPairMajorant (j k : ℕ) : ℝ :=
  if (j : ZMod 4) = (k : ZMod 4) ∧ 5 < j+k then
    (1+4/((j:ℝ)+(k:ℝ)-1) +
      (1+(11/28:ℝ)*|(j:ℝ)-(k:ℝ)|)/min (((j:ℝ)+(k:ℝ)-5)/4) 1)*(4/5:ℝ)^(j+k)
  else 0
theorem quartic_rpow_weight_bound (s : ℝ) (hs : (625/256:ℝ) ≤ s) (j k : ℕ) :
    s^(-((j:ℝ)+(k:ℝ))*(1/4:ℝ)) ≤ (4/5:ℝ)^(j+k) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hu4 : (s^(-(1/4:ℝ)))^4 = 1/s := by
    rw [← Real.rpow_natCast (s^(-(1/4:ℝ))) 4, ← Real.rpow_mul hs0.le]
    norm_num
    exact Real.rpow_neg_one s
  have hu : s^(-(1/4:ℝ)) ≤ (4/5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
    rw [hu4]
    rw [show (4/5:ℝ)^4 = 256/625 by norm_num]
    exact (div_le_iff₀ hs0).mpr (by linarith)
  have he : s^(-((j:ℝ)+(k:ℝ))*(1/4:ℝ)) = (s^(-(1/4:ℝ)))^(j+k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    congr 1
    push_cast
    ring
  rw [he]
  exact pow_le_pow_left₀ (by positivity) hu _
theorem quarticPairMajorant_nonneg (j k : ℕ) : 0 ≤ quarticPairMajorant j k := by
  unfold quarticPairMajorant
  split_ifs with h
  · have hm : (5:ℝ) < (j:ℝ)+(k:ℝ) := by exact_mod_cast h.2
    have hd : 0 < min (((j:ℝ)+(k:ℝ)-5)/4) 1 := lt_min (by linarith) zero_lt_one
    have hm1 : 0 < (j:ℝ)+(k:ℝ)-1 := by linarith
    positivity
  · rfl
theorem quartic_highPairKernel_le (s : ℝ) (hs : (625/256:ℝ) ≤ s) (j k : ℕ) :
    highPairKernel 4 (1/4) s j k ≤ quarticPairMajorant j k := by
  have he : 1 < ((j:ℝ)+(k:ℝ)-1)*(1/4:ℝ) ↔ 5 < j+k := by
    constructor
    · intro h; have hm : (5:ℝ) < (j:ℝ)+(k:ℝ) := by linarith
      exact_mod_cast hm
    · intro h; have hm : (5:ℝ) < (j:ℝ)+(k:ℝ) := by exact_mod_cast h
      linarith
  unfold highPairKernel quarticPairMajorant
  simp only [he]
  split_ifs with h
  · have hm : (5:ℝ) < (j:ℝ)+(k:ℝ) := by exact_mod_cast h.2
    have hd : 0 < min (((j:ℝ)+(k:ℝ)-5)/4) 1 := lt_min (by linarith) zero_lt_one
    have hk : curvedRayKernelBound (((j:ℝ)+(k:ℝ)-1)*(1/4)) |((j:ℝ)-(k:ℝ))*(1/4)| ≤
        1+4/((j:ℝ)+(k:ℝ)-1)+(1+(11/28:ℝ)*|(j:ℝ)-(k:ℝ)|)/
          min (((j:ℝ)+(k:ℝ)-5)/4) 1 := by
      unfold curvedRayKernelBound
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/4)]
      have hden : ((j:ℝ)+(k:ℝ)-1)*(1/4)-1 = ((j:ℝ)+(k:ℝ)-5)/4 := by ring
      have hinv : 1/(((j:ℝ)+(k:ℝ)-1)*(1/4)) = 4/((j:ℝ)+(k:ℝ)-1) := by
        field_simp
      rw [hden, hinv]
      gcongr
      nlinarith [Real.pi_lt_d4, abs_nonneg ((j:ℝ)-(k:ℝ))]
    have hm1 : 0 < (j:ℝ)+(k:ℝ)-1 := by linarith
    exact mul_le_mul hk (quartic_rpow_weight_bound s hs j k)
      (Real.rpow_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ)<625/256) hs).le _)
      (by positivity)
  · rfl
theorem quarticPairMajorant_coarse (j k : ℕ) :
    quarticPairMajorant j k ≤ (6+2*((j:ℝ)+(k:ℝ)))*(4/5:ℝ)^(j+k) := by
  unfold quarticPairMajorant
  split_ifs with h
  · have hm : (6:ℝ) ≤ (j:ℝ)+(k:ℝ) := by exact_mod_cast (show 6 ≤ j+k by omega)
    have hden : (1/4:ℝ) ≤ min (((j:ℝ)+(k:ℝ)-5)/4) 1 := le_min (by linarith) (by norm_num)
    have hj0 := Nat.cast_nonneg (α := ℝ) j
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    have habs : |(j:ℝ)-(k:ℝ)| ≤ (j:ℝ)+(k:ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hi : 4/((j:ℝ)+(k:ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hr := div_le_div_of_nonneg_left
      (show 0 ≤ 1+(11/28:ℝ)*|(j:ℝ)-(k:ℝ)| by positivity) (by norm_num : (0:ℝ)<1/4) hden
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [hr, habs, abs_nonneg ((j:ℝ)-(k:ℝ))]
  · positivity
end EHP
end
section
open Complex Filter
open scoped Topology BigOperators
namespace EHP
theorem iteratedDeriv_id_mul_deriv_zero (n : ℕ)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun t : ℂ => t * deriv f t) 0 =
      (n : ℂ) * iteratedDeriv n f 0 := by
  by_cases hn : n = 0
  · subst n; simp
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.deriv.contDiffAt]
  rw [Finset.sum_eq_single 1]
  · simp only [iteratedDeriv_fun_id_zero, ite_true, mul_one, Nat.choose_one_right]
    rw [← iteratedDeriv_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  · intro i hi hi1
    simp only [iteratedDeriv_fun_id_zero, if_neg hi1, mul_zero, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
end EHP
end
section
open Complex Filter
open scoped Topology BigOperators
namespace EHP
def analyticTaylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)
@[simp] theorem analyticTaylorSeries_coeff (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (analyticTaylorSeries f) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
  PowerSeries.coeff_mk n _
theorem analyticTaylorSeries_congr (f g : ℂ → ℂ) (he : f =ᶠ[𝓝 (0 : ℂ)] g) :
    analyticTaylorSeries f = analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, he.iteratedDeriv_eq n]
@[simp] theorem analyticTaylorSeries_const (c : ℂ) :
    analyticTaylorSeries (fun _ => c) = PowerSeries.C c := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  · simp [analyticTaylorSeries_coeff, iteratedDeriv_const, hn, PowerSeries.coeff_C]
@[simp] theorem analyticTaylorSeries_id :
    analyticTaylorSeries (fun t : ℂ => t) = PowerSeries.X := by
  ext n
  simp only [analyticTaylorSeries_coeff, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst n; norm_num
  · simp [hn]
theorem analyticTaylorSeries_add (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t + g t) = analyticTaylorSeries f + analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_add,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]
theorem analyticTaylorSeries_sub (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t - g t) = analyticTaylorSeries f - analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_sub,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]
theorem analyticTaylorSeries_mul (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t * g t) = analyticTaylorSeries f * analyticTaylorSeries g := by
  ext n
  rw [analyticTaylorSeries_coeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [analyticTaylorSeries_coeff]
  rw [Nat.cast_choose ℂ (by have := Finset.mem_range.mp hi; omega)]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]
theorem analyticTaylorSeries_pow (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    analyticTaylorSeries (fun t => f t ^ k) = analyticTaylorSeries f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    have hk : AnalyticAt ℂ (fun t => f t ^ k) 0 := hf.pow k
    rw [analyticTaylorSeries_mul (fun t => f t ^ k) f hk hf, ih]
theorem analyticTaylorSeries_id_mul_deriv (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    PowerSeries.coeff n (analyticTaylorSeries (fun t => t * deriv f t)) =
      (n : ℂ) * PowerSeries.coeff n (analyticTaylorSeries f) := by
  simp only [analyticTaylorSeries_coeff, iteratedDeriv_id_mul_deriv_zero n f hf]
  ring
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
set_option maxHeartbeats 2000000 in
theorem quartic_formal_inverse_coefficients
    (G : PowerSeries ℂ) (A B C : ℂ)
    (h0 : PowerSeries.coeff 0 G = 1)
    (he : G ^ 4 + PowerSeries.C A * PowerSeries.X ^ 2 * G ^ 2 +
      PowerSeries.C B * PowerSeries.X ^ 3 * G +
      PowerSeries.C C * PowerSeries.X ^ 4 = 1) :
    PowerSeries.coeff 1 G = 0 ∧
    PowerSeries.coeff 2 G = -A / 4 ∧
    PowerSeries.coeff 3 G = -B / 4 ∧
    PowerSeries.coeff 4 G = A ^ 2 / 32 - C / 4 := by
  have e1 := congrArg (PowerSeries.coeff 1) he
  have e2 := congrArg (PowerSeries.coeff 2) he
  have e3 := congrArg (PowerSeries.coeff 3) he
  have e4 := congrArg (PowerSeries.coeff 4) he
  norm_num [pow_succ, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    PowerSeries.coeff_C, PowerSeries.coeff_X, h0] at e1 e2 e3 e4
  have h1 : PowerSeries.coeff 1 G = 0 := by linear_combination e1 / 4
  have h2 : PowerSeries.coeff 2 G = -A / 4 := by
    rw [h1] at e2
    linear_combination e2 / 4
  have h3 : PowerSeries.coeff 3 G = -B / 4 := by
    rw [h1, h2] at e3
    linear_combination e3 / 4
  have h4 : PowerSeries.coeff 4 G = A ^ 2 / 32 - C / 4 := by
    rw [h1, h2, h3] at e4
    linear_combination e4 / 4
  exact ⟨h1, h2, h3, h4⟩
theorem quartic_formal_square_root_coefficient
    (G H : PowerSeries ℂ) (A B C : ℂ)
    (hG : PowerSeries.coeff 1 G = 0 ∧
      PowerSeries.coeff 2 G = -A / 4 ∧
      PowerSeries.coeff 3 G = -B / 4 ∧
      PowerSeries.coeff 4 G = A ^ 2 / 32 - C / 4)
    (h0 : PowerSeries.coeff 0 H = 1)
    (he : ∀ k, PowerSeries.coeff k (H ^ 2) = (1 - (k : ℂ)) * PowerSeries.coeff k G) :
    PowerSeries.coeff 4 H = 3 * C / 8 - 7 * A ^ 2 / 128 := by
  obtain ⟨g1, g2, g3, g4⟩ := hG
  have e1 := he 1
  have e2 := he 2
  have e3 := he 3
  have e4 := he 4
  norm_num [pow_succ, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    h0, g1, g2, g3, g4] at e1 e2 e3 e4
  have h1 : PowerSeries.coeff 1 H = 0 := e1
  have h2 : PowerSeries.coeff 2 H = A / 8 := by
    rw [h1] at e2
    linear_combination e2 / 2
  have h3 : PowerSeries.coeff 3 H = B / 4 := by
    rw [h1, h2] at e3
    linear_combination e3 / 2
  rw [h1, h2, h3] at e4
  linear_combination e4 / 2
theorem quartic_analytic_inverse_coefficient
    (g H : ℂ → ℂ) (A B C : ℂ)
    (hga : AnalyticAt ℂ g 0) (hHa : AnalyticAt ℂ H 0)
    (hg0 : g 0 = 1) (hH0 : H 0 = 1)
    (hg : (fun t => g t ^ 4 + A * t ^ 2 * g t ^ 2 + B * t ^ 3 * g t + C * t ^ 4)
      =ᶠ[𝓝 (0 : ℂ)] (fun _ => 1))
    (hH : (fun t => H t ^ 2) =ᶠ[𝓝 (0 : ℂ)] exteriorJacobian g) :
    iteratedDeriv 4 H 0 / ((4 : ℕ).factorial : ℂ) = 3 * C / 8 - 7 * A ^ 2 / 128 := by
  have eg := analyticTaylorSeries_congr _ _ hg
  have hga2 : AnalyticAt ℂ (fun t => A * t ^ 2 * g t ^ 2) 0 :=
    (analyticAt_const.mul (analyticAt_id.pow 2)).mul (hga.pow 2)
  have hga3 : AnalyticAt ℂ (fun t => B * t ^ 3 * g t) 0 :=
    (analyticAt_const.mul (analyticAt_id.pow 3)).mul hga
  have hga4 : AnalyticAt ℂ (fun t : ℂ => C * t ^ 4) 0 :=
    analyticAt_const.mul (analyticAt_id.pow 4)
  rw [analyticTaylorSeries_add
      (fun t => g t ^ 4 + A * t ^ 2 * g t ^ 2 + B * t ^ 3 * g t)
      (fun t => C * t ^ 4) (((hga.pow 4).add hga2).add hga3) hga4,
    analyticTaylorSeries_add (fun t => g t ^ 4 + A * t ^ 2 * g t ^ 2)
      (fun t => B * t ^ 3 * g t) ((hga.pow 4).add hga2) hga3,
    analyticTaylorSeries_add (fun t => g t ^ 4) (fun t => A * t ^ 2 * g t ^ 2)
      (hga.pow 4) hga2,
    analyticTaylorSeries_mul (fun t => A * t ^ 2) (fun t => g t ^ 2)
      (analyticAt_const.mul (analyticAt_id.pow 2)) (hga.pow 2),
    analyticTaylorSeries_mul (fun t => B * t ^ 3) g
      (analyticAt_const.mul (analyticAt_id.pow 3)) hga,
    analyticTaylorSeries_mul (fun _ => C) (fun t => t ^ 4)
      analyticAt_const (analyticAt_id.pow 4),
    analyticTaylorSeries_mul (fun _ => A) (fun t => t ^ 2)
      analyticAt_const (analyticAt_id.pow 2),
    analyticTaylorSeries_mul (fun _ => B) (fun t => t ^ 3)
      analyticAt_const (analyticAt_id.pow 3),
    analyticTaylorSeries_pow g hga 4, analyticTaylorSeries_pow g hga 2] at eg
  simp only [analyticTaylorSeries_pow (fun t : ℂ => t) analyticAt_id, analyticTaylorSeries_id,
    analyticTaylorSeries_const, map_one] at eg
  have gcoeff := quartic_formal_inverse_coefficients (analyticTaylorSeries g) A B C
    (by simpa using hg0) eg
  have eh := analyticTaylorSeries_congr _ _ hH
  rw [analyticTaylorSeries_pow H hHa 2] at eh
  have hc (k : ℕ) : PowerSeries.coeff k (analyticTaylorSeries H ^ 2) =
      (1 - (k : ℂ)) * PowerSeries.coeff k (analyticTaylorSeries g) := by
    rw [eh]
    change PowerSeries.coeff k (analyticTaylorSeries (fun t => g t - t * deriv g t)) = _
    rw [analyticTaylorSeries_sub g (fun t => t * deriv g t) hga (analyticAt_id.mul hga.deriv), map_sub,
      analyticTaylorSeries_id_mul_deriv g hga]
    ring
  simpa only [analyticTaylorSeries_coeff] using
    quartic_formal_square_root_coefficient _ _ A B C gcoeff (by simpa using hH0) hc
theorem centered_quartic_homogenized_eval (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y =
      y ^ 4 + p.coeff 2 * t ^ 2 * y ^ 2 + p.coeff 1 * t ^ 3 * y + p.coeff 0 * t ^ 4 := by
  have hc3 : p.coeff 3 = 0 := by simpa only [IsCentered, hd, Nat.reduceSub] using hc
  have hpoly := monic_quartic_expansion p hp hd
  rw [hc3, C_0, zero_mul, add_zero] at hpoly
  by_cases ht : t = 0
  · subst t
    simp [homogenizedPolynomial_eval_zero p hp, hd]
  · rw [homogenizedPolynomial_eval_nonzero p t y ht, hd]
    conv_lhs => rw [hpoly]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    field_simp
theorem quartic_exterior_sqrt_coefficient (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    iteratedDeriv 4 H 0 / ((4 : ℕ).factorial : ℂ) =
      3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128 := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  apply quartic_analytic_inverse_coefficient g H _ _ _ (hga 0 h0) (hHa 0 h0) hg0 hH0
  · filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    rw [← centered_quartic_homogenized_eval p hp hd hc t (g t)]
    exact hg t ht
  · filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    exact hH t ht
end EHP
end
section
open Polynomial Complex
namespace EHP
theorem quartic_sum_critical_values (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) :
    (p.derivative.roots.map p.eval).sum = 3 * p.coeff 0 - (p.coeff 2) ^ 2 / 2 := by
  classical
  have hc3 : p.coeff 3 = 0 := by simpa only [IsCentered, hd, Nat.reduceSub] using hc
  have hpoly := monic_quartic_expansion p hp hd
  rw [hc3, C_0, zero_mul, add_zero] at hpoly
  have hder : p.derivative = C 4 * X ^ 3 + C (2 * p.coeff 2) * X + C (p.coeff 1) := by
    conv_lhs => rw [hpoly]
    simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X_pow,
      derivative_X, mul_one, add_zero, C_mul]
    norm_num
    ring
  have hdeg : p.derivative.natDegree = 3 := by rw [natDegree_derivative, hd]
  have hcard : p.derivative.roots.card = 3 := by
    rw [← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots, hdeg]
  obtain ⟨ζ₁, ζ₂, ζ₃, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hlc : p.derivative.leadingCoeff = 4 := by
    rw [← coeff_natDegree, hdeg, hder]
    simp
  have hprod := (IsAlgClosed.splits p.derivative).eq_prod_roots
  rw [hroots, hlc] at hprod
  simp at hprod
  have hexp : p.derivative = C 4 * X ^ 3 - C (4 * (ζ₁ + ζ₂ + ζ₃)) * X ^ 2 +
      C (4 * (ζ₁ * ζ₂ + ζ₁ * ζ₃ + ζ₂ * ζ₃)) * X - C (4 * ζ₁ * ζ₂ * ζ₃) := by
    rw [hprod]
    simp only [map_add, map_mul]
    ring
  have he2 := congrArg (fun q : ℂ[X] => q.coeff 2) (hder.symm.trans hexp)
  have he1 := congrArg (fun q : ℂ[X] => q.coeff 1) (hder.symm.trans hexp)
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at he2 he1
  norm_num at he2 he1
  have hz : ζ₃ = -ζ₁ - ζ₂ := by linear_combination he2
  have hA : p.coeff 2 = -2 * (ζ₁ ^ 2 + ζ₁ * ζ₂ + ζ₂ ^ 2) := by
    rw [hz] at he1
    linear_combination he1 / 2
  rw [hroots]
  simp
  conv_lhs => rw [hpoly]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  rw [hz, hA]
  ring
end EHP
end
section
open Complex Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace EHP
theorem inversePairTerm_integrable (a : ℕ → ℂ) (x θ R : ℝ) (jk : ℕ × ℕ)
    (hR : 0 < R) (hv : 0 < ((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) :
    IntegrableOn (fun r => inversePairTerm a x r θ jk) (Ioi R) := by
  let C : ℂ := a jk.1*conj (a jk.2)*
    Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I)
  have he : (fun r => inversePairTerm a x r θ jk) =
      fun r => C*((r^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ) := by
    funext r
    exact inversePairTerm_factor a x θ r jk
  rw [he]
  exact ((integrableOn_Ioi_rpow_of_lt (by linarith) hR).ofReal).const_mul C
theorem curvedTailPairChange_low_diagonal (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (hx : 0 < x) (hτ : 0 < τ) (hR : 0 < R) (j : ℕ)
    (hv1 : ((2 : ℝ)*j-1)*x ≤ 1) : curvedTailPairChange n a x τ R (j,j) ≤ 0 := by
  by_cases hj : j = 0
  · subst j
    rw [curvedTailPairChange_zero]
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hv : 0 < ((2 : ℝ)*j-1)*x := mul_pos (by linarith) hx
  have hp := diagonal_pair_change_nonpos n a x τ 0 1 R j hτ hR hv hv1
  have hm := diagonal_pair_change_nonpos n a x τ Real.pi (-1) R j hτ hR hv hv1
  unfold curvedTailPairChange
  simp only [relativeCurvedPairTerm, straightPairTerm,
    show (j,j) ≠ (0,0) by simp [hj], ite_false, ite_true, Complex.add_re]
  exact add_nonpos hp hm
theorem integral_four_re {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f₁ f₂ f₃ f₄ : α → ℂ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ r, (f₁ r+f₂ r+(f₃ r+f₄ r)).re ∂μ) =
      ((∫ r, f₁ r ∂μ)+(∫ r, f₂ r ∂μ)+((∫ r, f₃ r ∂μ)+(∫ r, f₄ r ∂μ))).re := by
  have hh : (∫ r, (f₁ r+f₂ r+(f₃ r+f₄ r)).re ∂μ) =
      (∫ r, f₁ r+f₂ r+(f₃ r+f₄ r) ∂μ).re :=
    Complex.reCLM.integral_comp_comm ((h₁.add h₂).add (h₃.add h₄))
  have hsplit := integral_add (h₁.add h₂) (h₃.add h₄)
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_add h₁ h₂, integral_add h₃ h₄] at hh
  exact hh
theorem curvedTailPairChange_first_pair_sum (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (hn : 2 ≤ n) (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1)
    (hx : 0 < x) (hx1 : x < 1) (hτ : 0 < τ) (hR : 0 < R) :
    curvedTailPairChange n a x τ R (n,0)+curvedTailPairChange n a x τ R (0,n) =
      ∫ r in Ioo (curvedRayStart τ R) (1/τ), firstCurvedPairContribution n a x τ r := by
  let s := curvedRayStart τ R
  have hs := curvedRayStart_mem τ R hτ hR
  have hc (θ ε : ℝ) (jk : ℕ × ℕ) :=
    curvedPairTerm_integrable n a x τ θ ε s hx hτ hs.1 hs.2 jk
  have hv : 0 < ((n : ℝ)-1)*x := by nlinarith only [hnx, hx1]
  have hi (θ : ℝ) (jk : ℕ × ℕ) (hh : jk = (n,0) ∨ jk = (0,n)) :
      IntegrableOn (fun r => inversePairTerm a x r θ jk) (Ioi R) := by
    apply inversePairTerm_integrable a x θ R jk hR
    rcases hh with rfl | rfl <;> simpa using hv
  have hcurved := integral_four_re (volume.restrict (Ioo s (1/τ)))
    (curvedPairTerm n a x τ 0 1 (n,0)) (curvedPairTerm n a x τ 0 1 (0,n))
    (curvedPairTerm n a x τ Real.pi (-1) (n,0)) (curvedPairTerm n a x τ Real.pi (-1) (0,n))
    (hc 0 1 (n,0)) (hc 0 1 (0,n)) (hc Real.pi (-1) (n,0)) (hc Real.pi (-1) (0,n))
  have hstraight := integral_four_re (volume.restrict (Ioi R))
    (fun r => inversePairTerm a x r 0 (n,0)) (fun r => inversePairTerm a x r 0 (0,n))
    (fun r => inversePairTerm a x r Real.pi (n,0)) (fun r => inversePairTerm a x r Real.pi (0,n))
    (hi 0 (n,0) (Or.inl rfl)) (hi 0 (0,n) (Or.inr rfl))
    (hi Real.pi (n,0) (Or.inl rfl)) (hi Real.pi (0,n) (Or.inr rfl))
  simp_rw [first_inverse_pairs_straight_cancel n a x _ ha0 hnx] at hstraight
  rw [integral_zero] at hstraight
  unfold curvedTailPairChange
  have hn0 : n ≠ 0 := by omega
  simp only [relativeCurvedPairTerm, straightPairTerm, Prod.mk.injEq, hn0,
    false_and, and_false, ite_false, ZMod.natCast_self, Nat.cast_zero, ite_true,
    intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo,
    Complex.add_re, Complex.sub_re]
  change (∫ r in Ioo s (1/τ), curvedPairTerm n a x τ 0 1 (n,0) r).re -
      (∫ r in Ioi R, inversePairTerm a x r 0 (n,0)).re +
      ((∫ r in Ioo s (1/τ), curvedPairTerm n a x τ Real.pi (-1) (n,0) r).re -
        (∫ r in Ioi R, inversePairTerm a x r Real.pi (n,0)).re) +
    ((∫ r in Ioo s (1/τ), curvedPairTerm n a x τ 0 1 (0,n) r).re -
      (∫ r in Ioi R, inversePairTerm a x r 0 (0,n)).re +
      ((∫ r in Ioo s (1/τ), curvedPairTerm n a x τ Real.pi (-1) (0,n) r).re -
        (∫ r in Ioi R, inversePairTerm a x r Real.pi (0,n)).re)) = _
  change (∫ r in Ioo s (1/τ), firstCurvedPairContribution n a x τ r) = _ at hcurved
  simp only [Complex.add_re] at hcurved hstraight
  linarith only [hcurved, hstraight]
theorem curvedTailPairChange_first_pair_bound (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (hn : 2 ≤ n) (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1)
    (hx : 0 < x) (hx1 : x < 1) (hτ : 0 < τ) (hR : 0 < R) :
    curvedTailPairChange n a x τ R (n,0)+curvedTailPairChange n a x τ R (0,n) ≤
      2*max 0 (a n).im*realBetaIntegral (x/2) (1/2)*τ^(1-x) := by
  rw [curvedTailPairChange_first_pair_sum n a x τ R hn ha0 hnx hx hx1 hτ hR]
  have hs := curvedRayStart_mem τ R hτ hR
  exact (first_curved_pair_integral_bound n a x τ (curvedRayStart τ R)
    ha0 hnx hx hτ hs.1 hs.2).2
end EHP
end
section
open scoped BigOperators
namespace EHP
theorem highPairKernel_zero_row_support (n k : ℕ) (x s : ℝ)
    (hx : 0 < x) (hnx : (n : ℝ)*x = 1)
    (h : highPairKernel n x s 0 k ≠ 0) : ∃ q : ℕ, k = n*(q+2) := by
  unfold highPairKernel at h
  split_ifs at h with hc
  · have hdiv : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp (by simpa using hc.1.symm)
    obtain ⟨q, rfl⟩ := hdiv
    have he : ((0 : ℝ)+(n*q : ℕ)-1)*x = (q : ℝ)-x := by
      push_cast
      linear_combination (q : ℝ)*hnx
    simp only [Nat.cast_zero] at hc
    rw [he] at hc
    have hqR : (1 : ℝ) < q := by linarith [hc.2]
    have hq : 2 ≤ q := by exact_mod_cast hqR
    exact ⟨q-2, by rw [Nat.sub_add_cancel hq]⟩
  · exact (h rfl).elim
theorem highPairKernel_zero_row_multiple (n q : ℕ) (x s : ℝ)
    (hx : x < 1) (hnx : (n : ℝ)*x = 1) :
    highPairKernel n x s 0 (n*(q+2)) = curvedLinearWeight x s q := by
  have hnxq : (n*(q+2) : ℕ)*x = (q : ℝ)+2 := by
    push_cast
    linear_combination ((q : ℝ)+2)*hnx
  have he : ((0 : ℝ)+(n*(q+2) : ℕ)-1)*x = (q : ℝ)+2-x := by
    nlinarith only [hnxq]
  have hm : |((0 : ℝ)-(n*(q+2) : ℕ))*x| = (q : ℝ)+2 := by
    rw [zero_sub, neg_mul, abs_neg, hnxq, abs_of_nonneg (by positivity)]
  have hp : -((0 : ℝ)+(n*(q+2) : ℕ))*x = -((q : ℝ)+2) := by
    nlinarith only [hnxq]
  have hc : ((0 : ℕ) : ZMod n) = ((n*(q+2) : ℕ) : ZMod n) := by simp
  have hv : 1 < ((0 : ℝ)+(n*(q+2) : ℕ)-1)*x := by
    rw [he]
    have hq := Nat.cast_nonneg (α := ℝ) q
    linarith
  unfold highPairKernel
  simp only [Nat.cast_zero] at hc ⊢
  rw [if_pos ⟨hc, hv⟩, he, hm, hp]
  rfl
theorem high_pair_zero_row_sum (n : ℕ) (hn : 0 < n) (x s : ℝ) (a : ℕ → ℂ)
    (ha0 : a 0 = 1) (hx : 0 < x) (hx1 : x < 1) (hnx : (n : ℝ)*x = 1)
    (hw : Summable (fun q => ‖a (n*(q+2))‖*curvedLinearWeight x s q)) :
    Summable (fun k => highPairKernel n x s 0 k*‖a 0‖*‖a k‖) ∧
      (∑' k, highPairKernel n x s 0 k*‖a 0‖*‖a k‖) =
        ∑' q, ‖a (n*(q+2))‖*curvedLinearWeight x s q := by
  let f : ℕ → ℕ := fun q => n*(q+2)
  let w : ℕ → ℝ := fun k => highPairKernel n x s 0 k*‖a 0‖*‖a k‖
  have hf : Function.Injective f := by
    intro q r h
    have hh : q+2 = r+2 := mul_left_cancel₀ hn.ne' h
    omega
  have hzero (k : ℕ) (hk : k ∉ Set.range f) : w k = 0 := by
    have hK : highPairKernel n x s 0 k = 0 := by
      by_contra hK
      obtain ⟨q, hq⟩ := highPairKernel_zero_row_support n k x s hx hnx hK
      exact hk ⟨q, hq.symm⟩
    simp only [w, hK, zero_mul]
  have he (q : ℕ) : w (f q) = ‖a (n*(q+2))‖*curvedLinearWeight x s q := by
    simp only [w, f, highPairKernel_zero_row_multiple n q x s hx1 hnx,
      ha0, norm_one, mul_one, mul_comm]
  have hh : HasSum (w ∘ f) (∑' q, ‖a (n*(q+2))‖*curvedLinearWeight x s q) := by
    change HasSum (fun q => w (f q)) _
    simpa only [he] using hw.hasSum
  have hs : HasSum w (∑' q, ‖a (n*(q+2))‖*curvedLinearWeight x s q) :=
    (hf.hasSum_iff hzero).mp hh
  exact ⟨hs.summable, hs.tsum_eq⟩
end EHP
end
section
open scoped BigOperators
namespace EHP
theorem nonnegative_matrix_decomposition (w : ℕ → ℕ → ℝ)
    (hw : ∀ j k, 0 ≤ w j k) (hsym : ∀ j k, w j k = w k j)
    (h00 : w 0 0 = 0) (h1 : ∀ k, w 1 k = 0)
    (hr : Summable (w 0))
    (ht : Summable (fun jk : ℕ × ℕ => w (jk.1+2) (jk.2+2))) :
    Summable (fun jk : ℕ × ℕ => w jk.1 jk.2) ∧
      (∑' jk : ℕ × ℕ, w jk.1 jk.2) =
        2*(∑' k, w 0 k)+(∑' jk : ℕ × ℕ, w (jk.1+2) (jk.2+2)) := by
  obtain ⟨htrow, htouter⟩ := (summable_prod_of_nonneg (fun jk : ℕ × ℕ => hw _ _)).mp ht
  have h01 : w 0 1 = 0 := by rw [hsym, h1]
  have hrall (j : ℕ) : Summable (w j) := by
    rcases j with _ | (_ | j)
    · exact hr
    · change Summable (fun k => w 1 k)
      simpa only [h1] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
    · apply (summable_nat_add_iff 2).mp
      exact htrow j
  have hsplit (j : ℕ) : (∑' k, w (j+2) k) = w (j+2) 0+∑' k, w (j+2) (k+2) := by
    have hh := (hrall (j+2)).sum_add_tsum_nat_add 2
    have hj1 : w (j+2) 1 = 0 := by rw [hsym, h1]
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hj1, add_zero] using hh.symm
  have hcol : Summable (fun j => w (j+2) 0) := by
    simpa only [hsym _ 0] using (summable_nat_add_iff 2).mpr hr
  have houter : Summable (fun j => ∑' k, w j k) := by
    apply (summable_nat_add_iff 2).mp
    simpa only [hsplit] using hcol.add htouter
  have hsum : Summable (fun jk : ℕ × ℕ => w jk.1 jk.2) :=
    (summable_prod_of_nonneg (fun jk : ℕ × ℕ => hw _ _)).mpr ⟨hrall, houter⟩
  have hcolsum : (∑' j, w (j+2) 0) = ∑' j, w 0 j := by
    have hh := hr.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h00, h01, add_zero, zero_add] at hh
    simpa only [hsym _ 0] using hh
  have ho := houter.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1, tsum_zero,
    zero_add, add_zero, hsplit] at ho
  rw [hcol.tsum_add htouter, hcolsum] at ho
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod, ht.tsum_prod]
  linarith only [ho]
end EHP
end
section
open scoped BigOperators
namespace EHP
theorem high_pair_total_bound (n : ℕ) (hn : 0 < n) (x s T H A : ℝ) (a : ℕ → ℂ)
    (hx : 0 < x) (hx1 : x < 1) (hnx : (n : ℝ)*x = 1) (hs : 0 ≤ s)
    (hT0 : 0 ≤ T) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (ha0 : a 0 = 1) (ha1 : a 1 = 0)
    (hrow : ∀ j, Summable (fun k => highPairKernel n x s (j+2) (k+2)))
    (hT : ∀ j, (∑' k, highPairKernel n x s (j+2) (k+2)) ≤ T)
    (ha : Summable (fun j => ‖a (j+2)‖^2))
    (haH : (∑' j, ‖a (j+2)‖^2) ≤ H^2)
    (hw : Summable (fun q => (curvedLinearWeight x s q)^2))
    (hwA : (∑' q, (curvedLinearWeight x s q)^2) ≤ A^2) :
    Summable (fun jk : ℕ × ℕ => highPairKernel n x s jk.1 jk.2*‖a jk.1‖*‖a jk.2‖) ∧
      (∑' jk : ℕ × ℕ, highPairKernel n x s jk.1 jk.2*‖a jk.1‖*‖a jk.2‖) ≤
        T*H^2+2*H*A := by
  let w : ℕ → ℕ → ℝ := fun j k => highPairKernel n x s j k*‖a j‖*‖a k‖
  obtain ⟨hlin, hlinB⟩ := high_pair_linear_bound n hn x s H A a hx1 hs hH hA ha haH hw hwA
  obtain ⟨hr, hrB⟩ := high_pair_zero_row_sum n hn x s a ha0 hx hx1 hnx hlin
  obtain ⟨ht, htB⟩ := high_pair_quadratic_bound n x s T H a hs hT0 hrow hT ha haH
  have hw0 (j k : ℕ) : 0 ≤ w j k := by
    exact mul_nonneg (mul_nonneg (highPairKernel_nonneg n x s hs j k) (norm_nonneg _)) (norm_nonneg _)
  have hsym (j k : ℕ) : w j k = w k j := by
    dsimp only [w]
    rw [highPairKernel_symm n x s j k]
    ring
  have h00 : w 0 0 = 0 := by
    have hh : ¬ (1 : ℝ) < ((0 : ℝ)+0-1)*x := by linarith
    simp only [w, highPairKernel, Nat.cast_zero, hh, and_false, ite_false, zero_mul]
  have h1 (k : ℕ) : w 1 k = 0 := by simp only [w, ha1, norm_zero, mul_zero, zero_mul]
  obtain ⟨hS, hSB⟩ := nonnegative_matrix_decomposition w hw0 hsym h00 h1 hr ht
  refine ⟨hS, ?_⟩
  change (∑' jk : ℕ × ℕ, w jk.1 jk.2) ≤ _
  rw [hSB]
  change 2*(∑' k, highPairKernel n x s 0 k*‖a 0‖*‖a k‖)+
    (∑' jk : ℕ × ℕ, highPairKernel n x s (jk.1+2) (jk.2+2)*‖a (jk.1+2)‖*‖a (jk.2+2)‖) ≤ _
  rw [hrB]
  linarith only [hlinB, htB]
end EHP
end
section
open Complex Set MeasureTheory
open scoped Topology BigOperators
namespace EHP
theorem curvedTailPairChange_remainder_bound (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ → ℂ) (x τ R : ℝ) (hx : 0 < x) (hnx : (n : ℝ)*x = 1)
    (hτ : 0 < τ) (hR : 0 < R) (hsmall : τ*R ≤ 1/2)
    (jk : ℕ × ℕ) (hleft : jk ≠ (n,0)) (hright : jk ≠ (0,n)) :
    curvedTailPairChange n a x τ R jk ≤
      2*τ*(curvedRayStart τ R)^(1+x)*
        (highPairKernel n x (curvedRayStart τ R) jk.1 jk.2*‖a jk.1‖*‖a jk.2‖) := by
  by_cases hc : (jk.1 : ZMod n) = (jk.2 : ZMod n)
  · by_cases hv : 1 < ((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x
    · exact curvedTailPairChange_high_bound n a x τ R hx hτ hR hsmall jk hc hv
    · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hxval : x = (n : ℝ)⁻¹ := by
        apply mul_left_cancel₀ hnR
        rw [hnx, mul_inv_cancel₀ hnR]
      have hs : jk.1+jk.2 ≤ n+1 :=
        (pair_exponent_le_one_iff n jk.1 jk.2 (by omega)).mp (by simpa only [← hxval] using not_lt.mp hv)
      rcases low_congruent_pair_classification n jk.1 jk.2 hn hc hs with he | he | he
      · have hjk : jk = (jk.1,jk.1) := Prod.ext rfl he.symm
        have hdiag := curvedTailPairChange_low_diagonal n a x τ R hx hτ hR jk.1
          (by have hh := not_lt.mp hv; rw [← he] at hh; nlinarith only [hh])
        have hvdiag : ¬ 1 < ((jk.1 : ℝ)+(jk.1 : ℝ)-1)*x := by
          simpa only [← he] using hv
        rw [hjk, highPairKernel, if_neg (fun h => hvdiag h.2), zero_mul, zero_mul, mul_zero]
        exact hdiag
      · exact (hright (Prod.ext he.1 he.2)).elim
      · exact (hleft (Prod.ext he.1 he.2)).elim
  · rw [curvedTailPairChange_noncongruent n a x τ R jk hc]
    simp only [highPairKernel, hc, false_and, ite_false, zero_mul, mul_zero, le_refl]
theorem curved_tail_bound_from_pair_sum (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ → ℂ) (x τ R T H A S : ℝ)
    (hx : 0 < x) (hx1 : x < 1) (hnx : (n : ℝ)*x = 1)
    (hτ : 0 < τ) (hR : 0 < R) (hsmall : τ*R ≤ 1/2)
    (hT0 : 0 ≤ T) (hH : 0 ≤ H) (hA : 0 ≤ A) (ha0 : a 0 = 1) (ha1 : a 1 = 0)
    (hrow : ∀ j, Summable (fun k => highPairKernel n x (curvedRayStart τ R) (j+2) (k+2)))
    (hT : ∀ j, (∑' k, highPairKernel n x (curvedRayStart τ R) (j+2) (k+2)) ≤ T)
    (ha : Summable (fun j => ‖a (j+2)‖^2))
    (haH : (∑' j, ‖a (j+2)‖^2) ≤ H^2)
    (hw : Summable (fun q => (curvedLinearWeight x (curvedRayStart τ R) q)^2))
    (hwA : (∑' q, (curvedLinearWeight x (curvedRayStart τ R) q)^2) ≤ A^2)
    (hS : HasSum (curvedTailPairChange n a x τ R) S) :
    S ≤ 2*max 0 (a n).im*realBetaIntegral (x/2) (1/2)*τ^(1-x) +
      2*τ*(curvedRayStart τ R)^(1+x)*(T*H^2+2*H*A) := by
  let B : ℕ × ℕ → ℝ := fun jk => highPairKernel n x (curvedRayStart τ R) jk.1 jk.2*
    ‖a jk.1‖*‖a jk.2‖
  let D : ℝ := 2*τ*(curvedRayStart τ R)^(1+x)
  have hs := (curvedRayStart_mem τ R hτ hR).1
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB0 (jk : ℕ × ℕ) : 0 ≤ B jk := by
    exact mul_nonneg (mul_nonneg (highPairKernel_nonneg n x (curvedRayStart τ R) hs.le _ _)
      (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨hB, hBT⟩ := high_pair_total_bound n (by omega) x (curvedRayStart τ R) T H A a
    hx hx1 hnx hs.le hT0 hH hA ha0 ha1 hrow hT ha haH hw hwA
  have hdistinct : (0,n) ≠ (n,0) := by simp [show n ≠ 0 by omega]
  have hrem := hasSum_ite_sub_hasSum (hasSum_ite_sub_hasSum hS (n,0)) (0,n)
  simp only [hdistinct, ite_false] at hrem
  have hpoint (jk : ℕ × ℕ) :
      (if jk = (0,n) then 0 else if jk = (n,0) then 0 else curvedTailPairChange n a x τ R jk) ≤
        D*B jk := by
    by_cases hr : jk = (0,n)
    · simp only [hr, ite_true]
      exact mul_nonneg hD (hB0 _)
    by_cases hl : jk = (n,0)
    · simp only [hl, ite_true, ite_self]
      exact mul_nonneg hD (hB0 _)
    simp only [hr, hl, ite_false]
    exact curvedTailPairChange_remainder_bound n hn a x τ R hx hnx hτ hR hsmall jk hl hr
  have hb := Summable.tsum_le_tsum hpoint hrem.summable (hB.mul_left D)
  rw [hrem.tsum_eq, tsum_mul_left] at hb
  have hbT := mul_le_mul_of_nonneg_left hBT hD
  have hfirst := curvedTailPairChange_first_pair_bound n a x τ R hn ha0 hnx hx hx1 hτ hR
  change S ≤ _+D*(T*H^2+2*H*A)
  linarith only [hb, hbT, hfirst]
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology BigOperators
namespace EHP
theorem exterior_curved_tail_bound (p : ℂ[X]) [UBound p.natDegree] [CLSH] (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ R T E A : ℝ) (hτ : 0 < τ) (hR : 1 < R)
    (hs : 1 < curvedRayStart τ R) (hsmall : τ*R ≤ 1/2)
    (hT0 : 0 ≤ T) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (henergy : mobiusUniversalBound p.natDegree/(2*Real.pi)-1 ≤ E^2)
    (hrow : ∀ j, Summable (fun k => highPairKernel p.natDegree
      (p.natDegree : ℝ)⁻¹ (curvedRayStart τ R) (j+2) (k+2)))
    (hT : ∀ j, (∑' k, highPairKernel p.natDegree
      (p.natDegree : ℝ)⁻¹ (curvedRayStart τ R) (j+2) (k+2)) ≤ T)
    (hw : Summable (fun q => (curvedLinearWeight
      (p.natDegree : ℝ)⁻¹ (curvedRayStart τ R) q)^2))
    (hwA : (∑' q, (curvedLinearWeight
      (p.natDegree : ℝ)⁻¹ (curvedRayStart τ R) q)^2) ≤ A^2) :
    curvedTailRelativeChange p τ R ≤
      2*max 0 (iteratedDeriv p.natDegree H 0/(p.natDegree.factorial : ℂ)).im*
        realBetaIntegral ((p.natDegree : ℝ)⁻¹/2) (1/2)*τ^(1-(p.natDegree : ℝ)⁻¹) +
      2*τ*(curvedRayStart τ R)^(1+(p.natDegree : ℝ)⁻¹)*(T*E^2+2*E*A) := by
  have hnR : 1 < (p.natDegree : ℝ) := by exact_mod_cast (show 1 < p.natDegree by omega)
  have hx : 0 < (p.natDegree : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hnR)
  have hx1 : (p.natDegree : ℝ)⁻¹ < 1 := (inv_lt_one₀ (zero_lt_one.trans hnR)).mpr hnR
  have hnx : (p.natDegree : ℝ)*(p.natDegree : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ (zero_lt_one.trans hnR).ne'
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
  have ha0 : a 0 = 1 := by simp [a, hH0]
  have ha1 : a 1 = 0 := by simp [a, iteratedDeriv_one, hH1]
  obtain ⟨hall, hsum⟩ := exterior_coefficient_square_sum_bound p hp hn hcv g H hg0 hga hg
    hH0 hH1 hHa hH
  have ha : Summable (fun j => ‖a (j+2)‖^2) :=
    (summable_nat_add_iff 2).mpr hall
  have hS := exterior_curved_tail_change_hasSum p hp hn hcv g H hg0 hga hg
    hHa hH0 hH τ R hτ hR hs
  exact curved_tail_bound_from_pair_sum p.natDegree hn a (p.natDegree : ℝ)⁻¹ τ R T E A
    (curvedTailRelativeChange p τ R) hx hx1 hnx hτ (zero_lt_one.trans hR) hsmall
    hT0 hE hA ha0 ha1 hrow hT ha (hsum.trans henergy) hw hwA hS
end EHP
end
section
open Complex
namespace EHP
theorem quartic_critical_invariant_identity (s t A B C : ℂ)
    (hA : A = -2 * (s ^ 2 + s * t + t ^ 2))
    (hB : B = 4 * s * t * (s + t)) :
    let V : ℂ → ℂ := fun z => z ^ 4 + A * z ^ 2 + B * z + C
    let m := C - A ^ 2 / 6
    let v₁ := V s - m
    let v₂ := V t - m
    let v₃ := V (-s - t) - m
    let x := v₁ * v₂ + v₁ * v₃ + v₂ * v₃
    let y := v₁ * v₂ * v₃
    3 * A ^ 8 + 96 * A ^ 4 * x - 768 * A ^ 2 * y - 256 * x ^ 2 = 0 := by
  dsimp only
  rw [hA, hB]
  ring
theorem quartic_invariant_real_bound (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (h : 3 * a ^ 4 ≤ 192 * a ^ 2 * δ ^ 2 +
      (16384 / 9) * a * δ ^ 3 + 1024 * δ ^ 4) : a ≤ 12 * δ := by
  by_cases hδ0 : δ = 0
  · subst δ
    norm_num at h
    have hz : a ^ 4 = 0 := le_antisymm (by linarith) (by positivity)
    have := (pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp hz
    simp [this]
  have hδp : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
  by_contra hn
  have hgt : 12 < a / δ := (lt_div_iff₀ hδp).mpr (lt_of_not_ge hn)
  have hnrm : 3 * (a / δ) ^ 4 ≤ 192 * (a / δ) ^ 2 + (16384 / 9) * (a / δ) + 1024 := by
    have h' := (div_le_div_iff_of_pos_right (pow_pos hδp 4)).mpr h
    convert! h' using 1 <;> field_simp <;> ring
  have hp3 := pow_nonneg (sub_nonneg.mpr hgt.le) 3
  have hp4 := pow_nonneg (sub_nonneg.mpr hgt.le) 4
  have hp2 := sq_nonneg (a / δ - 12)
  nlinarith
theorem quartic_coefficient_bound_of_invariants (A x y : ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hx : ‖x‖ ≤ 2 * δ ^ 2) (hy : ‖y‖ ≤ (64 / 27) * δ ^ 3)
    (he : 3 * A ^ 8 + 96 * A ^ 4 * x - 768 * A ^ 2 * y - 256 * x ^ 2 = 0) :
    ‖A‖ ^ 2 ≤ 12 * δ := by
  have he' : (3 : ℂ) * A ^ 8 = -96 * A ^ 4 * x + 768 * A ^ 2 * y + 256 * x ^ 2 := by
    linear_combination he
  have hnorm : 3 * ‖A‖ ^ 8 ≤ 96 * ‖A‖ ^ 4 * ‖x‖ + 768 * ‖A‖ ^ 2 * ‖y‖ + 256 * ‖x‖ ^ 2 := by
    calc
      3 * ‖A‖ ^ 8 = ‖(3 : ℂ) * A ^ 8‖ := by simp
      _ = ‖-96 * A ^ 4 * x + 768 * A ^ 2 * y + 256 * x ^ 2‖ := congrArg norm he'
      _ ≤ ‖-96 * A ^ 4 * x + 768 * A ^ 2 * y‖ + ‖256 * x ^ 2‖ := norm_add_le _ _
      _ ≤ (‖-96 * A ^ 4 * x‖ + ‖768 * A ^ 2 * y‖) + ‖256 * x ^ 2‖ :=
        add_le_add (norm_add_le _ _) (le_refl _)
      _ = _ := by norm_num [norm_mul, norm_pow]
  have hx2 : ‖x‖ ^ 2 ≤ (2 * δ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have h1 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 96 * ‖A‖ ^ 4 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 768 * ‖A‖ ^ 2 by positivity)
  apply quartic_invariant_real_bound (‖A‖ ^ 2) δ (by positivity) hδ
  nlinarith
end EHP
end
section
open scoped BigOperators
namespace EHP
theorem hasSum_quartic_coarse_row (j N : ℕ) :
    HasSum (fun k : ℕ => (6+2*((j:ℝ)+(k+N:ℕ)))*(4/5:ℝ)^(j+(k+N)))
      ((70+10*(j+N:ℕ))*(4/5:ℝ)^(j+N)) := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤4/5) (by norm_num : (4/5:ℝ)<1)
  have hk := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(4/5:ℝ)‖<1)
  have hh := ((hg.mul_left (6+2*((j+N:ℕ):ℝ))).add (hk.mul_left 2)).mul_left ((4/5:ℝ)^(j+N))
  convert! hh using 1
  · ext k
    rw [show j+(k+N) = j+N+k by omega, pow_add]
    push_cast
    ring
  · norm_num
    push_cast
    ring
theorem quartic_coarse_row_antitone :
    Antitone (fun m : ℕ => (70+10*(m:ℝ))*(4/5:ℝ)^m) := by
  apply antitone_nat_of_succ_le
  intro m
  rw [pow_succ]
  push_cast
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hpow : 0 ≤ (4/5:ℝ)^m := by positivity
  nlinarith
end EHP
end
section
open scoped BigOperators
namespace EHP
set_option maxHeartbeats 4000000 in
theorem quartic_pair_prefix_bound (j : ℕ) (hj : j < 18) :
    (∑ k ∈ Finset.range 40, quarticPairMajorant (j+2) (k+2)) ≤ (14/5:ℝ) := by
  simp only [quarticPairMajorant, ZMod.natCast_eq_natCast_iff']
  interval_cases j <;> norm_num [Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
theorem quartic_pair_row_summable (j : ℕ) :
    Summable (fun k => quarticPairMajorant (j+2) (k+2)) :=
  Summable.of_nonneg_of_le
    (fun k => quarticPairMajorant_nonneg (j+2) (k+2))
    (fun k => quarticPairMajorant_coarse (j+2) (k+2))
    (hasSum_quartic_coarse_row (j+2) 2).summable
set_option maxHeartbeats 4000000 in
theorem quartic_pair_row_bound (j : ℕ) :
    (∑' k, quarticPairMajorant (j+2) (k+2)) ≤ 3 := by
  have hsum := quartic_pair_row_summable j
  by_cases hj : j < 18
  · have ht : (∑' k, quarticPairMajorant (j+2) (k+40+2)) ≤
        (70+10*((j+2+42:ℕ):ℝ))*(4/5:ℝ)^(j+2+42) := by
      have hmajor := hasSum_quartic_coarse_row (j+2) 42
      have hsmall : Summable (fun k => quarticPairMajorant (j+2) (k+40+2)) :=
        (summable_nat_add_iff 40).mpr hsum
      apply (hsmall.tsum_le_tsum (fun k => ?_) hmajor.summable).trans_eq hmajor.tsum_eq
      convert! quarticPairMajorant_coarse (j+2) (k+42) using 1 <;> congr 1 <;> omega
    have htail : (∑' k, quarticPairMajorant (j+2) (k+40+2)) ≤ (1/5:ℝ) := by
      apply ht.trans
      apply (quartic_coarse_row_antitone (show 44 ≤ j+2+42 by omega)).trans
      norm_num
    have he := hsum.sum_add_tsum_nat_add 40
    have hp := quartic_pair_prefix_bound j hj
    linarith
  · have hm := hasSum_quartic_coarse_row (j+2) 2
    apply (hsum.tsum_le_tsum (fun k => quarticPairMajorant_coarse (j+2) (k+2))
      hm.summable).trans
    rw [hm.tsum_eq]
    apply (quartic_coarse_row_antitone (show 22 ≤ j+2+2 by omega)).trans
    norm_num
set_option maxHeartbeats 4000000 in
theorem quartic_high_pair_rows (s : ℝ) (hs : (625/256:ℝ) ≤ s) :
    (∀ j, Summable (fun k => highPairKernel 4 (1/4) s (j+2) (k+2))) ∧
      (∀ j, (∑' k, highPairKernel 4 (1/4) s (j+2) (k+2)) ≤ 3) := by
  have hs0 : 0 ≤ s := le_trans (by norm_num : (0:ℝ)≤625/256) hs
  have hi (j : ℕ) : Summable (fun k => highPairKernel 4 (1/4) s (j+2) (k+2)) :=
    Summable.of_nonneg_of_le
      (fun k => highPairKernel_nonneg 4 (1/4) s hs0 (j+2) (k+2))
      (fun k => quartic_highPairKernel_le s hs (j+2) (k+2))
      (quartic_pair_row_summable j)
  exact ⟨hi, fun j => ((hi j).tsum_le_tsum
    (fun k => quartic_highPairKernel_le s hs (j+2) (k+2))
    (quartic_pair_row_summable j)).trans (quartic_pair_row_bound j)⟩
end EHP
end
section
open scoped BigOperators
namespace EHP
theorem quartic_linear_kernel_bound (q : ℕ) :
    curvedRayKernelBound ((q:ℝ)+2-1/4) ((q:ℝ)+2) ≤ 8+2*(q:ℝ) := by
  by_cases hq : q = 0
  · subst q
    norm_num [curvedRayKernelBound]
    linarith [Real.pi_lt_d4]
  · have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have hm : min ((q:ℝ)+2-1/4-1) 1 = 1 := min_eq_right (by linarith)
    have hv : 0 < (q:ℝ)+2-1/4 := by linarith
    have hi : 1/((q:ℝ)+2-1/4) ≤ 1 := (div_le_one hv).mpr (by linarith)
    have hp := mul_le_mul_of_nonneg_right (show Real.pi ≤ 4 by linarith [Real.pi_lt_d4])
      (show 0 ≤ (q:ℝ)+2 by positivity)
    unfold curvedRayKernelBound
    rw [hm, div_one]
    linarith
theorem quartic_linear_weight_bound (s : ℝ) (hs : (625/256:ℝ) ≤ s) (q : ℕ) :
    curvedLinearWeight (1/4) s q ≤ (8+2*(q:ℝ))*(256/625:ℝ)^(q+2) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hinv : s⁻¹ ≤ (256/625:ℝ) := by
    rw [← one_div]
    exact (div_le_iff₀ hs0).mpr (by linarith)
  have hp : s^(-((q:ℝ)+2)) ≤ (256/625:ℝ)^(q+2) := by
    rw [show -((q:ℝ)+2) = -((q+2:ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg hs0.le, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hs0.le) hinv _
  unfold curvedLinearWeight
  exact mul_le_mul (quartic_linear_kernel_bound q) hp
    (Real.rpow_nonneg hs0.le _) (by positivity)
theorem quartic_linear_square_majorant :
    Summable (fun q : ℕ => ((8+2*(q:ℝ))*(256/625:ℝ)^(q+2))^2) ∧
      (∑' q : ℕ, ((8+2*(q:ℝ))*(256/625:ℝ)^(q+2))^2) ≤ (8/5:ℝ)^2 := by
  let r : ℝ := 256/625
  have hr : ‖r^2‖ < 1 := by norm_num [r]
  have h0 := hasSum_geometric_of_lt_one (sq_nonneg r) (by norm_num [r] : r^2<1)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hr
  have hh := (((h0.mul_left (64:ℝ)).add (h1.mul_left 32)).add (h2.mul_left 4)).mul_left (r^4)
  have he (q : ℕ) :
      ((8+2*(q:ℝ))*r^(q+2))^2 =
        r^4*(64*(r^2)^q+32*((q:ℝ)*(r^2)^q)+4*((q:ℝ)^2*(r^2)^q)) := by
    have hp : (r^2)^q = (r^q)^2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 q]
    rw [hp, mul_pow, pow_add]
    ring
  have hs : HasSum (fun q : ℕ => ((8+2*(q:ℝ))*r^(q+2))^2)
      (r^4*(64*(1-r^2)⁻¹+32*(r^2/(1-r^2)^2)+4*(r^2*(1+r^2)/(1-r^2)^3))) := by
    simpa only [he] using hh
  refine ⟨hs.summable, ?_⟩
  change (∑' q : ℕ, ((8+2*(q:ℝ))*r^(q+2))^2) ≤ _
  rw [hs.tsum_eq]
  norm_num [r]
theorem quartic_linear_square_bound (s : ℝ) (hs : (625/256:ℝ) ≤ s) :
    Summable (fun q => (curvedLinearWeight (1/4) s q)^2) ∧
      (∑' q, (curvedLinearWeight (1/4) s q)^2) ≤ (8/5:ℝ)^2 := by
  have hpoint (q : ℕ) : (curvedLinearWeight (1/4) s q)^2 ≤
      ((8+2*(q:ℝ))*(256/625:ℝ)^(q+2))^2 :=
    pow_le_pow_left₀
      (curvedLinearWeight_nonneg (1/4) s (by norm_num)
        (le_trans (by norm_num : (0:ℝ)≤625/256) hs) q)
      (quartic_linear_weight_bound s hs q) 2
  obtain ⟨hmajor, hbound⟩ := quartic_linear_square_majorant
  have hi := Summable.of_nonneg_of_le (fun q => sq_nonneg (curvedLinearWeight (1/4) s q))
    hpoint hmajor
  exact ⟨hi, (hi.tsum_le_tsum hpoint hmajor).trans hbound⟩
end EHP
end
section
open Polynomial Complex
namespace EHP
theorem centered_quartic_critical_parameters (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) :
    ∃ s t : ℂ, p.derivative.roots = {s, t, -s - t} ∧
      p.coeff 2 = -2 * (s ^ 2 + s * t + t ^ 2) ∧
      p.coeff 1 = 4 * s * t * (s + t) := by
  classical
  have hc3 : p.coeff 3 = 0 := by simpa only [IsCentered, hd, Nat.reduceSub] using hc
  have hpoly := monic_quartic_expansion p hp hd
  rw [hc3, C_0, zero_mul, add_zero] at hpoly
  have hder : p.derivative = C 4 * X ^ 3 + C (2 * p.coeff 2) * X + C (p.coeff 1) := by
    conv_lhs => rw [hpoly]
    simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X_pow,
      derivative_X, mul_one, add_zero, C_mul]
    norm_num
    ring
  have hdeg : p.derivative.natDegree = 3 := by rw [natDegree_derivative, hd]
  have hcard : p.derivative.roots.card = 3 := by
    rw [← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots, hdeg]
  obtain ⟨s, t, u, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hlc : p.derivative.leadingCoeff = 4 := by
    rw [← coeff_natDegree, hdeg, hder]
    simp
  have hprod := (IsAlgClosed.splits p.derivative).eq_prod_roots
  rw [hroots, hlc] at hprod
  simp at hprod
  have hexp : p.derivative = C 4 * X ^ 3 - C (4 * (s + t + u)) * X ^ 2 +
      C (4 * (s * t + s * u + t * u)) * X - C (4 * s * t * u) := by
    rw [hprod]
    simp only [map_add, map_mul]
    ring
  have he2 := congrArg (fun q : ℂ[X] => q.coeff 2) (hder.symm.trans hexp)
  have he1 := congrArg (fun q : ℂ[X] => q.coeff 1) (hder.symm.trans hexp)
  have he0 := congrArg (fun q : ℂ[X] => q.coeff 0) (hder.symm.trans hexp)
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at he2 he1 he0
  norm_num at he2 he1 he0
  have hu : u = -s - t := by linear_combination he2
  have hA : p.coeff 2 = -2 * (s ^ 2 + s * t + t ^ 2) := by
    rw [hu] at he1
    linear_combination he1 / 2
  have hB : p.coeff 1 = 4 * s * t * (s + t) := by
    rw [hu] at he0
    linear_combination he0
  exact ⟨s, t, by simpa only [hu] using hroots, hA, hB⟩
end EHP
end
section
open Complex
namespace EHP
theorem distance_from_three_value_mean (v₁ v₂ v₃ : ℂ) (δ : ℝ)
    (h12 : ‖v₁ - v₂‖ ≤ 2 * δ) (h13 : ‖v₁ - v₃‖ ≤ 2 * δ) :
    ‖v₁ - (v₁ + v₂ + v₃) / 3‖ ≤ 4 * δ / 3 := by
  have he : v₁ - (v₁ + v₂ + v₃) / 3 = ((v₁ - v₂) + (v₁ - v₃)) / 3 := by ring
  rw [he, norm_div]
  norm_num only [norm_ofNat]
  have H := norm_add_le (v₁ - v₂) (v₁ - v₃)
  linarith
theorem three_value_invariant_bounds (v₁ v₂ v₃ : ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h12 : ‖v₁ - v₂‖ ≤ 2 * δ) (h13 : ‖v₁ - v₃‖ ≤ 2 * δ)
    (h23 : ‖v₂ - v₃‖ ≤ 2 * δ) :
    let m := (v₁ + v₂ + v₃) / 3
    let u₁ := v₁ - m
    let u₂ := v₂ - m
    let u₃ := v₃ - m
    ‖u₁ * u₂ + u₁ * u₃ + u₂ * u₃‖ ≤ 2 * δ ^ 2 ∧
      ‖u₁ * u₂ * u₃‖ ≤ (64 / 27) * δ ^ 3 := by
  dsimp only
  let m := (v₁ + v₂ + v₃) / 3
  have h21 : ‖v₂ - v₁‖ ≤ 2 * δ := by simpa only [norm_sub_rev] using h12
  have h31 : ‖v₃ - v₁‖ ≤ 2 * δ := by simpa only [norm_sub_rev] using h13
  have h32 : ‖v₃ - v₂‖ ≤ 2 * δ := by simpa only [norm_sub_rev] using h23
  have hu1 : ‖v₁ - m‖ ≤ 4 * δ / 3 := distance_from_three_value_mean v₁ v₂ v₃ δ h12 h13
  have hu2 : ‖v₂ - m‖ ≤ 4 * δ / 3 := by
    have H := distance_from_three_value_mean v₂ v₁ v₃ δ h21 h23
    simpa only [m, add_comm v₂ v₁] using H
  have hu3 : ‖v₃ - m‖ ≤ 4 * δ / 3 := by
    have H := distance_from_three_value_mean v₃ v₁ v₂ δ h31 h32
    have he : (v₃ + v₁ + v₂) / 3 = m := by dsimp only [m]; ring
    simpa only [he] using H
  constructor
  · have he : (v₁ - m) * (v₂ - m) + (v₁ - m) * (v₃ - m) + (v₂ - m) * (v₃ - m) =
        -((v₁ - v₂) ^ 2 + (v₁ - v₃) ^ 2 + (v₂ - v₃) ^ 2) / 6 := by dsimp only [m]; ring
    change ‖(v₁ - m) * (v₂ - m) + (v₁ - m) * (v₃ - m) + (v₂ - m) * (v₃ - m)‖ ≤ _
    rw [he, norm_div, norm_neg]
    norm_num only [norm_ofNat]
    have H := (norm_add_le ((v₁ - v₂) ^ 2 + (v₁ - v₃) ^ 2) ((v₂ - v₃) ^ 2)).trans
      (add_le_add (norm_add_le ((v₁ - v₂) ^ 2) ((v₁ - v₃) ^ 2)) (le_refl _))
    simp only [norm_pow] at H
    have H12 := pow_le_pow_left₀ (norm_nonneg _) h12 2
    have H13 := pow_le_pow_left₀ (norm_nonneg _) h13 2
    have H23 := pow_le_pow_left₀ (norm_nonneg _) h23 2
    nlinarith
  · change ‖(v₁ - m) * (v₂ - m) * (v₃ - m)‖ ≤ _
    rw [norm_mul, norm_mul]
    calc
      ‖v₁ - m‖ * ‖v₂ - m‖ * ‖v₃ - m‖ ≤ (4 * δ / 3) * (4 * δ / 3) * (4 * δ / 3) := by
        gcongr
      _ = (64 / 27) * δ ^ 3 := by ring
end EHP
end
section
open Polynomial Complex Metric Set
namespace EHP
theorem quartic_quadratic_coefficient_diameter (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) :
    ‖p.coeff 2‖ ^ 2 ≤ 12 * (Metric.diam (criticalValues p) / 2) := by
  obtain ⟨s, t, hroots, hA, hB⟩ := centered_quartic_critical_parameters p hp hd hc
  have hne : p.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hmem (ζ : ℂ) (hζ : ζ ∈ ({s, t, -s - t} : Multiset ℂ)) :
      p.eval ζ ∈ criticalValues p := by
    refine ⟨ζ, ?_, rfl⟩
    change p.derivative.eval ζ = 0
    exact (mem_roots hne).mp (by simpa only [hroots] using hζ)
  have hs : p.eval s ∈ criticalValues p := hmem s (by simp)
  have ht : p.eval t ∈ criticalValues p := hmem t (by simp)
  have hu : p.eval (-s - t) ∈ criticalValues p := hmem (-s - t) (by simp)
  let δ := Metric.diam (criticalValues p) / 2
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hbound (v w : ℂ) (hv : v ∈ criticalValues p) (hw : w ∈ criticalValues p) :
      ‖v - w‖ ≤ 2 * δ := by
    have H := Metric.dist_le_diam_of_mem
      (criticalValues_finite p (by omega)).isBounded hv hw
    rw [dist_eq_norm] at H
    dsimp only [δ]
    linarith
  obtain ⟨hx, hy⟩ := three_value_invariant_bounds (p.eval s) (p.eval t) (p.eval (-s - t)) δ hδ
    (hbound _ _ hs ht) (hbound _ _ hs hu) (hbound _ _ ht hu)
  apply quartic_coefficient_bound_of_invariants (p.coeff 2) _ _ δ hδ hx hy
  have Hsum := quartic_sum_critical_values p hp hd hc
  rw [hroots] at Hsum
  simp at Hsum
  have hm : (p.eval s + p.eval t + p.eval (-s - t)) / 3 =
      p.coeff 0 - (p.coeff 2) ^ 2 / 6 := by linear_combination Hsum / 3
  have hc3 : p.coeff 3 = 0 := by simpa only [IsCentered, hd, Nat.reduceSub] using hc
  have hpoly := monic_quartic_expansion p hp hd
  rw [hc3, C_0, zero_mul, add_zero] at hpoly
  have heval (z : ℂ) : p.eval z = z ^ 4 + p.coeff 2 * z ^ 2 + p.coeff 1 * z + p.coeff 0 := by
    conv_lhs => rw [hpoly]
    simp
  have H := quartic_critical_invariant_identity s t (p.coeff 2) (p.coeff 1) (p.coeff 0) hA hB
  dsimp only at H
  rw [← heval s, ← heval t, ← heval (-s - t), ← hm] at H
  exact H
end EHP
end
section
open Polynomial Complex Set Metric
namespace EHP
theorem quartic_curvature_coefficient_bound (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) (τ : ℝ) (hτ : 0 ≤ τ)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      p.eval ζ = mobius ((τ : ℂ) * I) (r : ℂ)) :
    max 0 (3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128).im ≤
      3 / 32 + 3 * τ / 8 := by
  have hv (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ 1 ∧ (p.eval ζ).im ≤ τ := by
    obtain ⟨r, hr, he⟩ := hcv ζ hζ
    rw [he]
    exact ⟨(norm_mobius_imaginary_real_le τ r).trans hr,
      mobius_imaginary_real_im_le τ r hτ hr⟩
  have hdiam : diam (criticalValues p) ≤ 2 := by
    apply diam_le_of_forall_dist_le (by norm_num)
    rintro v ⟨ζ, hζ, rfl⟩ w ⟨η, hη, rfl⟩
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [(hv ζ hζ).1, (hv η hη).1])
  have hA := quartic_quadratic_coefficient_diameter p hp hd hc
  have hA' : ‖p.coeff 2‖ ^ 2 ≤ 12 := by linarith
  obtain ⟨s, t, hroots, _hA, _hB⟩ := centered_quartic_critical_parameters p hp hd hc
  have hne : p.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hcrit (ζ : ℂ) (hζ : ζ ∈ ({s, t, -s - t} : Multiset ℂ)) : IsCriticalPoint p ζ :=
    (mem_roots hne).mp (by simpa only [hroots] using hζ)
  have hsum : ((p.derivative.roots.map p.eval).sum).im ≤ 3 * τ := by
    rw [hroots]
    simp
    linarith [(hv s (hcrit s (by simp))).2, (hv t (hcrit t (by simp))).2,
      (hv (-s - t) (hcrit (-s - t) (by simp))).2]
  have hid : 3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128 =
      (p.derivative.roots.map p.eval).sum / 8 + (p.coeff 2) ^ 2 / 128 := by
    rw [quartic_sum_critical_values p hp hd hc]
    ring
  have herr : ((p.coeff 2) ^ 2 / 128).im ≤ (3 / 32 : ℝ) := by
    apply (Complex.im_le_norm _).trans
    rw [norm_div, norm_pow]
    norm_num only [norm_ofNat]
    linarith
  apply max_le (by positivity)
  rw [hid, add_im]
  have hdiv : ((p.derivative.roots.map p.eval).sum / 8).im =
      ((p.derivative.roots.map p.eval).sum).im / 8 := by
    simp [div_im, Complex.normSq_apply]
    <;> ring
  rw [hdiv]
  linarith
end EHP
end
section
open Polynomial Complex Metric Set
open scoped Topology BigOperators
namespace EHP
theorem quartic_curved_tail_bound (p : ℂ[X]) [UBound p.natDegree] [CLSH] (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) (τ : ℝ)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/72)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      p.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ)) :
    curvedTailRelativeChange p τ (5/2) ≤ (29/50:ℝ) := by
  have hn : 2 ≤ p.natDegree := by omega
  letI : NeZero p.natDegree := ⟨by omega⟩
  have hunit (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hcv ζ hζ
    rw [he]
    exact (norm_mobius_imaginary_real_le τ r).trans hr
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp (by omega) hunit
  have hgp (t : ℂ) (ht : t ∈ ball 0 1) :=
    (hg t ht).1
  obtain ⟨H, hH0, hH1, hHa, hH⟩ :=
    exists_exterior_jacobian_square_root p (by omega) g hg0 hga hgp
  have hHp (t : ℂ) (ht : t ∈ ball 0 1) := (hH t ht).1
  obtain ⟨hsl, hsu⟩ := quartic_curved_start_bounds τ hτ hsmall
  obtain ⟨hrow, hT⟩ := quartic_high_pair_rows (curvedRayStart τ (5/2)) hsl
  obtain ⟨hw, hwA⟩ := quartic_linear_square_bound (curvedRayStart τ (5/2)) hsl
  have henergy : mobiusUniversalBound p.natDegree/(2*Real.pi)-1 ≤ (Real.sqrt (7/8:ℝ))^2 := by
    rw [hd, Real.sq_sqrt (by norm_num : (0:ℝ)≤7/8)]
    exact quartic_universal_energy_bound
  have hmain := exterior_curved_tail_bound p hp hn hunit g H hg0 hga hgp hH0 hH1 hHa hHp
    τ (5/2) 3 (Real.sqrt (7/8:ℝ)) (8/5) hτ (by norm_num)
    (lt_of_lt_of_le (by norm_num : (1:ℝ)<625/256) hsl)
    (by linarith) (by norm_num) (Real.sqrt_nonneg _) (by norm_num) henergy
    (by simpa only [hd, Nat.cast_ofNat, show (4:ℝ)⁻¹ = 1/4 by norm_num] using hrow)
    (by simpa only [hd, Nat.cast_ofNat, show (4:ℝ)⁻¹ = 1/4 by norm_num] using hT)
    (by simpa only [hd, Nat.cast_ofNat, show (4:ℝ)⁻¹ = 1/4 by norm_num] using hw)
    (by simpa only [hd, Nat.cast_ofNat, show (4:ℝ)⁻¹ = 1/4 by norm_num] using hwA)
  have hcoef := quartic_exterior_sqrt_coefficient p hp hd hc g H hg0 hga hgp hH0 hHa hHp
  have hcoefbound := quartic_curvature_coefficient_bound p hp hd hc τ hτ.le hcv
  rw [hd, hcoef] at hmain
  norm_num only [Nat.cast_ofNat, show (4:ℝ)⁻¹ = 1/4 by norm_num,
    show (1/4:ℝ)/2 = 1/8 by norm_num, show 1-(1/4:ℝ) = 3/4 by norm_num,
    show 1+(1/4:ℝ) = 5/4 by norm_num] at hmain
  apply hmain.trans
  exact quartic_curved_error_endpoint τ _ _ _ hτ hsmall (le_max_left _ _)
    hcoefbound (realBetaIntegral_pos _ _ (by norm_num) (by norm_num)).le
    quartic_curved_beta_bound
    (le_trans (by norm_num : (0:ℝ)≤625/256) hsl) hsu
end EHP
end

end

open Polynomial Complex Set Metric MeasureTheory Filter in
open scoped ENNReal NNReal Topology in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro hU hC F hF hder hcv τ hτ hs
  haveI : EHP.UBound 4 := ⟨hU⟩
  haveI : EHP.CLSH := ⟨hC⟩
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  have hβ : (τ:ℂ)*I ∈ ball (0:ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    linarith
  have hF' : ∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ EHP.IsCentered (F β) := by
    intro β hb
    obtain ⟨h1, h2, h3⟩ := hF β hb
    exact ⟨h1, h2, by rw [EHP.IsCentered, h2]; exact h3⟩
  have hunit (ζ : ℂ) (hζ : EHP.IsCriticalPoint (F 0) ζ) : ‖(F 0).eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hcv ζ hζ
    simpa only [he, Complex.norm_real, Real.norm_eq_abs] using hr
  have hmoved (ζ : ℂ) (hζ : EHP.IsCriticalPoint (F ((τ:ℂ)*I)) ζ) :
      ∃ r : ℝ, |r| ≤ 1 ∧ (F ((τ:ℂ)*I)).eval ζ = EHP.mobius ((τ:ℂ)*I) (r:ℂ) := by
    obtain ⟨η, hη, he⟩ := EHP.critical_value_of_mobius_flow 4 (by norm_num) F
      (ball (0:ℂ) 1) isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected h0
      (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) (hF' 0 h0).2.2 hder
      (by
        intro β hb η hη
        apply EHP.mobius_denominator_ne_zero (by simpa only [mem_ball, dist_zero_right] using hb)
        exact hunit η ((mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; norm_num))).mp hη))
      ((τ:ℂ)*I) hβ ζ hζ
    obtain ⟨r, hr, her⟩ := hcv η hη
    exact ⟨r, hr, by simpa only [her] using he⟩
  have hunitβ (ζ : ℂ) (hζ : EHP.IsCriticalPoint (F ((τ:ℂ)*I)) ζ) :
      ‖(F ((τ:ℂ)*I)).eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hmoved ζ hζ
    rw [he]
    exact (EHP.norm_mobius_imaginary_real_le τ r).trans hr
  have hdβ := (hF _ hβ).2.1
  haveI : EHP.UBound (F ((τ:ℂ)*I)).natDegree := by rw [hdβ]; infer_instance
  have hc := EHP.quartic_curved_tail_bound (F ((τ:ℂ)*I)) (hF _ hβ).1 hdβ (hF' _ hβ).2.2
    τ hτ hs hmoved
  have hsl : 1 < EHP.curvedRayStart τ (5/2) :=
    lt_of_lt_of_le (by norm_num : (1:ℝ) < 625/256) (EHP.quartic_curved_start_bounds τ hτ hs).1
  have harms := EHP.curved_relative_arm_lengths (F ((τ:ℂ)*I)) (hF _ hβ).1
    (by rw [hdβ]; norm_num) hunitβ τ (5/2) hτ (by norm_num) hsl
  have hstr := EHP.straight_relative_arm_sum (F ((τ:ℂ)*I)) (hF _ hβ).1
    (by rw [hdβ]; norm_num) hunitβ (5/2) (by norm_num)
  unfold EHP.curvedTailRelativeChange at hc
  rw [harms.1, harms.2, hdβ] at hc
  show (μH[1] ((F ((τ:ℂ)*I)).eval ⁻¹'
        (EHP.mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi (5/2:ℝ))))).toReal -
      (μH[1] ((fun z : ℂ => z^4) ⁻¹'
        (EHP.mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi (5/2:ℝ))))).toReal +
    ((μH[1] ((F ((τ:ℂ)*I)).eval ⁻¹'
        ((fun r : ℝ => EHP.mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi (5/2:ℝ)))).toReal -
      (μH[1] ((fun z : ℂ => z^4) ⁻¹'
        ((fun r : ℝ => EHP.mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi (5/2:ℝ)))).toReal) -
    ∫ r in Ioi (5/2:ℝ), EHP.twoRayRelativeDensity (F ((τ:ℂ)*I)) r ≤ 29/50
  linarith only [hc, hstr]
