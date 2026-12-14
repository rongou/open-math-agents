import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H4_R1.H3`:
Signed `Im(h_n)` bound on the moved arc `r / (1 - i τ r)` for degrees `5 ≤ n ≤ 7`,
combining the Gronwall polynomial exterior area theorem, degree-8 Chebyshev target
composition, exact degree 5/6/7 exterior trace identities, and small Laurent remainder bounds.
-/

namespace Erdos114H4R2H3CurvedH3

noncomputable section

open Complex Polynomial Real Metric Set Finset Filter MeasureTheory
open scoped Topology BigOperators ENNReal NNReal ComplexConjugate InnerProductSpace


private def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
private def IsCriticalPoint (p : ℂ[X]) (z : ℂ) : Prop := p.derivative.eval z = 0
private def mobius (β w : ℂ) : ℂ := w / (1 - β * w)

private theorem imaginary_mobius_real_no_pole (τ r : ℝ) :
    (1 : ℂ) - (τ : ℂ) * I * (r : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

private theorem reverse_eval_zero (p : ℂ[X]) (hp : p.Monic) : p.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hp.leadingCoeff]

private theorem reverse_eval_inverse (p : ℂ[X]) (t : ℂ) (ht : t ≠ 0) :
    p.reverse.eval t * t⁻¹ ^ p.natDegree = p.eval t⁻¹ := by
  let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  simpa using p.eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹

private theorem fiber_polynomial_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    p - C w ≠ 0 := by
  intro h
  have hd := congrArg Polynomial.natDegree h
  rw [natDegree_sub_C, natDegree_zero] at hd
  omega








section
-- Use explicit MvPolynomial qualification here because Polynomial is also open.

theorem mvPolynomial_curve_hasDerivAt {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (f : ℂ → σ → ℂ) (f' : σ → ℂ) (z : ℂ)
    (hf : ∀ i, HasDerivAt (fun t => f t i) (f' i) z) :
    HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (MvPolynomial.pderiv i P) * f' i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
      using hasDerivAt_const z a
  | add P Q hP hQ =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (MvPolynomial.pderiv i P) * f' i) z at hP
    change HasDerivAt (fun t => MvPolynomial.eval (f t) Q)
      (∑ i, MvPolynomial.eval (f z) (MvPolynomial.pderiv i Q) * f' i) z at hQ
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hP.add hQ
  | mul_X P j hP =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (MvPolynomial.pderiv i P) * f' i) z at hP
    have hterm (i : σ) : MvPolynomial.eval (f z) (MvPolynomial.pderiv i (P * MvPolynomial.X j)) * f' i =
        MvPolynomial.eval (f z) (MvPolynomial.pderiv i P) * f' i * f z j +
          if i = j then MvPolynomial.eval (f z) P * f' j else 0 := by
      by_cases hij : i = j
      · subst i
        simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X_self, map_one,
          mul_one, ite_true, eq_self]
        ring
      · simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X_of_ne (Ne.symm hij),
          map_zero, mul_zero, add_zero, if_neg hij]
        ring
    have hsum : (∑ i, MvPolynomial.eval (f z) (MvPolynomial.pderiv i (P * MvPolynomial.X j)) * f' i) =
        (∑ i, MvPolynomial.eval (f z) (MvPolynomial.pderiv i P) * f' i) * f z j +
          MvPolynomial.eval (f z) P * f' j := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    simp only [map_mul, MvPolynomial.eval_X, hsum]
    exact hP.mul (hf j)

def bivariateEval (P : MvPolynomial (Fin 2) ℂ) (t y : ℂ) : ℂ :=
  MvPolynomial.eval ![t, y] P

theorem bivariateEval_hasDerivAt (P : MvPolynomial (Fin 2) ℂ)
    (t y : ℂ → ℂ) (t' y' z : ℂ)
    (ht : HasDerivAt t t' z) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun w => bivariateEval P (t w) (y w))
      (bivariateEval (MvPolynomial.pderiv 0 P) (t z) (y z) * t' +
        bivariateEval (MvPolynomial.pderiv 1 P) (t z) (y z) * y') z := by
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






/-- Polynomial divided difference in the second variable, evaluated along
two analytic germs. This representation also covers points where they agree. -/
theorem bivariate_analytic_divided_difference (P : MvPolynomial (Fin 2) ℂ)
    (g h : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0) (h0 : g 0=h 0) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0=bivariateEval (MvPolynomial.pderiv 1 P) 0 (g 0) ∧
      ∀ t, bivariateEval P t (g t)-bivariateEval P t (h t)=(g t-h t)*D t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨fun _=>0,analyticAt_const,by simp [bivariateEval],fun t=>by simp [bivariateEval]⟩
  | add P Q hP hQ =>
    obtain ⟨D,hDa,hD0,hD⟩ := hP
    obtain ⟨E,hEa,hE0,hE⟩ := hQ
    refine ⟨fun t => D t+E t,hDa.add hEa,by simp [hD0,hE0,bivariateEval],?_⟩
    intro t
    have a := hD t
    have b := hE t
    simp only [bivariateEval,map_add] at *
    linear_combination a+b
  | mul_X P i hP =>
    obtain ⟨D,hDa,hD0,hD⟩ := hP
    fin_cases i
    · refine ⟨fun t => D t*t,hDa.mul analyticAt_id,?_,?_⟩
      · simp [bivariateEval,MvPolynomial.pderiv_mul]
      · intro t
        have e := hD t
        simp only [bivariateEval,map_mul,MvPolynomial.eval_X]
        change bivariateEval P t (g t)*t - bivariateEval P t (h t)*t=(g t-h t)*(D t*t)
        linear_combination t*e
    · refine ⟨fun t => D t*g t + bivariateEval P t (h t),
        (hDa.mul hg).add (bivariateEval_analyticAt P id h 0 analyticAt_id hh),?_,?_⟩
      · simp [bivariateEval,hD0,MvPolynomial.pderiv_mul,h0]; ring
      · intro t
        have e := hD t
        simp only [bivariateEval,map_mul,MvPolynomial.eval_X]
        change bivariateEval P t (g t)*g t-bivariateEval P t (h t)*h t =
          (g t-h t)*(D t*g t+bivariateEval P t (h t))
        linear_combination (g t)*e

end








/-- In reciprocal exterior coordinates the equation p(f(w))=w^n is
the nonsingular polynomial equation H(t,y)=1, with t=1/w and y=t*f(w). -/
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








theorem continuousAt_eventuallyEq_of_punctured (f g : ℂ → ℂ)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  have h0 : f 0 = g 0 := tendsto_nhds_unique
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)
  change ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = g t at he
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he] with t ht
  by_cases ht0 : t = 0
  · simpa only [ht0] using h0
  · exact ht (by simpa using ht0)

theorem iteratedDeriv_power_mul_zero (n m : ℕ) (hnm : n < m)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun t : ℂ => t ^ m * f t) 0 = 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.contDiffAt]
  apply Finset.sum_eq_zero
  intro i hi
  have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
  simp only [iteratedDeriv_fun_pow_zero, if_neg him, Nat.cast_zero, mul_zero, zero_mul]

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

theorem coefficient_of_analytic_power_remainder
    (n m : ℕ) (hnm : n < m) (f g R : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) (hR : AnalyticAt ℂ R 0)
    (he : f =ᶠ[𝓝 (0 : ℂ)] (fun t => g t + t ^ m * R t)) :
    iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
  have hRa : AnalyticAt ℂ (fun t : ℂ => t ^ m * R t) 0 :=
    (analyticAt_id.pow m).mul hR
  rw [he.iteratedDeriv_eq n, iteratedDeriv_fun_add hg.contDiffAt hRa.contDiffAt,
    iteratedDeriv_power_mul_zero n m hnm R hR, add_zero]








/-- Formal coefficients obtained from the actual analytic derivatives
at zero. Algebraic operations below require analyticity where needed. -/
def analyticTaylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

@[simp] theorem analyticTaylorSeries_coeff (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (analyticTaylorSeries f) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
  PowerSeries.coeff_mk n _

@[simp] theorem analyticTaylorSeries_coeff_zero (f : ℂ → ℂ) :
    PowerSeries.coeff 0 (analyticTaylorSeries f) = f 0 := by simp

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








theorem polar_symm_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r,θ)=circleMap 0 r θ := by
  apply Complex.ext <;> simp [Complex.polarCoord_symm_apply,circleMap_zero_re,circleMap_zero_im,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]

theorem integrable_polar_transform (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f) :
    IntegrableOn (fun x : ℝ × ℝ => x.1*f (Complex.polarCoord.symm x))
      (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
  have hpolar : Measurable (fun x : ℝ × ℝ => Complex.polarCoord.symm x) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  refine ⟨(measurable_fst.mul (hm.comp hpolar)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he := Complex.lintegral_comp_polarCoord_symm (fun z => ENNReal.ofReal ‖f z‖)
  have hnorm :
      (∫⁻ x : ℝ × ℝ in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ‖x.1*f (Complex.polarCoord.symm x)‖)=
      ∫⁻ z : ℂ, ENNReal.ofReal ‖f z‖ := by
    rw [← he,polarCoord_target]
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro x hx
    change ENNReal.ofReal |x.1*f (Complex.polarCoord.symm x)| =
      ENNReal.ofReal x.1 * ENNReal.ofReal |f (Complex.polarCoord.symm x)|
    rw [abs_mul,abs_of_pos hx.1,ENNReal.ofReal_mul hx.1.le]
  rw [hnorm]
  exact (hasFiniteIntegral_iff_norm f).mp hi.hasFiniteIntegral

theorem integral_polar_angle_eq_circleAverage (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, f (Complex.polarCoord.symm (r,θ))) =
      2*Real.pi*circleAverage f 0 r := by
  simp_rw [polar_symm_circleMap]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have he := ((periodic_circleMap 0 r).comp f).intervalIntegral_add_eq (-Real.pi) 0
  have hπ : -Real.pi+2*Real.pi=Real.pi := by ring
  simp only [hπ,zero_add,Function.comp_def] at he
  rw [he,circleAverage,smul_eq_mul]
  field_simp

theorem integral_complex_circleAverage (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f) :
    (∫ z : ℂ, f z) = ∫ r in Ioi (0:ℝ), 2*Real.pi*r*circleAverage f 0 r := by
  have ht := integrable_polar_transform f hm hi
  rw [← Complex.integral_comp_polarCoord_symm f,polarCoord_target]
  simp only [smul_eq_mul]
  have ht' : IntegrableOn (fun x : ℝ × ℝ => x.1*f (Complex.polarCoord.symm x))
      (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using ht
  have hprod := setIntegral_prod _ ht'
  simp only [← Measure.volume_eq_prod] at hprod
  rw [hprod]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change (∫ θ in Ioo (-Real.pi) Real.pi, r*f (Complex.polarCoord.symm (r,θ))) = _
  rw [integral_const_mul,integral_polar_angle_eq_circleAverage]
  ring








theorem circleAverage_norm_indicator (f : ℂ → ℝ) (S : Set ℝ) (r : ℝ) (hr : 0 ≤ r) :
    circleAverage ((fun z : ℂ => ‖z‖) ⁻¹' S |>.indicator f) 0 r =
      S.indicator (fun t => circleAverage f 0 t) r := by
  classical
  by_cases hrs : r ∈ S
  · rw [Set.indicator_of_mem hrs]
    apply circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_nonneg hr] using hz
    exact Set.indicator_of_mem (show z ∈ (fun z : ℂ => ‖z‖) ⁻¹' S by simpa [hn]) f
  · rw [Set.indicator_of_notMem hrs]
    calc
      _ = circleAverage (fun _ : ℂ => (0:ℝ)) 0 r := by
        apply circleAverage_congr_sphere
        intro z hz
        have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_nonneg hr] using hz
        exact Set.indicator_of_notMem (show z ∉ (fun z : ℂ => ‖z‖) ⁻¹' S by simpa [hn]) f
      _ = 0 := circleAverage_const 0 0 r

theorem integral_annulus_circleAverage (f : ℂ → ℝ) (hm : Measurable f)
    (a b : ℝ) (ha : 0 ≤ a)
    (hi : IntegrableOn f ((fun z : ℂ => ‖z‖) ⁻¹' Ioo a b)) :
    (∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b, f z)=
      ∫ r in Ioo a b, 2*Real.pi*r*circleAverage f 0 r := by
  classical
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  have hS : MeasurableSet S := measurableSet_Ioo.preimage (by fun_prop)
  have hind := integral_complex_circleAverage (S.indicator f)
    (hm.indicator hS) (hi.integrable_indicator hS)
  rw [integral_indicator hS] at hind
  rw [hind]
  have he : (∫ r in Ioi (0:ℝ), 2*Real.pi*r*circleAverage (S.indicator f) 0 r)=
      ∫ r in Ioi (0:ℝ), (Ioo a b).indicator
        (fun r => 2*Real.pi*r*circleAverage f 0 r) r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [show circleAverage (S.indicator f) 0 r=
      (Ioo a b).indicator (fun t => circleAverage f 0 t) r from
        circleAverage_norm_indicator f (Ioo a b) r hr.le]
    by_cases hab : r ∈ Ioo a b <;> simp [Set.indicator,hab]
  rw [he,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
  have hsub : Ioo a b ⊆ Ioi (0:ℝ) := by intro r hr; exact ha.trans_lt hr.1
  rw [Set.inter_eq_left.mpr hsub]








/-- Fourier coefficients on a geometric circle, with normalized angular
measure. The index is initially integral; holomorphy removes the negative
indices in the later coefficient formula. -/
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

theorem circleFourierCoeff_zero (f : ℂ → ℂ) (r : ℝ) :
    circleFourierCoeff f r 0 = Real.circleAverage f 0 r := by
  rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
  simp only [neg_zero, fourier_zero, one_smul, sub_zero, one_div]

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
      simpa only [fourier_coe_apply, sub_zero] using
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
      simpa only [fourier_coe_apply, sub_zero] using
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

/-- Parseval for an analytic function, with the actual Taylor
coefficients at zero and the correct powers of the circle radius. -/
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








theorem complex_real_derivative_det (d : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det = ‖d‖^2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

theorem lintegral_complex_image (s : Set ℂ) (hs : MeasurableSet s)
    (f d : ℂ → ℂ) (hd : ∀ z ∈ s, HasDerivAt f (d z) z)
    (hinj : InjOn f s) (g : ℂ → ℝ≥0∞) :
    (∫⁻ z in f '' s, g z) = ∫⁻ z in s, ENNReal.ofReal (‖d z‖^2) * g (f z) := by
  have hr (z : ℂ) (hz : z ∈ s) : HasFDerivWithinAt f
      ((ContinuousLinearMap.toSpanSingleton ℂ (d z)).restrictScalars ℝ) s z :=
    ((hd z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hr hinj g
  simpa only [complex_real_derivative_det, abs_sq] using h

theorem lintegral_complex_rectangle (S T : Set ℝ) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in {z : ℂ | z.re ∈ S ∧ z.im ∈ T}, g z) =
      ∫⁻ x in S, ∫⁻ y in T, g ((x : ℂ) + (y : ℂ)*Complex.I) := by
  let e := Complex.measurableEquivRealProd.symm
  have he (v : ℝ × ℝ) : e v = (v.1 : ℂ) + (v.2 : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [e, Complex.measurableEquivRealProd_symm_apply]
  have hp := Complex.volume_preserving_equiv_real_prod.symm
    Complex.measurableEquivRealProd
  have hset : MeasurableSet {z : ℂ | z.re ∈ S ∧ z.im ∈ T} :=
    (hS.preimage Complex.measurable_re).inter (hT.preimage Complex.measurable_im)
  rw [← lintegral_indicator hset]
  rw [← hp.lintegral_comp (hg.indicator hset)]
  change (∫⁻ v : ℝ × ℝ, ({z : ℂ | z.re ∈ S ∧ z.im ∈ T}.indicator g) (e v)) = _
  have hi (v : ℝ × ℝ) :
      ({z : ℂ | z.re ∈ S ∧ z.im ∈ T}.indicator g) (e v) =
        (S ×ˢ T).indicator (fun v : ℝ × ℝ => g (e v)) v := by
    classical
    by_cases hx : v.1 ∈ S <;> by_cases hy : v.2 ∈ T <;>
      simp [Set.indicator, he, hx, hy]
  simp_rw [hi]
  rw [lintegral_indicator (hS.prod hT), Measure.volume_eq_prod,
    ← Measure.prod_restrict S T]
  have hm : Measurable (fun v : ℝ × ℝ => g (e v)) := hg.comp e.measurable
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [he]








def radialShell (T δ : ℝ) : Set ℂ := {z | |‖z‖-T|≤δ}

theorem radialShell_eq (T δ : ℝ) :
    radialShell T δ=closedBall (0:ℂ) (T+δ) \ ball (0:ℂ) (T-δ) := by
  ext z
  simp only [radialShell,Set.mem_setOf_eq,Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem measurableSet_radialShell (T δ : ℝ) : MeasurableSet (radialShell T δ) := by
  rw [radialShell_eq]
  exact measurableSet_closedBall.diff measurableSet_ball

theorem radialShell_measure_lt_top (T δ : ℝ) : volume (radialShell T δ)<⊤ := by
  rw [radialShell_eq]
  exact (measure_mono sdiff_subset).trans_lt
    (isCompact_closedBall (0:ℂ) (T+δ)).measure_lt_top

theorem radialShell_real_volume (T δ : ℝ) (hδ : 0≤δ) (hδT : δ≤ T) :
    (volume (radialShell T δ)).toReal=4*Real.pi*T*δ := by
  have hsub : ball (0:ℂ) (T-δ)⊆closedBall (0:ℂ) (T+δ) :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  have hfinite : volume (closedBall (0:ℂ) (T+δ))<⊤ :=
    (isCompact_closedBall (0:ℂ) (T+δ)).measure_lt_top
  rw [radialShell_eq,measure_sdiff hsub measurableSet_ball.nullMeasurableSet
      ((measure_mono hsub).trans_lt hfinite).ne,
    ENNReal.toReal_sub_of_le (measure_mono hsub) hfinite.ne,
    Complex.volume_closedBall,Complex.volume_ball]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,NNReal.coe_real_pi,
    ENNReal.toReal_ofReal (by linarith : 0≤ T+δ),ENNReal.toReal_ofReal (by linarith : 0≤ T-δ)]
  ring

theorem setIntegral_difference_bound_shell (f : ℂ → ℝ) (S V W : Set ℂ)
    (hS : MeasurableSet S) (hV : MeasurableSet V) (hW : MeasurableSet W)
    (hWf : volume W<⊤) (hiS : IntegrableOn f S) (hiV : IntegrableOn f V)
    (hsub : ∀ z, ¬ (z ∈ S ↔ z ∈ V) → z ∈ W)
    (K : ℝ) (hK : 0≤ K) (hb : ∀ z ∈ W, |f z|≤ K) :
    |(∫ z in S, f z)-(∫ z in V, f z)|≤ K*(volume W).toReal := by
  classical
  let g : ℂ → ℝ := fun z => S.indicator f z-V.indicator f z
  have hs : Integrable (S.indicator f) volume := hiS.integrable_indicator hS
  have hv : Integrable (V.indicator f) volume := hiV.integrable_indicator hV
  have he : (∫ z, g z)=(∫ z in S, f z)-(∫ z in V, f z) := by
    change (∫ z, S.indicator f z-V.indicator f z)=_
    rw [integral_sub hs hv,
      integral_indicator hS,integral_indicator hV]
  have hsupport : (∫ z, g z)=∫ z in W, g z := by
    rw [← integral_indicator hW]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z∈W
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have hiff : z∈S ↔ z∈V := by
        by_contra hh
        exact hz (hsub z hh)
      simp only [g,indicator_apply,hiff,sub_self]
  rw [← he,hsupport,← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hWf
  intro z hz
  by_cases hs : z∈S <;> by_cases hv : z∈V <;>
    simp only [g,indicator_apply,hs,hv,if_true,if_false,sub_self,sub_zero,zero_sub,norm_neg,
      norm_zero,Real.norm_eq_abs]
  · exact hK
  · exact hb z hz
  · exact hb z hz
  · exact hK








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

theorem mobius_real_im_eq (β : ℂ) (r : ℝ) :
    (mobius β (r : ℂ)).im = β.im * ‖mobius β (r : ℂ)‖ ^ 2 := by
  simp only [mobius, Complex.sq_norm, normSq_div, normSq_ofReal, div_im,
    ofReal_re, ofReal_im, sub_im, one_im, mul_im]
  ring

/-- For a nonreal parameter, the whole moved real line lies on the
circle of radius `1 / (2 * |β.im|)`. The missing point at infinity does
not need to be added for the upper length estimate. -/
theorem mobius_real_mem_circle (β : ℂ) (hβ : β.im ≠ 0) (r : ℝ) :
    mobius β (r : ℂ) ∈ Metric.sphere ((1 / (2 * β.im) : ℝ) * I)
      (1 / (2 * |β.im|)) := by
  let u := mobius β (r : ℂ)
  have hi : u.im = β.im * (u.re ^ 2 + u.im ^ 2) := by
    have H := mobius_real_im_eq β r
    rw [Complex.sq_norm] at H
    simpa only [Complex.normSq_apply, pow_two] using H
  rw [Metric.mem_sphere, dist_eq_norm]
  change ‖u - ((1 / (2 * β.im) : ℝ) : ℂ) * I‖ = 1 / (2 * |β.im|)
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, zero_add, add_zero]
  rw [div_pow, mul_pow, sq_abs]
  field_simp [hβ]
  linear_combination -4 * β.im * hi


theorem implicit_root_hasDerivAt (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ)
    (b z : ℂ) (hg : AnalyticAt ℂ g z)
    (heq : ∀ᶠ t in 𝓝 z, bivariateEval P t (g t) = b)
    (hne : bivariateEval (MvPolynomial.pderiv 1 P) z (g z) ≠ 0) :
    HasDerivAt g (-bivariateEval (MvPolynomial.pderiv 0 P) z (g z) *
      (bivariateEval (MvPolynomial.pderiv 1 P) z (g z))⁻¹) z := by
  have hd := bivariateEval_hasDerivAt P (fun t => t) g 1 (deriv g z) z
    (hasDerivAt_id z) hg.differentiableAt.hasDerivAt
  have hz := (hasDerivAt_const z b).congr_of_eventuallyEq heq
  have H := hd.unique hz
  simp only [mul_one] at H
  have hder : deriv g z = -bivariateEval (MvPolynomial.pderiv 0 P) z (g z) *
      (bivariateEval (MvPolynomial.pderiv 1 P) z (g z))⁻¹ := by
    apply (mul_right_cancel₀ hne)
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    linear_combination H
  rw [← hder]
  exact hg.differentiableAt.hasDerivAt



def affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) : ℂ[X] :=
  C (a ^ p.natDegree)⁻¹ * p.comp (C a * X + C b)

theorem affineNormalizedPolynomial_natDegree (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    (affineNormalizedPolynomial p a b).natDegree = p.natDegree := by
  simp [affineNormalizedPolynomial, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ ha)),
    natDegree_comp, natDegree_C_mul_X a ha]

theorem affineNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
    (a b : ℂ) (ha : a ≠ 0) : (affineNormalizedPolynomial p a b).Monic := by
  have hl : (C a * X + C b : ℂ[X]).leadingCoeff = a := by
    rw [add_comm, leadingCoeff_add_of_degree_lt
      (degree_C_le.trans_lt (by rw [degree_C_mul_X ha]; norm_num)), leadingCoeff_C_mul_X]
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_comp (by simp [natDegree_C_mul_X a ha]), hp.leadingCoeff, hl,
    one_mul, inv_mul_cancel₀ (pow_ne_zero _ ha)]

theorem affineNormalizedPolynomial_eval (p : ℂ[X]) (a b z : ℂ) :
    (affineNormalizedPolynomial p a b).eval z =
      (a ^ p.natDegree)⁻¹ * p.eval (a * z + b) := by
  simp [affineNormalizedPolynomial, eval_comp]

theorem affineNormalizedPolynomial_derivative_eval (p : ℂ[X]) (a b z : ℂ) :
    (affineNormalizedPolynomial p a b).derivative.eval z =
      (a ^ p.natDegree)⁻¹ * a * p.derivative.eval (a * z + b) := by
  simp [affineNormalizedPolynomial, derivative_comp, eval_comp]
  ring

theorem affineNormalizedPolynomial_critical (p : ℂ[X]) (a b z : ℂ) (ha : a ≠ 0) :
    IsCriticalPoint (affineNormalizedPolynomial p a b) z ↔
      IsCriticalPoint p (a * z + b) := by
  simp only [IsCriticalPoint, affineNormalizedPolynomial_derivative_eval, mul_eq_zero,
    inv_eq_zero, pow_ne_zero _ ha, ha, false_or]



theorem affineNormalizedPolynomial_centered_zero (p : ℂ[X]) (hc : IsCentered p)
    (a : ℂ) (ha : a≠0) : IsCentered (affineNormalizedPolynomial p a 0) := by
  unfold IsCentered at hc ⊢
  rw [affineNormalizedPolynomial_natDegree p a 0 ha]
  simp only [affineNormalizedPolynomial, map_zero, add_zero, coeff_C_mul,
    comp_C_mul_X_coeff, hc, zero_mul, mul_zero]




section GlobalBranchSection
noncomputable def Hpoly (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * u ^ (n - k) * v ^ k

noncomputable def Hpoly_u (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * ((n - k : ℕ) : ℂ) * u ^ (n - k - 1) * v ^ k

noncomputable def Hpoly_v (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * u ^ (n - k) * ((k : ℂ) * v ^ (k - 1))

lemma Hpoly_zero {n : ℕ} {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n) (v : ℂ) :
    Hpoly n G 0 v = v ^ n := by
  unfold Hpoly
  rw [Finset.sum_eq_single n]
  · have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  · intro k hk hne
    have hlt : k < n := by
      have := Finset.mem_range.mp hk
      omega
    have hpos : 0 < n - k := by omega
    rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma Hpoly_v_zero {n : ℕ} {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n) (v : ℂ) :
    Hpoly_v n G 0 v = (n : ℂ) * v ^ (n - 1) := by
  unfold Hpoly_v
  rw [Finset.sum_eq_single n]
  · have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  · intro k hk hne
    have hlt : k < n := by
      have := Finset.mem_range.mp hk
      omega
    have hpos : 0 < n - k := by omega
    rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma Hpoly_eq_mul_eval {n : ℕ} {G : ℂ[X]} (hGd : G.natDegree = n)
    {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Hpoly n G u v = u ^ n * G.eval (v / u) := by
  unfold Hpoly
  rw [Polynomial.eval_eq_sum_range' (by omega : G.natDegree < n + 1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [div_pow]
  have hpow : u ^ n = u ^ (n - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hle]
  have huk : u ^ k ≠ 0 := pow_ne_zero k hu
  rw [hpow]
  field_simp [huk]

lemma eval_derivative_eq_sum {n : ℕ} {G : ℂ[X]} (hGd : G.natDegree = n) (x : ℂ) :
    G.derivative.eval x = ∑ k ∈ Finset.range (n + 1), G.coeff k * ((k : ℂ) * x ^ (k - 1)) := by
  have h1 : HasDerivAt (fun z : ℂ => G.eval z) (G.derivative.eval x) x := G.hasDerivAt x
  have h2 : HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.range (n + 1), G.coeff k * z ^ k)
      (∑ k ∈ Finset.range (n + 1), G.coeff k * ((k : ℂ) * x ^ (k - 1))) x :=
    HasDerivAt.fun_sum (u := Finset.range (n + 1))
      (A := fun k z => G.coeff k * z ^ k)
      (A' := fun k => G.coeff k * ((k : ℂ) * x ^ (k - 1)))
      (fun k _ => (hasDerivAt_pow k x).const_mul (G.coeff k))
  have heq : (fun z : ℂ => G.eval z) = (fun z : ℂ => ∑ k ∈ Finset.range (n + 1), G.coeff k * z ^ k) := by
    ext z
    exact Polynomial.eval_eq_sum_range' (by omega : G.natDegree < n + 1) z
  rw [heq] at h1
  exact h1.unique h2

lemma Hpoly_v_eq_mul_deriv {n : ℕ} (hn : 1 ≤ n) {G : ℂ[X]} (hGd : G.natDegree = n)
    {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Hpoly_v n G u v = u ^ (n - 1) * G.derivative.eval (v / u) := by
  unfold Hpoly_v
  rw [eval_derivative_eq_sum hGd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · rw [div_pow]
    have hpow : u ^ (n - 1) = u ^ (n - k) * u ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have huk : u ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hu
    rw [hpow]
    field_simp [huk]

lemma Hpoly_v_ne_zero_of_eq_one {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {u v : ℂ} (hu : u ∈ ball (0 : ℂ) 1) (hH : Hpoly n G u v = 1) :
    Hpoly_v n G u v ≠ 0 := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [Hpoly_zero hGm hGd] at hH
    rw [Hpoly_v_zero hGm hGd]
    have hv0 : v ≠ 0 := by
      intro hv
      rw [hv, zero_pow (by omega)] at hH
      exact zero_ne_one hH
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hv0)
  · rw [Hpoly_eq_mul_eval hGd hu0] at hH
    rw [Hpoly_v_eq_mul_deriv (by omega) hGd hu0]
    refine mul_ne_zero (pow_ne_zero _ hu0) ?_
    intro hroot
    have hle : ‖G.eval (v / u)‖ ≤ 1 := hGcrit (v / u) hroot
    have hu_lt : ‖u‖ < 1 := by simpa [mem_ball_zero_iff] using hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hnorm := congr_arg norm hH
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hpow_lt : ‖u‖ ^ n < 1 := pow_lt_one₀ hu_pos.le hu_lt (by omega)
    have hprod_lt : ‖u‖ ^ n * ‖G.eval (v / u)‖ < 1 := by
      calc ‖u‖ ^ n * ‖G.eval (v / u)‖ ≤ ‖u‖ ^ n * 1 :=
            mul_le_mul_of_nonneg_left hle (pow_nonneg hu_pos.le n)
        _ = ‖u‖ ^ n := mul_one _
        _ < 1 := hpow_lt
    linarith

lemma hasStrictFDerivAt_Hpoly (n : ℕ) (G : ℂ[X]) (u₀ v₀ : ℂ) :
    HasStrictFDerivAt (fun p : ℂ × ℂ => Hpoly n G p.1 p.2)
      (Hpoly_u n G u₀ v₀ • ContinuousLinearMap.fst ℂ ℂ ℂ +
        Hpoly_v n G u₀ v₀ • ContinuousLinearMap.snd ℂ ℂ ℂ) (u₀, v₀) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasStrictFDerivAt (fun p : ℂ × ℂ => G.coeff k * p.1 ^ (n - k) * p.2 ^ k)
        ((G.coeff k * ((n - k : ℕ) : ℂ) * u₀ ^ (n - k - 1) * v₀ ^ k) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          (G.coeff k * u₀ ^ (n - k) * ((k : ℂ) * v₀ ^ (k - 1))) •
            ContinuousLinearMap.snd ℂ ℂ ℂ) (u₀, v₀) := by
    intro k _
    have h1 := (hasStrictDerivAt_pow (n - k) u₀).comp_hasStrictFDerivAt (u₀, v₀)
      (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀)))
    have h2 := (hasStrictDerivAt_pow k v₀).comp_hasStrictFDerivAt (u₀, v₀)
      (hasStrictFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀)))
    have h1c := h1.const_mul (G.coeff k)
    have hmul := h1c.mul h2
    refine hmul.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  have hsum := HasStrictFDerivAt.fun_sum hterm
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  simp only [FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Hpoly_u, Hpoly_v,
    Finset.sum_add_distrib, Finset.sum_mul]

/-- Invertible lower-triangular linear map (du, dv) ↦ (du, a * du + b * dv) when b ≠ 0. -/
noncomputable def lowerTriCLE (a b : ℂ) (hb : b ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun p := (p.1, a * p.1 + b * p.2)
  invFun p := (p.1, b⁻¹ * (p.2 - a * p.1))
  map_add' p q := by
    ext
    · simp
    · simp; ring
  map_smul' c p := by
    ext
    · simp
    · simp; ring
  left_inv p := by
    ext
    · rfl
    · dsimp; field_simp [hb]; ring
  right_inv p := by
    ext
    · rfl
    · dsimp; field_simp [hb]; ring
  continuous_toFun :=
    continuous_fst.prodMk ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_const.mul (continuous_snd.sub (continuous_const.mul continuous_fst)))

/-- Invertible scalar multiplication CLE on ℂ. -/
noncomputable def mulCLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℂ] ℂ where
  toFun z := c * z
  invFun z := c⁻¹ * z
  map_add' x y := mul_add c x y
  map_smul' a x := by simp [smul_eq_mul]; ring
  left_inv z := by dsimp; field_simp [hc]
  right_inv z := by dsimp; field_simp [hc]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

lemma hasStrictFDerivAt_Phi (n : ℕ) (G : ℂ[X]) (u₀ v₀ : ℂ) (hb : Hpoly_v n G u₀ v₀ ≠ 0) :
    HasStrictFDerivAt (fun p : ℂ × ℂ => (p.1, Hpoly n G p.1 p.2))
      ((lowerTriCLE (Hpoly_u n G u₀ v₀) (Hpoly_v n G u₀ v₀) hb : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)))
      (u₀, v₀) := by
  have h := (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀))).prodMk
    (hasStrictFDerivAt_Hpoly n G u₀ v₀)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  ext <;> simp [lowerTriCLE]

/-- Local implicit function theorem for H(u, v) = 1 at any (u₀, v₀) with u₀ ∈ ball 0 1. -/
lemma exists_local_implicit {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {u₀ v₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1) (hH₀ : Hpoly n G u₀ v₀ = 1) :
    ∃ (δ ε : ℝ) (ψ : ℂ → ℂ),
      0 < δ ∧ 0 < ε ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
      ψ u₀ = v₀ ∧
      DifferentiableOn ℂ ψ (ball u₀ δ) ∧
      (∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1) ∧
      (∀ u ∈ ball u₀ δ, ∀ v ∈ ball v₀ ε, Hpoly n G u v = 1 → v = ψ u) := by
  have hb : Hpoly_v n G u₀ v₀ ≠ 0 := Hpoly_v_ne_zero_of_eq_one hn hGm hGd hGcrit hu₀ hH₀
  let Φ : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, Hpoly n G p.1 p.2)
  have hΦ := hasStrictFDerivAt_Phi n G u₀ v₀ hb
  let e := hΦ.toOpenPartialHomeomorph Φ
  have hsrc : (u₀, v₀) ∈ e.source := hΦ.mem_toOpenPartialHomeomorph_source
  have htgt : (u₀, (1 : ℂ)) ∈ e.target := by
    have h1 : Φ (u₀, v₀) = (u₀, 1) := Prod.ext rfl hH₀
    rw [← h1]
    exact e.map_source hsrc
  have hsrc_open : IsOpen e.source := e.open_source
  rw [Metric.isOpen_iff] at hsrc_open
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hsrc_open (u₀, v₀) hsrc
  have htgt_open : IsOpen e.target := e.open_target
  rw [Metric.isOpen_iff] at htgt_open
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := htgt_open (u₀, (1 : ℂ)) htgt
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.isOpen_iff.mp isOpen_ball u₀ hu₀
  let δ := min (min r₁ r₂) r₃
  have hδ_pos : 0 < δ := lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos
  have hδ_sub : ball u₀ δ ⊆ ball (0 : ℂ) 1 :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr₃_sub
  let ψ : ℂ → ℂ := fun u => (e.symm (u, (1 : ℂ))).2
  have hmem_tgt : ∀ u ∈ ball u₀ δ, (u, (1 : ℂ)) ∈ e.target := by
    intro u hu
    apply hr₂_sub
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    have h1 : dist u u₀ < δ := Metric.mem_ball.mp hu
    exact max_lt (lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_right _ _))) hr₂_pos
  have hsymm_eq : ∀ u ∈ ball u₀ δ, e.symm (u, (1 : ℂ)) = (u, ψ u) := by
    intro u hu
    have hri : Φ (e.symm (u, (1 : ℂ))) = (u, (1 : ℂ)) := e.right_inv (hmem_tgt u hu)
    have hfst : (e.symm (u, (1 : ℂ))).1 = u := congr_arg Prod.fst hri
    exact Prod.ext hfst rfl
  have hH_eq : ∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1 := by
    intro u hu
    have hri : Φ (e.symm (u, (1 : ℂ))) = (u, (1 : ℂ)) := e.right_inv (hmem_tgt u hu)
    rw [hsymm_eq u hu] at hri
    exact congr_arg Prod.snd hri
  have hψ₀ : ψ u₀ = v₀ := by
    have h1 : e.symm (u₀, (1 : ℂ)) = (u₀, v₀) := by
      have h2 : Φ (u₀, v₀) = (u₀, 1) := Prod.ext rfl hH₀
      rw [← h2]
      exact e.left_inv hsrc
    exact congr_arg Prod.snd h1
  have hdiff : DifferentiableOn ℂ ψ (ball u₀ δ) := by
    intro u hu
    have hbu : u ∈ ball (0 : ℂ) 1 := hδ_sub hu
    have hbu_H : Hpoly n G u (ψ u) = 1 := hH_eq u hu
    have hbu_v : Hpoly_v n G u (ψ u) ≠ 0 := Hpoly_v_ne_zero_of_eq_one hn hGm hGd hGcrit hbu hbu_H
    have hΦu := hasStrictFDerivAt_Phi n G u (ψ u) hbu_v
    have hinv_fderiv : HasFDerivAt e.symm
        ((lowerTriCLE (Hpoly_u n G u (ψ u)) (Hpoly_v n G u (ψ u)) hbu_v).symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
        (u, (1 : ℂ)) := by
      have hcont : ContinuousAt e.symm (u, (1 : ℂ)) :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hmem_tgt u hu))
      have hleft : ∀ᶠ y in nhds (u, (1 : ℂ)), Φ (e.symm y) = y := by
        filter_upwards [e.open_target.mem_nhds (hmem_tgt u hu)] with y hy
        exact e.right_inv hy
      have hΦu' : HasFDerivAt Φ
          ((lowerTriCLE (Hpoly_u n G u (ψ u)) (Hpoly_v n G u (ψ u)) hbu_v : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)))
          (e.symm (u, (1 : ℂ))) := by
        rw [hsymm_eq u hu]
        exact hΦu.hasFDerivAt
      exact hΦu'.of_local_left_inverse hcont hleft
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => (e.symm (w, (1 : ℂ))).2) u := by
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (w, (1 : ℂ))) u :=
        differentiableAt_id.prodMk (differentiableAt_const (1 : ℂ))
      have h2 : DifferentiableAt ℂ e.symm (u, (1 : ℂ)) := hinv_fderiv.differentiableAt
      exact (differentiableAt_snd (𝕜 := ℂ)).comp u (h2.comp u h1)
    exact hcomp.differentiableWithinAt
  have huniq : ∀ u ∈ ball u₀ δ, ∀ v ∈ ball v₀ r₁, Hpoly n G u v = 1 → v = ψ u := by
    intro u hu v hv hHuv
    have huv_src : (u, v) ∈ e.source := by
      apply hr₁_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt
        (lt_of_lt_of_le (Metric.mem_ball.mp hu) (le_trans (min_le_left _ _) (min_le_left _ _)))
        (Metric.mem_ball.mp hv)
    have h1 : e.symm (u, (1 : ℂ)) = (u, v) := by
      have h2 : Φ (u, v) = (u, 1) := Prod.ext rfl hHuv
      rw [← h2]
      exact e.left_inv huv_src
    exact (congr_arg Prod.snd h1).symm
  exact ⟨δ, r₁, ψ, hδ_pos, hr₁_pos, hδ_sub, hψ₀, hdiff, hH_eq, huniq⟩

/-- Uniqueness of continuous solutions of H(u, φ u) = 1 on any connected open subset of ball 0 1. -/
lemma eqOn_of_Hpoly_eq_one {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_sub : U ⊆ ball (0 : ℂ) 1)
    {φ₁ φ₂ : ℂ → ℂ} (hφ₁_cont : ContinuousOn φ₁ U) (hφ₂_cont : ContinuousOn φ₂ U)
    (hφ₁_H : ∀ u ∈ U, Hpoly n G u (φ₁ u) = 1)
    (hφ₂_H : ∀ u ∈ U, Hpoly n G u (φ₂ u) = 1)
    {u₀ : ℂ} (hu₀ : u₀ ∈ U) (heq₀ : φ₁ u₀ = φ₂ u₀) :
    EqOn φ₁ φ₂ U := by
  let A : Set ℂ := {u ∈ U | φ₁ u = φ₂ u}
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨huU, hueq⟩ := hu
    obtain ⟨δ, ε, ψ, hδ, hε, _, _, _, _, huniq⟩ :=
      exists_local_implicit hn hGm hGd hGcrit (hU_sub huU) (hφ₁_H u huU)
    have h1 : ContinuousAt φ₁ u := hφ₁_cont.continuousAt (hU_open.mem_nhds huU)
    have h2 : ContinuousAt φ₂ u := hφ₂_cont.continuousAt (hU_open.mem_nhds huU)
    have hmem1 : ∀ᶠ w in nhds u, φ₁ w ∈ ball (φ₁ u) ε :=
      h1.eventually (Metric.ball_mem_nhds _ hε)
    have hmem2 : ∀ᶠ w in nhds u, φ₂ w ∈ ball (φ₁ u) ε := by
      rw [hueq]
      exact h2.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hU_open.mem_nhds huU, Metric.ball_mem_nhds u hδ, hmem1, hmem2] with w hwU hwδ hw1 hw2
    refine ⟨hwU, ?_⟩
    rw [huniq w hwδ (φ₁ w) hw1 (hφ₁_H w hwU), huniq w hwδ (φ₂ w) hw2 (hφ₂_H w hwU)]
  have hB_open : IsOpen (U \ A) := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨huU, huA⟩ := hu
    have hne : φ₁ u ≠ φ₂ u := fun h => huA ⟨huU, h⟩
    have h1 : ContinuousAt φ₁ u := hφ₁_cont.continuousAt (hU_open.mem_nhds huU)
    have h2 : ContinuousAt φ₂ u := hφ₂_cont.continuousAt (hU_open.mem_nhds huU)
    have hne_ev : ∀ᶠ w in nhds u, φ₁ w ≠ φ₂ w :=
      ((h1.sub h2).eventually_ne (sub_ne_zero.mpr hne)).mono fun w hw => sub_ne_zero.mp hw
    filter_upwards [hU_open.mem_nhds huU, hne_ev] with w hwU hwne
    exact ⟨hwU, fun h => hwne h.2⟩
  have hsub : U ⊆ A ∪ (U \ A) := fun u hu => by
    by_cases h : u ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hu, h⟩
  have hdisj : (U ∩ (A ∩ (U \ A))).Nonempty → False := by
    rintro ⟨u, _, huA, _, huNA⟩
    exact huNA huA
  intro u hu
  by_contra hne
  have h1 : (U ∩ A).Nonempty := ⟨u₀, hu₀, hu₀, heq₀⟩
  have h2 : (U ∩ (U \ A)).Nonempty := ⟨u, hu, hu, fun h => hne h.2⟩
  exact hdisj (hU_conn A (U \ A) hA_open hB_open hsub h1 h2)

/-- Uniform Cauchy root bound for H(u, v) = 1 on closedBall 0 1. -/
lemma norm_le_of_Hpoly_eq_one {n : ℕ} (hn : 1 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    {u v : ℂ} (hu : ‖u‖ ≤ 1) (hH : Hpoly n G u v = 1) :
    ‖v‖ ≤ 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ := by
  set M : ℝ := 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖
  have hM_ge : 2 ≤ M := by
    have : 0 ≤ ∑ k ∈ Finset.range n, ‖G.coeff k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  by_contra hlt
  push Not at hlt
  have hv_gt1 : 1 < ‖v‖ := by linarith
  have hv_pos : 0 < ‖v‖ := by linarith
  have hsplit : Hpoly n G u v = v ^ n + ∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k := by
    unfold Hpoly
    rw [Finset.sum_range_succ, add_comm]
    congr 1
    have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  have hvn : v ^ n = 1 - ∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k :=
    eq_sub_of_add_eq (hsplit.symm.trans hH)
  have hnorm_vn : ‖v‖ ^ n ≤ 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ * ‖v‖ ^ (n - 1) := by
    calc ‖v‖ ^ n = ‖v ^ n‖ := (norm_pow v n).symm
      _ = ‖1 - ∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k‖ := by rw [hvn]
      _ ≤ ‖(1 : ℂ)‖ + ‖∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k‖ := norm_sub_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.range n, ‖G.coeff k * u ^ (n - k) * v ^ k‖ := by
            rw [norm_one]; gcongr; exact norm_sum_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ * ‖v‖ ^ (n - 1) := by
            gcongr with k hk
            rw [norm_mul, norm_mul, norm_pow, norm_pow]
            have hup : ‖u‖ ^ (n - k) ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
            have hvp : ‖v‖ ^ k ≤ ‖v‖ ^ (n - 1) := by
              have hk' : k ≤ n - 1 := by
                have := Finset.mem_range.mp hk
                omega
              exact pow_le_pow_right₀ hv_gt1.le hk'
            calc ‖G.coeff k‖ * ‖u‖ ^ (n - k) * ‖v‖ ^ k
                ≤ ‖G.coeff k‖ * 1 * ‖v‖ ^ (n - 1) := by
                  have h1 : ‖G.coeff k‖ * ‖u‖ ^ (n - k) ≤ ‖G.coeff k‖ * 1 :=
                    mul_le_mul_of_nonneg_left hup (norm_nonneg _)
                  exact mul_le_mul h1 hvp (pow_nonneg hv_pos.le _) (by positivity)
              _ = ‖G.coeff k‖ * ‖v‖ ^ (n - 1) := by rw [mul_one]
  have h1_le : (1 : ℝ) ≤ ‖v‖ ^ (n - 1) := one_le_pow₀ hv_gt1.le
  have hbound : 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ * ‖v‖ ^ (n - 1) < ‖v‖ ^ n := by
    rw [← Finset.sum_mul]
    have hpow_eq : ‖v‖ ^ n = ‖v‖ * ‖v‖ ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    rw [hpow_eq]
    have hcoeff_lt : 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ < ‖v‖ := by linarith
    calc 1 + (∑ k ∈ Finset.range n, ‖G.coeff k‖) * ‖v‖ ^ (n - 1)
        ≤ 1 * ‖v‖ ^ (n - 1) + (∑ k ∈ Finset.range n, ‖G.coeff k‖) * ‖v‖ ^ (n - 1) := by
          gcongr; linarith
      _ = (1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖) * ‖v‖ ^ (n - 1) := by ring
      _ < ‖v‖ * ‖v‖ ^ (n - 1) := mul_lt_mul_of_pos_right hcoeff_lt (pow_pos hv_pos _)
  linarith

/-- Radial projection onto sphere 0 R₀ does not increase distance to any point on sphere 0 R₀. -/
lemma norm_radialProj_sub_le {R₀ : ℝ} (hR₀ : 0 < R₀) {u w : ℂ}
    (hu : ‖u‖ = R₀) (hw : R₀ ≤ ‖w‖) :
    ‖((R₀ / ‖w‖ : ℝ) : ℂ) * w - u‖ ≤ ‖w - u‖ := by
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR₀ hw
  set t : ℝ := R₀ / ‖w‖
  have ht_pos : 0 < t := div_pos hR₀ hw_pos
  have htw_norm : ‖(t : ℂ) * w‖ = R₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact div_mul_cancel₀ R₀ hw_pos.ne'
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsq1 : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * (w.re * u.re + w.im * u.im) + ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hsq2 : ‖(t : ℂ) * w - u‖ ^ 2 =
      ‖(t : ℂ) * w‖ ^ 2 - 2 * (((t : ℂ) * w).re * u.re + ((t : ℂ) * w).im * u.im) + ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [hsq1, hsq2, htw_norm, hu]
  have hre : ((t : ℂ) * w).re = t * w.re := by simp
  have him : ((t : ℂ) * w).im = t * w.im := by simp
  rw [hre, him]
  have hcs : w.re * u.re + w.im * u.im ≤ ‖w‖ * R₀ := by
    have h1 : (w.re * u.re + w.im * u.im) ^ 2 ≤ (w.re ^ 2 + w.im ^ 2) * (u.re ^ 2 + u.im ^ 2) := by
      nlinarith [sq_nonneg (w.re * u.im - w.im * u.re)]
    have h2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h3 : u.re ^ 2 + u.im ^ 2 = R₀ ^ 2 := by
      rw [← hu, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h2, h3, ← mul_pow] at h1
    exact le_of_sq_le_sq h1 (by positivity)
  have h1mt : 1 - t = (‖w‖ - R₀) / ‖w‖ := by
    dsimp only [t]; field_simp [hw_pos.ne']
  have hnonneg : 0 ≤ (‖w‖ - R₀) * (‖w‖ + R₀) - 2 * (1 - t) * (w.re * u.re + w.im * u.im) := by
    rw [h1mt]
    have hle1 : 2 * ((‖w‖ - R₀) / ‖w‖) * (w.re * u.re + w.im * u.im) ≤
        2 * ((‖w‖ - R₀) / ‖w‖) * (‖w‖ * R₀) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have hsimp : 2 * ((‖w‖ - R₀) / ‖w‖) * (‖w‖ * R₀) = (‖w‖ - R₀) * (2 * R₀) := by
      field_simp [hw_pos.ne']
    rw [hsimp] at hle1
    have hle2 : (‖w‖ - R₀) * (2 * R₀) ≤ (‖w‖ - R₀) * (‖w‖ + R₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  linarith

/-- Local extension of a branch φ₀ on ball 0 R₀ across any boundary point u₀ ∈ sphere 0 R₀. -/
lemma exists_boundary_extension {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 1)
    {φ₀ : ℂ → ℂ} (hφ₀_diff : DifferentiableOn ℂ φ₀ (ball (0 : ℂ) R₀))
    (hφ₀_H : ∀ u ∈ ball (0 : ℂ) R₀, Hpoly n G u (φ₀ u) = 1)
    {u₀ : ℂ} (hu₀ : u₀ ∈ Metric.sphere (0 : ℂ) R₀) :
    ∃ (δ : ℝ) (ψ : ℂ → ℂ), 0 < δ ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
      DifferentiableOn ℂ ψ (ball u₀ δ) ∧
      (∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1) ∧
      EqOn φ₀ ψ (ball (0 : ℂ) R₀ ∩ ball u₀ δ) := by
  set M : ℝ := 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖
  have hu₀_norm : ‖u₀‖ = R₀ := by simpa [Metric.mem_sphere] using hu₀
  have hu₀_ball : u₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hu₀_norm]; exact hR₀_lt
  let seq : ℕ → ℂ := fun m => (((1 - 1 / ((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * u₀
  have hseq_in : ∀ m : ℕ, seq m ∈ ball (0 : ℂ) R₀ := by
    intro m
    rw [mem_ball_zero_iff]
    dsimp only [seq]
    rw [norm_mul, Complex.norm_real, hu₀_norm]
    have hm_pos : (0 : ℝ) < (m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have h1 : 0 < 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
      have : 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m + 2)
      linarith
    have h2 : 1 - 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
      have : 0 < 1 / ((m + 2 : ℕ) : ℝ) := div_pos zero_lt_one hm_pos
      linarith
    rw [Real.norm_of_nonneg h1.le]
    nlinarith
  have hseq_tend : Tendsto seq atTop (nhds u₀) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) atTop (nhds 1) := by
      have h0 : Tendsto (fun m : ℕ => 1 / ((m + 2 : ℕ) : ℝ)) atTop (nhds 0) := by
        have hbase := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hshift : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) atTop (nhds 0) :=
          hbase.comp (tendsto_add_atTop_nat 1)
        refine hshift.congr fun m => ?_
        push_cast; ring
      simpa using tendsto_const_nhds.sub h0
    have h2 : Tendsto (fun m : ℕ => (((1 - 1 / ((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ)) atTop (nhds (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp h1
    simpa [seq, one_mul] using h2.mul_const u₀
  have hφ_mem : ∀ m : ℕ, φ₀ (seq m) ∈ closedBall (0 : ℂ) M := by
    intro m
    rw [mem_closedBall_zero_iff]
    have hm_le : ‖seq m‖ ≤ 1 :=
      le_trans (le_of_lt (mem_ball_zero_iff.mp (hseq_in m))) hR₀_lt.le
    exact norm_le_of_Hpoly_eq_one (by omega) hGm hGd hm_le (hφ₀_H _ (hseq_in m))
  obtain ⟨v₀, _, ns, hns_mono, hns_tend⟩ :=
    (isCompact_closedBall (0 : ℂ) M).tendsto_subseq hφ_mem
  have hH₀ : Hpoly n G u₀ v₀ = 1 := by
    have hcont_H : Continuous (fun p : ℂ × ℂ => Hpoly n G p.1 p.2) :=
      continuous_finsetSum _ fun k _ =>
        (continuous_const.mul (continuous_fst.pow _)).mul (continuous_snd.pow _)
    have htend_pair : Tendsto (fun j => (seq (ns j), φ₀ (seq (ns j)))) atTop (nhds (u₀, v₀)) :=
      (hseq_tend.comp hns_mono.tendsto_atTop).prodMk_nhds hns_tend
    have htend_H : Tendsto ((fun p : ℂ × ℂ => Hpoly n G p.1 p.2) ∘
        (fun j => (seq (ns j), φ₀ (seq (ns j))))) atTop (nhds (Hpoly n G u₀ v₀)) :=
      (hcont_H.tendsto (u₀, v₀)).comp htend_pair
    have hconst : ((fun p : ℂ × ℂ => Hpoly n G p.1 p.2) ∘
        (fun j => (seq (ns j), φ₀ (seq (ns j))))) = fun _ => (1 : ℂ) := by
      funext j; exact hφ₀_H _ (hseq_in (ns j))
    rw [hconst] at htend_H
    exact tendsto_nhds_unique htend_H tendsto_const_nhds
  obtain ⟨δ, ε, ψ, hδ, hε, hδ_sub, _, hψ_diff, hψ_H, hψ_uniq⟩ :=
    exists_local_implicit hn hGm hGd hGcrit hu₀_ball hH₀
  have hev1 : ∀ᶠ j in atTop, seq (ns j) ∈ ball u₀ δ :=
    (hseq_tend.comp hns_mono.tendsto_atTop).eventually (Metric.ball_mem_nhds u₀ hδ)
  have hev2 : ∀ᶠ j in atTop, φ₀ (seq (ns j)) ∈ ball v₀ ε :=
    hns_tend.eventually (Metric.ball_mem_nhds v₀ hε)
  obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
  have heq_j : φ₀ (seq (ns j)) = ψ (seq (ns j)) :=
    hψ_uniq _ hj1 _ hj2 (hφ₀_H _ (hseq_in (ns j)))
  have hagree_int : EqOn φ₀ ψ (ball (0 : ℂ) R₀ ∩ ball u₀ δ) :=
    eqOn_of_Hpoly_eq_one hn hGm hGd hGcrit
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (0 : ℂ) R₀).inter (convex_ball u₀ δ)).isPreconnected
      (Set.inter_subset_right.trans hδ_sub)
      (hφ₀_diff.continuousOn.mono Set.inter_subset_left)
      (hψ_diff.continuousOn.mono Set.inter_subset_right)
      (fun w hw => hφ₀_H w hw.1)
      (fun w hw => hψ_H w hw.2)
      ⟨hseq_in (ns j), hj1⟩ heq_j
  exact ⟨δ, ψ, hδ, hδ_sub, hψ_diff, hψ_H, hagree_int⟩

/-- Global holomorphic branch φ on ball 0 1 solving H(u, φ u) = 1 with φ 0 = 1. -/
lemma exists_global_branch {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      φ 0 = 1 ∧ ∀ u ∈ ball (0 : ℂ) 1, Hpoly n G u (φ u) = 1 := by
  classical
  let S : Set ℝ := {R : ℝ | 0 < R ∧ R ≤ 1 ∧
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) R) ∧
      φ 0 = 1 ∧ ∀ u ∈ ball (0 : ℂ) R, Hpoly n G u (φ u) = 1}
  have hS_ne : S.Nonempty := by
    have hH0 : Hpoly n G 0 1 = 1 := by rw [Hpoly_zero hGm hGd, one_pow]
    obtain ⟨δ, _, ψ, hδ, _, _, hψ0, hdiff, hH, _⟩ :=
      exists_local_implicit hn hGm hGd hGcrit (Metric.mem_ball_self zero_lt_one) hH0
    refine ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, ψ, ?_, hψ0, ?_⟩
    · exact hdiff.mono (Metric.ball_subset_ball (min_le_left _ _))
    · intro u hu
      exact hH u (Metric.ball_subset_ball (min_le_left _ _) hu)
  have hS_bdd : BddAbove S := ⟨1, fun _ hR => hR.2.1⟩
  let R₀ : ℝ := sSup S
  have hR₀_pos : 0 < R₀ := by
    obtain ⟨R, hR⟩ := hS_ne
    exact lt_of_lt_of_le hR.1 (le_csSup hS_bdd hR)
  have hR₀_le : R₀ ≤ 1 := csSup_le hS_ne fun _ hR => hR.2.1
  have hR₀_mem : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) R₀) ∧
      φ 0 = 1 ∧ ∀ u ∈ ball (0 : ℂ) R₀, Hpoly n G u (φ u) = 1 := by
    let φ₀ : ℂ → ℂ := fun u =>
      if h : ∃ R ∈ S, u ∈ ball (0 : ℂ) R then
        (Classical.choose (Classical.choose_spec h).1.2.2) u
      else 0
    have hagree : ∀ R (hR : R ∈ S) (φR : ℂ → ℂ),
        DifferentiableOn ℂ φR (ball (0 : ℂ) R) → φR 0 = 1 →
        (∀ u ∈ ball (0 : ℂ) R, Hpoly n G u (φR u) = 1) →
        EqOn φ₀ φR (ball (0 : ℂ) R) := by
      intro R hR φR hdiffR h0R hHR u hu
      have hex : ∃ R' ∈ S, u ∈ ball (0 : ℂ) R' := ⟨R, hR, hu⟩
      dsimp only [φ₀]
      rw [dif_pos hex]
      let R' := Classical.choose hex
      have hR' : R' ∈ S := (Classical.choose_spec hex).1
      have huR' : u ∈ ball (0 : ℂ) R' := (Classical.choose_spec hex).2
      have hspecR' := Classical.choose_spec hR'.2.2
      have hm_pos : 0 < min R R' := lt_min hR.1 hR'.1
      have hu_min : u ∈ ball (0 : ℂ) (min R R') := by
        rw [mem_ball_zero_iff] at hu huR' ⊢
        exact lt_min hu huR'
      have h0_min : (0 : ℂ) ∈ ball (0 : ℂ) (min R R') := Metric.mem_ball_self hm_pos
      exact eqOn_of_Hpoly_eq_one hn hGm hGd hGcrit isOpen_ball
        (convex_ball (0 : ℂ) (min R R')).isPreconnected
        (Metric.ball_subset_ball (le_trans (min_le_left _ _) hR.2.1))
        (hspecR'.1.continuousOn.mono (Metric.ball_subset_ball (min_le_right _ _)))
        (hdiffR.continuousOn.mono (Metric.ball_subset_ball (min_le_left _ _)))
        (fun w hw => hspecR'.2.2 w (Metric.ball_subset_ball (min_le_right _ _) hw))
        (fun w hw => hHR w (Metric.ball_subset_ball (min_le_left _ _) hw))
        h0_min (hspecR'.2.1.trans h0R.symm) hu_min
    refine ⟨φ₀, ?_, ?_, ?_⟩
    · intro u hu
      have hlt : ‖u‖ < R₀ := mem_ball_zero_iff.mp hu
      obtain ⟨R, hR, hltR⟩ := exists_lt_of_lt_csSup hS_ne hlt
      obtain ⟨φR, hdiffR, h0R, hHR⟩ := hR.2.2
      have huR : u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hltR
      have hda : DifferentiableAt ℂ φR u :=
        hdiffR.differentiableAt (isOpen_ball.mem_nhds huR)
      have hda₀ : DifferentiableAt ℂ φ₀ u :=
        hda.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds huR)
          (fun w hw => hagree R hR φR hdiffR h0R hHR hw))
      exact hda₀.differentiableWithinAt
    · obtain ⟨R, hR⟩ := hS_ne
      obtain ⟨φR, hdiffR, h0R, hHR⟩ := hR.2.2
      rw [hagree R hR φR hdiffR h0R hHR (Metric.mem_ball_self hR.1), h0R]
    · intro u hu
      have hlt : ‖u‖ < R₀ := mem_ball_zero_iff.mp hu
      obtain ⟨R, hR, hltR⟩ := exists_lt_of_lt_csSup hS_ne hlt
      obtain ⟨φR, hdiffR, h0R, hHR⟩ := hR.2.2
      have huR : u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hltR
      rw [hagree R hR φR hdiffR h0R hHR huR]
      exact hHR u huR
  by_cases hR₀_eq : R₀ = 1
  · rwa [hR₀_eq] at hR₀_mem
  · exfalso
    have hR₀_lt : R₀ < 1 := lt_of_le_of_ne hR₀_le hR₀_eq
    obtain ⟨φ₀, hφ₀_diff, hφ₀_0, hφ₀_H⟩ := hR₀_mem
    have hext : ∀ u₀ ∈ Metric.sphere (0 : ℂ) R₀,
        ∃ (δ : ℝ) (ψ : ℂ → ℂ), 0 < δ ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
          DifferentiableOn ℂ ψ (ball u₀ δ) ∧
          (∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1) ∧
          EqOn φ₀ ψ (ball (0 : ℂ) R₀ ∩ ball u₀ δ) :=
      fun _ hu₀ => exists_boundary_extension hn hGm hGd hGcrit hR₀_pos hR₀_lt hφ₀_diff hφ₀_H hu₀
    choose δf ψf hδf_pos hδf_sub hψf_diff hψf_H hψf_agree using hext
    have hcov : Metric.sphere (0 : ℂ) R₀ ⊆ ⋃ u₀ : Metric.sphere (0 : ℂ) R₀,
        ball (u₀ : ℂ) (δf u₀ u₀.2) := by
      intro u hu
      exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hδf_pos u hu)⟩
    obtain ⟨F, hF⟩ := (isCompact_sphere (0 : ℂ) R₀).elim_finite_subcover
      (fun u₀ : Metric.sphere (0 : ℂ) R₀ => ball (u₀ : ℂ) (δf u₀ u₀.2))
      (fun _ => isOpen_ball) hcov
    let U : Set ℂ := ball (0 : ℂ) R₀ ∪ ⋃ u₀ ∈ F, ball (u₀ : ℂ) (δf u₀ u₀.2)
    have hU_open : IsOpen U :=
      isOpen_ball.union (isOpen_biUnion fun _ _ => isOpen_ball)
    have hclosed_sub : closedBall (0 : ℂ) R₀ ⊆ U := by
      intro u hu
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hu) with hlt | heq
      · exact Or.inl (mem_ball_zero_iff.mpr hlt)
      · exact Or.inr (hF (by simpa [Metric.mem_sphere] using heq))
    have hpair : ∀ u₁ ∈ F, ∀ u₂ ∈ F,
        EqOn (ψf u₁ u₁.2) (ψf u₂ u₂.2)
          (ball (u₁ : ℂ) (δf u₁ u₁.2) ∩ ball (u₂ : ℂ) (δf u₂ u₂.2)) := by
      intro u₁ _ u₂ _ w hw
      have hne_inter : (ball (0 : ℂ) R₀ ∩ (ball (u₁ : ℂ) (δf u₁ u₁.2) ∩ ball (u₂ : ℂ) (δf u₂ u₂.2))).Nonempty := by
        by_cases hw_lt : ‖w‖ < R₀
        · exact ⟨w, mem_ball_zero_iff.mpr hw_lt, hw⟩
        · push Not at hw_lt
          have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR₀_pos hw_lt
          let w' : ℂ := ((R₀ / ‖w‖ : ℝ) : ℂ) * w
          have hw'_1 : w' ∈ ball (u₁ : ℂ) (δf u₁ u₁.2) := by
            rw [Metric.mem_ball, dist_eq_norm]
            exact lt_of_le_of_lt
              (norm_radialProj_sub_le hR₀_pos (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp u₁.2) hw_lt)
              (by simpa [Metric.mem_ball, dist_eq_norm] using hw.1)
          have hw'_2 : w' ∈ ball (u₂ : ℂ) (δf u₂ u₂.2) := by
            rw [Metric.mem_ball, dist_eq_norm]
            exact lt_of_le_of_lt
              (norm_radialProj_sub_le hR₀_pos (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp u₂.2) hw_lt)
              (by simpa [Metric.mem_ball, dist_eq_norm] using hw.2)
          have hcont : ContinuousAt (fun t : ℝ => (t : ℂ) * w') 1 :=
            (Complex.continuous_ofReal.mul continuous_const).continuousAt
          have h1 : ((1 : ℝ) : ℂ) * w' = w' := by simp
          have hev1 : ∀ᶠ (t : ℝ) in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)),
              (t : ℂ) * w' ∈ ball (u₁ : ℂ) (δf u₁ u₁.2) :=
            (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [h1]; exact isOpen_ball.mem_nhds hw'_1)
          have hev2 : ∀ᶠ (t : ℝ) in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)),
              (t : ℂ) * w' ∈ ball (u₂ : ℂ) (δf u₂ u₂.2) :=
            (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [h1]; exact isOpen_ball.mem_nhds hw'_2)
          have hev3 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)), t ∈ Set.Ioo (0 : ℝ) 1 :=
            Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)
          have : (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))).NeBot := nhdsWithin_Iio_neBot le_rfl
          obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((hev1.and hev2).and hev3).exists
          refine ⟨(t : ℂ) * w', ?_, ht1, ht2⟩
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht3.1.le]
          have hw'_norm : ‖w'‖ = R₀ := by
            dsimp only [w']
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR₀_pos.le hw_pos.le)]
            exact div_mul_cancel₀ R₀ hw_pos.ne'
          rw [hw'_norm]
          nlinarith [ht3.2]
      obtain ⟨w₀, hw₀_ball, hw₀_1, hw₀_2⟩ := hne_inter
      have heq₀ : ψf u₁ u₁.2 w₀ = ψf u₂ u₂.2 w₀ := by
        rw [← hψf_agree u₁ u₁.2 ⟨hw₀_ball, hw₀_1⟩, hψf_agree u₂ u₂.2 ⟨hw₀_ball, hw₀_2⟩]
      exact eqOn_of_Hpoly_eq_one hn hGm hGd hGcrit
        (isOpen_ball.inter isOpen_ball)
        ((convex_ball (u₁ : ℂ) (δf u₁ u₁.2)).inter (convex_ball (u₂ : ℂ) (δf u₂ u₂.2))).isPreconnected
        (Set.inter_subset_left.trans (hδf_sub u₁ u₁.2))
        ((hψf_diff u₁ u₁.2).continuousOn.mono Set.inter_subset_left)
        ((hψf_diff u₂ u₂.2).continuousOn.mono Set.inter_subset_right)
        (fun z hz => hψf_H u₁ u₁.2 z hz.1)
        (fun z hz => hψf_H u₂ u₂.2 z hz.2)
        ⟨hw₀_1, hw₀_2⟩ heq₀ hw
    let φ₁ : ℂ → ℂ := fun u =>
      if h : u ∈ ball (0 : ℂ) R₀ then φ₀ u
      else if h2 : ∃ u₀ ∈ F, u ∈ ball (u₀ : ℂ) (δf u₀ u₀.2) then
        let v := Classical.choose h2
        ψf (v : ℂ) v.2 u
      else 0
    have hφ₁_ball : EqOn φ₁ φ₀ (ball (0 : ℂ) R₀) := by
      intro u hu; dsimp only [φ₁]; rw [dif_pos hu]
    have hφ₁_patch : ∀ u₀ ∈ F, EqOn φ₁ (ψf u₀ u₀.2) (ball (u₀ : ℂ) (δf u₀ u₀.2)) := by
      intro u₀ hu₀ u hu
      dsimp only [φ₁]
      by_cases h0 : u ∈ ball (0 : ℂ) R₀
      · rw [dif_pos h0]
        exact hψf_agree u₀ u₀.2 ⟨h0, hu⟩
      · rw [dif_neg h0]
        have hex : ∃ v ∈ F, u ∈ ball (v : ℂ) (δf v v.2) := ⟨u₀, hu₀, hu⟩
        rw [dif_pos hex]
        exact hpair (Classical.choose hex) (Classical.choose_spec hex).1 u₀ hu₀
          ⟨(Classical.choose_spec hex).2, hu⟩
    have hφ₁_diff : DifferentiableOn ℂ φ₁ U := by
      intro u hu
      rcases hu with h0 | h1
      · have hda : DifferentiableAt ℂ φ₀ u := hφ₀_diff.differentiableAt (isOpen_ball.mem_nhds h0)
        exact (hda.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun w hw => hφ₁_ball hw)).differentiableWithinAt
      · simp only [Set.mem_iUnion] at h1
        obtain ⟨u₀, hu₀, hu⟩ := h1
        have hda : DifferentiableAt ℂ (ψf u₀ u₀.2) u :=
          (hψf_diff u₀ u₀.2).differentiableAt (isOpen_ball.mem_nhds hu)
        exact (hda.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu)
            fun w hw => hφ₁_patch u₀ hu₀ hw)).differentiableWithinAt
    have hφ₁_H : ∀ u ∈ U, Hpoly n G u (φ₁ u) = 1 := by
      intro u hu
      rcases hu with h0 | h1
      · rw [hφ₁_ball h0]; exact hφ₀_H u h0
      · simp only [Set.mem_iUnion] at h1
        obtain ⟨u₀, hu₀, hu⟩ := h1
        rw [hφ₁_patch u₀ hu₀ hu]; exact hψf_H u₀ u₀.2 u hu
    obtain ⟨η, hη_pos, hη_sub⟩ :=
      (isCompact_closedBall (0 : ℂ) R₀).exists_thickening_subset_open hU_open hclosed_sub
    let R₁ : ℝ := min 1 (R₀ + η / 2)
    have hR₁_gt : R₀ < R₁ := lt_min hR₀_lt (by linarith)
    have hR₁_sub : ball (0 : ℂ) R₁ ⊆ U := by
      intro u hu
      have hu_lt : ‖u‖ < R₁ := mem_ball_zero_iff.mp hu
      by_cases hle : ‖u‖ ≤ R₀
      · exact hclosed_sub (mem_closedBall_zero_iff.mpr hle)
      · push Not at hle
        apply hη_sub
        rw [Metric.mem_thickening_iff]
        have hu_pos : 0 < ‖u‖ := lt_trans hR₀_pos hle
        refine ⟨((R₀ / ‖u‖ : ℝ) : ℂ) * u, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg hR₀_pos.le hu_pos.le), div_mul_cancel₀ R₀ hu_pos.ne']
        · rw [dist_eq_norm]
          have heq : u - ((R₀ / ‖u‖ : ℝ) : ℂ) * u = (((1 - R₀ / ‖u‖ : ℝ)) : ℂ) * u := by
            push_cast; ring
          rw [heq, norm_mul, Complex.norm_real]
          have hpos1 : 0 < 1 - R₀ / ‖u‖ := by
            have : R₀ / ‖u‖ < 1 := (div_lt_one hu_pos).mpr hle
            linarith
          rw [Real.norm_of_nonneg hpos1.le]
          have hcalc : (1 - R₀ / ‖u‖) * ‖u‖ = ‖u‖ - R₀ := by field_simp [hu_pos.ne']
          rw [hcalc]
          have : R₁ ≤ R₀ + η / 2 := min_le_right _ _
          linarith
    have hR₁_mem : R₁ ∈ S :=
      ⟨lt_trans hR₀_pos hR₁_gt, min_le_left _ _, φ₁,
        hφ₁_diff.mono hR₁_sub,
        by rw [hφ₁_ball (Metric.mem_ball_self hR₀_pos), hφ₀_0],
        fun u hu => hφ₁_H u (hR₁_sub hu)⟩
    exact absurd (le_csSup hS_bdd hR₁_mem) (not_le.mpr hR₁_gt)

end GlobalBranchSection

section PowerSeriesAndSqrt

/-- Power series expansion on the open unit disk for any holomorphic function on ball 0 1. -/

theorem Hpoly_eq_bivariateEval (p : ℂ[X]) (t y : ℂ) :
    Hpoly p.natDegree p t y = bivariateEval (homogenizedPolynomial p) t y := by
  unfold Hpoly homogenizedPolynomial bivariateEval
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  symm
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (p.le_natDegree_of_mem_supp j hj))
  · intro j _ hj
    have hz : p.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
    simp [hz]

theorem exists_exterior_multiplier_on_unitDisk (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ g : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1 := by
  obtain ⟨g, hg_diff, hg0, hgH⟩ := exists_global_branch hn hp rfl (fun x hx => hcv x hx)
  refine ⟨g, hg0, hg_diff.analyticOnNhd isOpen_ball, fun t ht => ?_⟩
  rw [← Hpoly_eq_bivariateEval]
  exact hgH t ht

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

theorem inverseFromMultiplier_injOn (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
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
  set ω : ℂ := v / w
  have hω : ω ^ p.natDegree = 1 := by
    rw [div_pow, hpowers, div_self (pow_ne_zero _ hw0)]
  have hω_norm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
  have ht₀ : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  let h₂ : ℂ → ℂ := fun t => ω * g (t / ω)
  have hh₂_ball : ∀ t ∈ ball (0 : ℂ) 1, t / ω ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball, dist_zero_right] at ht ⊢
    rw [norm_div, hω_norm, div_one]
    exact ht
  have hh₂_an : AnalyticOnNhd ℂ h₂ (ball (0 : ℂ) 1) := by
    intro t ht
    have hdiv : AnalyticAt ℂ (fun s : ℂ => s / ω) t := AnalyticAt.div analyticAt_id analyticAt_const hω0
    exact analyticAt_const.mul (AnalyticAt.comp (f := fun s : ℂ => s / ω) (g := g) (hga _ (hh₂_ball t ht)) hdiv)
  have hh₂_H : ∀ t ∈ ball (0 : ℂ) 1, Hpoly p.natDegree p t (h₂ t) = 1 := by
    intro t ht
    rw [Hpoly_eq_bivariateEval]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [h₂, zero_div, hg0, mul_one, homogenizedPolynomial_eval_zero p hp, hω]
    · rw [homogenizedPolynomial_eval_nonzero p t (h₂ t) ht0]
      have hg_tw := hg (t / ω) (hh₂_ball t ht)
      rw [homogenizedPolynomial_eval_nonzero p (t / ω) (g (t / ω)) (div_ne_zero ht0 hω0)] at hg_tw
      have harg : h₂ t / t = g (t / ω) / (t / ω) := by
        dsimp only [h₂]; field_simp [ht0, hω0]
      have hpow : t ^ p.natDegree = (t / ω) ^ p.natDegree := by
        rw [div_pow, hω, div_one]
      rw [harg, hpow]
      exact hg_tw
  have hg_H : ∀ t ∈ ball (0 : ℂ) 1, Hpoly p.natDegree p t (g t) = 1 := by
    intro t ht; rw [Hpoly_eq_bivariateEval]; exact hg t ht
  have heq_t₀ : g w⁻¹ = h₂ w⁻¹ := by
    have hi : w⁻¹ / ω = v⁻¹ := by dsimp only [ω]; field_simp [hw0, hv0]
    dsimp only [h₂]
    rw [hi]
    apply mul_left_cancel₀ hw0
    calc w * g w⁻¹ = v * g v⁻¹ := heq
      _ = w * (ω * g v⁻¹) := by dsimp only [ω]; field_simp [hw0]
  obtain ⟨δ, ε, ψ, hδ, hε, hsub, _, _, _, huniq⟩ :=
    exists_local_implicit hn hp rfl (fun x hx => hcv x hx) ht₀ (hg_H w⁻¹ ht₀)
  have hcont_g : ContinuousAt g w⁻¹ := (hga w⁻¹ ht₀).continuousAt
  have hcont_h₂ : ContinuousAt h₂ w⁻¹ := (hh₂_an w⁻¹ ht₀).continuousAt
  have hev : g =ᶠ[𝓝 w⁻¹] h₂ := by
    have hg_near : ∀ᶠ t in 𝓝 w⁻¹, g t ∈ ball (g w⁻¹) ε :=
      hcont_g.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
    have hh₂_near : ∀ᶠ t in 𝓝 w⁻¹, h₂ t ∈ ball (g w⁻¹) ε := by
      rw [heq_t₀]
      exact hcont_h₂.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ), hg_near, hh₂_near] with t ht hgt hh₂t
    have ht1 : t ∈ ball (0 : ℂ) 1 := hsub ht
    rw [huniq t ht (g t) hgt (hg_H t ht1), huniq t ht (h₂ t) hh₂t (hh₂_H t ht1)]
  have hall : EqOn g h₂ (ball (0 : ℂ) 1) :=
    hga.eqOn_of_preconnected_of_eventuallyEq hh₂_an (convex_ball (0 : ℂ) 1).isPreconnected ht₀ hev
  have h0 : g 0 = h₂ 0 := hall (mem_ball_self zero_lt_one)
  simp only [h₂, zero_div, hg0, mul_one] at h0
  exact ((div_eq_one_iff_eq hw0).mp h0.symm).symm


/-- A normalized inverse near infinity accounts for every point in each
large fiber. There is no omitted-sheet assumption. -/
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



/-- The derivative of the inverse map, expressed in the reciprocal
coordinate, extends holomorphically across the origin. -/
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
  exact hd.congr_deriv (by simp [exteriorJacobian]; field_simp [hw0]; ring)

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
  exact (hg.differentiableAt.hasDerivAt.sub
    ((hasDerivAt_id (0 : ℂ)).mul hg.deriv.differentiableAt.hasDerivAt)).congr_deriv (by simp)



theorem homogenizedPolynomial_eval_one (p : ℂ[X]) (hp : p.Monic) (t : ℂ) :
    bivariateEval (homogenizedPolynomial p) t 1 = p.reverse.eval t := by
  by_cases ht : t = 0
  · subst t
    rw [homogenizedPolynomial_eval_zero p hp, one_pow, reverse_eval_zero p hp]
  · rw [homogenizedPolynomial_eval_nonzero p t 1 ht, one_div,
      ← reverse_eval_inverse p t ht]
    calc
      t ^ p.natDegree * (p.reverse.eval t * t⁻¹ ^ p.natDegree) =
          p.reverse.eval t * (t ^ p.natDegree * t⁻¹ ^ p.natDegree) := by ring
      _ = p.reverse.eval t := by rw [← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]

theorem homogenizedPolynomial_partial_y_origin (p : ℂ[X]) (hp : p.Monic) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) 0 1 = p.natDegree := by
  rw [homogenizedPolynomial_partial_y, scaleRoots_zero, hp.leadingCoeff, one_smul,
    derivative_X_pow]
  simp

theorem homogenizedPolynomial_partial_t_origin (p : ℂ[X]) (hp : p.Monic) :
    bivariateEval (MvPolynomial.pderiv 0 (homogenizedPolynomial p)) 0 1 = p.nextCoeff := by
  have H := bivariateEval_hasDerivAt (homogenizedPolynomial p)
    (fun t : ℂ => t) (fun _ : ℂ => (1 : ℂ)) 1 0 0 (hasDerivAt_id 0) (hasDerivAt_const 0 1)
  simp only [mul_one, mul_zero, add_zero] at H
  have heq : (fun t : ℂ => bivariateEval (homogenizedPolynomial p) t 1) = p.reverse.eval :=
    funext (homogenizedPolynomial_eval_one p hp)
  rw [heq] at H
  have hd := H.unique (p.reverse.hasDerivAt 0)
  rw [← coeff_zero_eq_eval_zero, coeff_derivative] at hd
  simpa [coeff_one_reverse] using hd

theorem exterior_multiplier_derivative_zero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (g : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    HasDerivAt g (-(p.nextCoeff / p.natDegree)) 0 := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have H := implicit_root_hasDerivAt (homogenizedPolynomial p) g 1 0 (hga 0 h0)
    (Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hg)
    (by rw [hg0, homogenizedPolynomial_partial_y_origin p hp]
        exact Nat.cast_ne_zero.mpr hn.ne')
  simpa only [hg0, homogenizedPolynomial_partial_t_origin p hp,
    homogenizedPolynomial_partial_y_origin p hp, div_eq_mul_inv, neg_mul] using H

/-- The chosen branch has no linear term when p is centered. Thus the
normalization at infinity is f(w)=w+O(1/w), rather than merely f(w)/w→1. -/
theorem exterior_multiplier_centered_remainder (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (g : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ), g t = 1 + t ^ 2 * A t := by
  have hnext : p.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega : 0 < p.natDegree)]
    exact hcenter
  have hd : deriv g 0 = 0 := by
    rw [(exterior_multiplier_derivative_zero p hp hn g hg0 hga hg).deriv, hnext]
    simp
  obtain ⟨A, hAa, hA⟩ := (hga 0 (mem_ball_self zero_lt_one)).exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨A, hAa, ?_⟩
  filter_upwards [hA] with t ht
  simpa [Finset.sum_range_succ, iteratedDeriv_one, hg0, hd] using ht



/-- Every point of a regular exterior level is accounted for by the
single normalized exterior parameterization. -/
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








theorem circleAverage_reciprocal (f : ℂ → ℝ) (r : ℝ) :
    circleAverage (fun z : ℂ => f z⁻¹) 0 r = circleAverage f 0 r⁻¹ := by
  conv_lhs => rw [circleAverage_eq_circleAverage_zero_one]
  conv_rhs => rw [circleAverage_eq_circleAverage_zero_one]
  simp only [add_zero,mul_inv_rev,Complex.ofReal_inv]
  simpa only [mul_comm] using
    (circleAverage_zero_one_congr_inv (f:=fun z : ℂ => f ((r:ℂ)⁻¹*z)))

/-- The coefficient of order k in the exterior derivative is (1-k) times
the coefficient of order k in the inverse multiplier. -/
theorem exteriorJacobian_taylor_coeff (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    PowerSeries.coeff k (analyticTaylorSeries (exteriorJacobian g)) =
      (1-(k:ℂ))*PowerSeries.coeff k (analyticTaylorSeries g) := by
  change PowerSeries.coeff k (analyticTaylorSeries (fun t => g t-t*deriv g t))=_
  rw [analyticTaylorSeries_sub g (fun t => t*deriv g t) hg (analyticAt_id.mul hg.deriv),
    map_sub,analyticTaylorSeries_id_mul_deriv g hg]
  ring

theorem exterior_area_circle_lower (g : ℂ → ℂ) (hg0 : g 0=1)
    (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1)) (r : ℝ) (hr : 1< r) (N : ℕ) :
    1+∑ j∈range N, (j+1:ℝ)^2 * ‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2 *
      r⁻¹^(2*(j+2)) ≤ circleAverage (fun z : ℂ => ‖exteriorJacobian g z⁻¹‖^2) 0 r := by
  rw [circleAverage_reciprocal (fun z => ‖exteriorJacobian g z‖^2) r]
  have hr0 := zero_lt_one.trans hr
  have hf := (exteriorJacobian_analytic g hg).mono
    (closedBall_subset_ball ((inv_lt_one₀ hr0).mpr hr))
  have H := analytic_circle_parseval (exteriorJacobian g) _ (inv_pos.mpr hr0) hf
  have h := H.summable.sum_le_tsum (range (2+N)) (fun j _ => by positivity)
  rw [H.tsum_eq,Finset.sum_range_add] at h
  have hag := hg _ (mem_ball_self zero_lt_one)
  have he (j : ℕ) : iteratedDeriv (2+j) (exteriorJacobian g) 0 / ((2+j).factorial:ℂ) =
      -(j+1:ℂ)*PowerSeries.coeff (j+2) (analyticTaylorSeries g) := by
    rw [← analyticTaylorSeries_coeff,exteriorJacobian_taylor_coeff g hag,
      show 2+j=j+2 by omega]
    push_cast; ring
  have hz := (exteriorJacobian_hasDerivAt_zero g hag).deriv
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,iteratedDeriv_zero,
    iteratedDeriv_one,zero_add,add_zero,mul_zero,pow_zero,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,div_one,hz,norm_zero,zero_pow (by decide : 2≠0),zero_mul,mul_one] at h
  have e0 : exteriorJacobian g 0=1 := by simp [exteriorJacobian,hg0]
  simp only [e0,norm_one,one_pow] at h
  apply le_of_eq_of_le _ h
  congr 1
  apply sum_congr rfl
  intro j _
  rw [he,norm_mul,norm_neg,mul_pow,show 2+j=j+2 by omega]
  have hj : ‖(j:ℂ)+1‖=(j:ℝ)+1 := by
    have hreal : (j:ℂ)+1=(((j:ℝ)+1:ℝ):ℂ) := by push_cast; rfl
    rw [hreal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hj]

/-- Integrating an individual nonconstant Laurent mode gives its
contribution to the area between two level curves. -/
theorem integral_exterior_area_mode (j : ℕ) (a b : ℝ) (ha : 0< a) (hab : a≤ b) :
    (∫ x in a..b, 2*x*(j+1:ℝ)^2 * x⁻¹^(2*(j+2))) =
      (j+1:ℝ)*(a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1))) := by
  let m : ℤ := -(2*((j:ℤ)+1))-1
  have hm : m≠-1 := by dsimp [m]; omega
  have hzero : (0:ℝ)∉uIcc a b := by rw [uIcc_of_le hab]; exact fun h => (ha.not_ge h.1)
  have he : (∫ x in a..b, 2*x*(j+1:ℝ)^2*x⁻¹^(2*(j+2))) =
      2*(j+1:ℝ)^2*(∫ x in a..b, x^m) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x≠0 := (ha.trans_le hx.1).ne'
    have hz : x*x⁻¹^(2*(j+2))=x^m := by
      calc
        _ = x^(1:ℤ) * x^(-((2*(j+2):ℕ):ℤ)) := by
          rw [zpow_one,zpow_neg,zpow_natCast,inv_pow]
        _ = _ := by rw [←zpow_add₀ hx0]; congr 1
    linear_combination 2*((j:ℝ)+1)^2*hz
  rw [he,integral_zpow (.inr ⟨hm,hzero⟩)]
  have hme : m+1=-((2*(j+1):ℕ):ℤ) := by dsimp [m]; omega
  rw [hme,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,inv_pow,inv_pow]
  dsimp only [m]; push_cast
  field_simp <;> ring






private theorem integral_exterior_modes_sum (c : ℕ → ℝ) (N : ℕ) (a b : ℝ)
    (ha : 0< a) (hab : a≤ b) :
    (∫ x in a..b, 2*x*(1+∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2)))) =
      b^2-a^2+∑ j∈range N, (j+1:ℝ)*c j*(a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1))) := by
  let f (j : ℕ) (x : ℝ) := (2*x*(j+1:ℝ)^2*x⁻¹^(2*(j+2)))*c j
  have hcont (j : ℕ) : ContinuousOn (f j) (Icc a b) := by
    intro x hx
    have hx0 : x≠0 := (ha.trans_le hx.1).ne'
    dsimp only [f]
    fun_prop
  have he : (fun x : ℝ => 2*x*(1+∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2)))) =
      fun x => 2*x+∑ j∈range N, f j x := by
    funext x
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]; ring
  rw [he,intervalIntegral.integral_add
    (f:=(fun x : ℝ => 2*x)) (g:=(fun x : ℝ => ∑ j∈range N, f j x))
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    ((continuousOn_finsetSum _ (fun j _ => hcont j)).intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_finsetSum (fun j _ => (hcont j).intervalIntegrable_of_Icc hab)]
  congr 1
  · rw [intervalIntegral.integral_const_mul,integral_id]; ring
  · apply Finset.sum_congr rfl
    intro j _
    dsimp only [f]
    rw [intervalIntegral.integral_mul_const,integral_exterior_area_mode j a b ha hab]; ring

/-- Integrating the finite Fourier lower bound across a source annulus
bounds the area of its image. The inverse is assumed univalent there. -/
theorem exterior_annular_area_lower (g : ℂ → ℂ) (hg0 : g 0=1)
    (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hinj : InjOn (inverseFromMultiplier g) {w : ℂ | 1<‖w‖})
    (N : ℕ) (a b : ℝ) (ha : 1< a) (hab : a≤ b) :
    Real.pi*(b^2-a^2+∑ j∈range N, (j+1:ℝ)*‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2*
      (a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1)))) ≤
      (volume (inverseFromMultiplier g '' ((fun z : ℂ => ‖z‖) ⁻¹' Ioo a b))).toReal := by
  classical
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  let V := (fun z : ℂ => ‖z‖) ⁻¹' Icc a b
  let d := fun z : ℂ => exteriorJacobian g z⁻¹
  let f := fun z : ℂ => ‖d z‖^2
  let c := fun j : ℕ => ‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2
  let F := V.piecewise f (fun _ => 0)
  have ha0 := zero_lt_one.trans ha
  have hclosed : IsClosed V := isClosed_Icc.preimage continuous_norm
  have hcomp := (isCompact_closedBall (0:ℂ) b).of_isClosed_subset hclosed
    (show V⊆closedBall 0 b from fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  have hSm : MeasurableSet S := measurableSet_Ioo.preimage continuous_norm.measurable
  have hSV : S ⊆ V := fun _ h => ⟨h.1.le,h.2.le⟩
  have hfc : ContinuousOn f V := by
    intro z hz
    have hzn : 1<‖z‖ := ha.trans_le hz.1
    have hz0 := norm_pos_iff.mp (zero_lt_one.trans hzn)
    have him : z⁻¹∈ball (0:ℂ) 1 := by
      rw [mem_ball,dist_zero_right,norm_inv]; exact (inv_lt_one₀ (zero_lt_one.trans hzn)).mpr hzn
    exact (((exteriorJacobian_analytic g hg _ him).continuousAt.comp
      (continuousAt_inv₀ hz0)).norm.pow 2).continuousWithinAt
  have hFeq : EqOn F f V := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hFc : ContinuousOn F V := hfc.congr hFeq
  have hFm : Measurable F := hfc.measurable_piecewise continuous_const.continuousOn hclosed.measurableSet
  have hFi := hFc.integrableOn_of_subset_isCompact (μ:=volume) hcomp hSm hSV
    ((measure_mono hSV).trans_lt hcomp.measure_lt_top).ne
  have hrad := integral_annulus_circleAverage F hFm a b ha0.le hFi
  have harea : (volume (inverseFromMultiplier g '' S)).toReal=∫ z in S, F z := by
    let D (z : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (d z)).restrictScalars ℝ
    have hd (z : ℂ) (hz : z∈S) : HasFDerivWithinAt (inverseFromMultiplier g) (D z) S z :=
      ((inverseFromMultiplier_hasDerivAt g hg z (ha.trans hz.1)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hD := integral_image_eq_integral_abs_det_fderiv_smul volume hSm hd
      (hinj.mono (fun z hz => ha.trans hz.1)) (fun _ : ℂ => (1:ℝ))
    simp only [D,complex_real_derivative_det,abs_sq,smul_eq_mul,mul_one,setIntegral_const,Measure.real] at hD
    rw [hD]
    exact setIntegral_congr_fun hSm (fun z hz => (hFeq (hSV hz)).symm)
  have hs : {z : ℂ | ‖z - 0‖ ∈ Icc a b} = V := by
    ext z
    simp [V]
  have hav : ContinuousOn (circleAverage F 0) (Icc a b) :=
    ContinuousOn.circleAverage (hs.symm ▸ hFc) (fun t ht => ha0.le.trans ht.1)
  have hmajor : ContinuousOn (fun x : ℝ => 2*Real.pi*x*circleAverage F 0 x) (Icc a b) :=
    (continuous_const.mul continuous_id).continuousOn.mul hav
  have hlower : ContinuousOn (fun x : ℝ => Real.pi*(2*x*(1+
      ∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2))))) (Icc a b) := by
    intro x hx
    have hx0 : x≠0 := (ha0.trans_le hx.1).ne'
    fun_prop
  rw [harea,hrad,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab]
  change Real.pi*(b^2-a^2+∑ j∈range N, (j+1:ℝ)*c j*(a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1)))) ≤ _
  rw [←integral_exterior_modes_sum c N a b ha0 hab,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab (hlower.intervalIntegrable_of_Icc hab)
    (hmajor.intervalIntegrable_of_Icc hab)
  intro x hx
  have hx' : 1< x := ha.trans_le hx.1
  have hav' : circleAverage F 0 x=circleAverage f 0 x := by
    apply circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z‖=x := by simpa only [mem_sphere,dist_zero_right,abs_of_pos (zero_lt_one.trans hx')] using hz
    exact hFeq (by change ‖z‖∈Icc a b; rwa [hz'])
  rw [hav']
  have hmode := exterior_area_circle_lower g hg0 hg x hx' N
  change 1+∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2)) ≤ circleAverage f 0 x at hmode
  have hmul := mul_le_mul_of_nonneg_left hmode
    (show 0≤ 2*Real.pi*x by positivity)
  linarith only [hmul]







/-- The real-linear correction used at the outer boundary of an annulus. -/
def exteriorAreaCorrection (k : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.id - k • Complex.conjLIE.toLinearEquiv.toLinearMap

theorem exteriorAreaCorrection_apply (k z : ℂ) :
    exteriorAreaCorrection k z = z - k * conj z := rfl

theorem exteriorAreaCorrection_det (k : ℂ) :
    LinearMap.det (exteriorAreaCorrection k) = 1 - ‖k‖^2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, Complex.sq_norm]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    exteriorAreaCorrection_apply, Complex.normSq_apply]
  <;> ring

/-- The maximum of the norm of a real-linear map on a polynomial sublevel
set can be bounded on its boundary. Every outward ray reaches that boundary. -/
theorem sublevel_linear_norm_le (p : ℂ[X]) (hn : 0< p.natDegree) (T B : ℝ) (hB : 0≤ B)
    (G : ℂ →ₗ[ℝ] ℂ) (hboundary : ∀ z, ‖p.eval z‖=T → ‖G z‖≤ B)
    (z : ℂ) (hz : ‖p.eval z‖≤ T) : ‖G z‖≤ B := by
  by_cases h : z=0
  · simpa [h] using hB
  have hnorm : Tendsto (fun t : ℝ => ‖t • z‖) atTop atTop := by
    apply Tendsto.congr' _ (tendsto_id.atTop_mul_const (norm_pos_iff.mpr h))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  have ht := p.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp hn) hnorm
  obtain ⟨t,ht1,ht2⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually_ge_atTop T)).exists
  have hcont : Continuous (fun r : ℝ => ‖p.eval (r • z)‖) := by fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht1 hcont.continuousOn
    (show T ∈ Set.Icc _ _ from ⟨by simpa using hz,ht2⟩)
  have hb := hboundary _ he
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])] at hb
  exact (le_mul_of_one_le_left (norm_nonneg _) hs.1).trans hb

/-- The Laurent expansion at infinity through its first negative power,
with a bound uniform on each outer circle. -/
theorem centered_exterior_boundary_remainder (g : ℂ → ℂ) (hga : AnalyticAt ℂ g 0)
    (hg0 : g 0=1) (hg1 : deriv g 0=0) :
    ∃ (a : ℂ) (B : ℝ), 0≤ B ∧ ∀ᶠ R : ℝ in atTop, ∀ w : ℂ, ‖w‖=R →
      ‖inverseFromMultiplier g w-w-a/w‖≤ B/R^2 := by
  obtain ⟨A,hA,hTaylor⟩ := hga.exists_eventuallyEq_sum_add_pow_mul 3
  let a := iteratedDeriv 2 g 0/2
  let B := ‖A 0‖+1
  have hrep : ∀ᶠ t in 𝓝 (0:ℂ), g t=1+a*t^2+t^3*A t ∧ ‖A t‖≤ B := by
    filter_upwards [hTaylor,hA.continuousAt.norm.eventually_le_const
      (show ‖A 0‖< B by dsimp [B]; linarith)] with t ht hb
    refine ⟨?_,hb⟩
    simpa [Finset.sum_range_succ,iteratedDeriv_one,hg0,hg1,a,Nat.factorial_succ,
      mul_comm,mul_left_comm,mul_assoc,div_eq_mul_inv] using ht
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hrep
  refine ⟨a,B,by dsimp [B]; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (ε⁻¹),eventually_gt_atTop (0:ℝ)] with R hR hR0
  intro w hw
  have hw0 : w≠0 := norm_ne_zero_iff.mp (hw.trans_ne hR0.ne')
  have hi : w⁻¹∈ball (0:ℂ) ε := by
    rw [mem_ball,dist_zero_right,norm_inv,hw]
    exact (inv_lt_comm₀ hR0 hε).mpr hR
  obtain ⟨eq,hb⟩ := he hi
  have heq : inverseFromMultiplier g w-w-a/w=A w⁻¹/w^2 := by
    rw [inverseFromMultiplier,eq]
    field_simp [hw0]; ring
  rw [heq,norm_div,norm_pow,hw]
  exact div_le_div_of_nonneg_right hb (sq_nonneg R)

theorem corrected_exterior_boundary_norm (a v w : ℂ) (R B : ℝ) (hR : 1≤ R)
    (hB : 0≤ B) (hw : ‖w‖=R) (he : ‖v-w-a/w‖≤ B/R^2) :
    ‖exteriorAreaCorrection (a/(R:ℂ)^2) v‖ ≤ R+(B+‖a‖*(‖a‖+B))/R^2 := by
  have hpos : 0< R := by linarith
  have hw0 : w≠0 := norm_ne_zero_iff.mp (hw.trans_ne hpos.ne')
  have hr0 : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hk : (a/(R:ℂ)^2)*conj w=a/w := by
    have hp : w*conj w=(R:ℂ)^2 := by simpa [hw] using Complex.mul_conj' w
    field_simp [hr0,hw0]
    linear_combination a*hp
  have hv : ‖v-w‖≤‖a‖+B := by
    have hi := norm_add_le (a/w) (v-w-a/w)
    rw [show a/w+(v-w-a/w)=v-w by ring,norm_div,hw] at hi
    exact hi.trans (add_le_add (div_le_self (norm_nonneg a) hR)
      (he.trans (div_le_self hB (one_le_pow₀ hR))))
  have hdiff : exteriorAreaCorrection (a/(R:ℂ)^2) v-w=
      (v-w-a/w)-(a/(R:ℂ)^2)*conj (v-w) := by
    rw [exteriorAreaCorrection_apply,map_sub,←hk]; ring
  have hi := norm_sub_le (v-w-a/w) ((a/(R:ℂ)^2)*conj (v-w))
  rw [←hdiff,norm_mul,norm_conj,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hpos] at hi
  have hi' := hi.trans (add_le_add he (mul_le_mul_of_nonneg_left hv (by positivity)))
  have htri := norm_add_le w (exteriorAreaCorrection (a/(R:ℂ)^2) v-w)
  rw [add_sub_cancel,hw] at htri
  calc
    _ ≤ R+(B/R^2+‖a‖/R^2*(‖a‖+B)) := htri.trans (add_le_add le_rfl hi')
    _ = _ := by ring

/-- The area of the sublevel set at radius R is at most π(R²+ε) for all
sufficiently large R. The real-linear correction removes the first Laurent
coefficient on the whole boundary, while its determinant differs from one
by order R⁻⁴. -/
theorem polynomial_sublevel_outer_area (p : ℂ[X]) (hp : p.Monic) (hn : 2≤ p.natDegree)
    (hc : IsCentered p) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop, (volume {z : ℂ | ‖p.eval z‖≤ R^p.natDegree}).toReal ≤
      Real.pi*(R^2+ε) := by
  have hnext : p.nextCoeff=0 := by rw [nextCoeff_of_natDegree_pos (by omega : 0 < p.natDegree)]; exact hc
  have hg1 : deriv g 0=0 := by
    rw [(exterior_multiplier_derivative_zero p hp (by omega) g hg0 hga hg).deriv,hnext]; simp
  obtain ⟨a,B,hB,hrest⟩ := centered_exterior_boundary_remainder g
    (hga _ (mem_ball_self zero_lt_one)) hg0 hg1
  let K := B+‖a‖*(‖a‖+B)
  have hK : 0≤ K := by dsimp [K]; positivity
  let U := ‖a‖^2
  let G (t : ℝ) := 2*K*t+K^2*t^4+U*t^2+ε*U*t^4
  have ht : Tendsto (fun R : ℝ => G R⁻¹) atTop (𝓝 0) := by
    have hgc : Continuous G := by dsimp [G]; fun_prop
    simpa [G,Function.comp_def] using hgc.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have hu : Tendsto (fun R : ℝ => U*(R⁻¹)^4) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 4).const_mul U
  filter_upwards [hrest,eventually_gt_atTop (1:ℝ),ht.eventually_lt_const hε,
    hu.eventually_lt_const zero_lt_one] with R hre hR herr hU
  let k := a/(R:ℂ)^2
  let C := R+K/R^2
  have hR0 : 0< R := zero_lt_one.trans hR
  have hC : 0≤ C := by dsimp [C]; positivity
  have hdet : LinearMap.det (exteriorAreaCorrection k)=1-U*(R⁻¹)^4 := by
    rw [exteriorAreaCorrection_det]
    simp only [k,U,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0]
    ring
  have hdetpos : 0< 1-U*(R⁻¹)^4 := by linarith
  have hbd (z : ℂ) (hz : ‖p.eval z‖=R^p.natDegree) : ‖exteriorAreaCorrection k z‖≤ C := by
    have hz' : z∈{z : ℂ | ‖p.eval z‖=R^p.natDegree} := hz
    rw [exterior_inverse_level_image p (by omega) _ (inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg)
      (inverseFromMultiplier_power p g hg) R hR] at hz'
    obtain ⟨w,hw,rfl⟩ := hz'
    have hw' : ‖w‖=R := by simpa only [mem_sphere,dist_zero_right] using hw
    exact corrected_exterior_boundary_norm a _ w R B hR.le hB hw' (hre w hw')
  have hsub : {z : ℂ | ‖p.eval z‖≤ R^p.natDegree} ⊆ exteriorAreaCorrection k ⁻¹' closedBall 0 C :=
    fun z hz => mem_closedBall_zero_iff.mpr (sublevel_linear_norm_le p (by omega) _ C hC _ hbd z hz)
  have hb := measure_mono (μ:=volume) hsub
  rw [volume.addHaar_preimage_linearMap (hdet ▸ hdetpos.ne') _, hdet,
    abs_of_pos (inv_pos.mpr hdetpos),Complex.volume_closedBall] at hb
  have hreal := ENNReal.toReal_mono (by finiteness) hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_real_pi,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hdetpos.le),ENNReal.toReal_ofReal hC] at hreal
  have hnum : C^2 ≤ (R^2+ε)*(1-U*(R⁻¹)^4) := by
    have heq : C^2-(R^2+ε)*(1-U*(R⁻¹)^4)=G R⁻¹-ε := by
      dsimp only [C,G]; field_simp [hR0.ne']; ring
    linarith only [heq,herr]
  apply hreal.trans
  have hfrac := (div_le_iff₀ hdetpos).mpr hnum
  calc
    _ = Real.pi*(C^2/(1-U*(R⁻¹)^4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfrac Real.pi_pos.le






/-- The exterior area inequality for the normalized inverse used in the
lemniscate comparison. The coefficient of order j+2 of g is the coefficient
of w^(-(j+1)) in the Laurent series of w*g(1/w). -/
theorem polynomial_exterior_area_bound (p : ℂ[X]) (hp : p.Monic) (hn : 2≤ p.natDegree)
    (hc : IsCentered p) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hgp : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (N : ℕ) :
    ∑ j∈range N, (j+1:ℝ)*‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2 ≤ 1 := by
  let c := fun j : ℕ => (j+1:ℝ)*‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2
  let T := fun t : ℝ => ∑ j∈range N, c j * t^(2*(j+1))
  have hTc : Continuous T := continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_id.pow _))
  have hT0 : T 0=0 := by simp [T]
  have hT1 : T 1=∑ j∈range N, c j := by simp [T]
  have hinj := inverseFromMultiplier_injOn p hp hn hcv g hg0 hg hgp
  have hpos (a : ℝ) (ha : 1< a) : T a⁻¹≤ a^2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hlim := ((hTc.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))).const_add (a^2+ε)
    rw [hT0,add_zero] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [polynomial_sublevel_outer_area p hp hn hc hcv g hg0 hg hgp ε hε,
      eventually_ge_atTop a] with R hvol haR
    let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a R
    let V := {z : ℂ | ‖p.eval z‖≤ R^p.natDegree}
    have hcompact : IsCompact V := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp (by omega))).isCompact_preimage
      (isCompact_closedBall (0:ℂ) (R^p.natDegree)) |>.of_isClosed_subset
      (isClosed_le p.continuous.norm continuous_const)
      (fun z hz => mem_closedBall_zero_iff.mpr hz)
    have hsub : inverseFromMultiplier g '' S ⊆ V := by
      rintro _ ⟨z,hz,rfl⟩
      change ‖p.eval (inverseFromMultiplier g z)‖≤ R^p.natDegree
      rw [inverseFromMultiplier_power p g hgp z (ha.trans hz.1),norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hz.2.le _
    have h := (exterior_annular_area_lower g hg0 hg hinj N a R ha haR).trans
      ((ENNReal.toReal_mono hcompact.measure_lt_top.ne (measure_mono (μ:=volume) hsub)).trans hvol)
    have hsum : (∑ j∈range N, c j*(a⁻¹^(2*(j+1))-R⁻¹^(2*(j+1)))) = T a⁻¹-T R⁻¹ := by
      simp only [T,mul_sub,Finset.sum_sub_distrib]
    change Real.pi*(R^2-a^2+∑ j∈range N, c j*(a⁻¹^(2*(j+1))-R⁻¹^(2*(j+1)))) ≤ _ at h
    rw [hsum] at h
    have h' := (mul_le_mul_iff_right₀ Real.pi_pos).mp h
    change T a⁻¹≤ a^2+ε+T R⁻¹
    linarith only [h']
  have hlimleft : Tendsto (fun a : ℝ => T a⁻¹) (𝓝[>] (1:ℝ)) (𝓝 (T 1)) := by
    have hi : ContinuousAt (fun a : ℝ => T a⁻¹) 1 := hTc.continuousAt.comp (continuousAt_inv₀ one_ne_zero)
    simpa using hi.tendsto.mono_left nhdsWithin_le_nhds
  have hlimright : Tendsto (fun a : ℝ => a^2) (𝓝[>] (1:ℝ)) (𝓝 1) := by
    have hs : Continuous (fun a : ℝ => a^2) := by fun_prop
    simpa only [one_pow] using (hs.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  change (∑ j∈range N, c j) ≤ 1
  rw [←hT1]
  exact le_of_tendsto_of_tendsto hlimleft hlimright
    (Filter.mem_of_superset self_mem_nhdsWithin (fun a ha => hpos a ha))


theorem unit_disk_mul_mem {a t : ℂ} (ha : ‖a‖≤ 1) (ht : t∈ball (0:ℂ) 1) :
    a*t∈ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right] at ht ⊢
  rw [norm_mul]
  simpa only [one_mul] using mul_lt_mul' ha ht (norm_nonneg _) (by norm_num : (0:ℝ)< 1)

theorem iteratedDeriv_unit_disk_dilation (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball (0:ℂ) 1)) (a : ℂ) (ha : ‖a‖≤ 1) (j : ℕ) :
    iteratedDeriv j (fun t => f (a*t)) 0 = a^j * iteratedDeriv j f 0 := by
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hdiff : ContDiffOn ℂ j f (ball (0:ℂ) 1) :=
    fun t ht => (hf t ht).contDiffAt.contDiffWithinAt
  have hh := iteratedDerivWithin_comp_const_smul h0 isOpen_ball.uniqueDiffOn hdiff a
    (fun _ ht => unit_disk_mul_mem ha ht)
  rw [mul_zero, iteratedDerivWithin_of_isOpen isOpen_ball h0,
    iteratedDerivWithin_of_isOpen isOpen_ball h0] at hh
  exact hh








/-- Homogenization respects composition when the outer variable is
given weight equal to the degree of the inner polynomial. -/
theorem homogenized_comp_eval (p Q : ℂ[X]) (hp : p.Monic) (hQ : Q.Monic)
    (hn : 0 < p.natDegree) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial (Q.comp p)) t y =
    bivariateEval (homogenizedPolynomial Q) (t^p.natDegree)
      (bivariateEval (homogenizedPolynomial p) t y) := by
  by_cases ht : t = 0
  · subst t
    rw [zero_pow hn.ne', homogenizedPolynomial_eval_zero p hp,
      homogenizedPolynomial_eval_zero Q hQ,
      homogenizedPolynomial_eval_zero _ (hQ.comp hp hn.ne'), natDegree_comp,
      Nat.mul_comm Q.natDegree p.natDegree, pow_mul]
  · rw [homogenizedPolynomial_eval_nonzero _ _ _ ht,
      homogenizedPolynomial_eval_nonzero _ _ _ (pow_ne_zero _ ht),
      homogenizedPolynomial_eval_nonzero _ _ _ ht, eval_comp, natDegree_comp,
      Nat.mul_comm Q.natDegree p.natDegree, pow_mul,
      mul_div_cancel_left₀ _ (pow_ne_zero _ ht)]

/-- Composing on the target preserves centering when the inner degree
is at least two. The terms below the leading term of the outer
polynomial contribute at least two degrees below the leading term
of the composite. -/
theorem centered_target_composition (p Q : ℂ[X]) (hp : p.Monic) (hQ : Q.Monic)
    (hn : 2 ≤ p.natDegree) (hm : 0 < Q.natDegree) (hc : IsCentered p) :
    IsCentered (Q.comp p) := by
  have htop : Q.eraseLead + X^Q.natDegree = Q := by
    simpa only [hQ.leadingCoeff, C_1, one_mul] using Q.eraseLead_add_C_mul_X_pow
  have hcomp : Q.comp p = Q.eraseLead.comp p + p^Q.natDegree := by
    conv_lhs => rw [← htop]
    rw [add_comp, pow_comp, X_comp]
  have hgap : (Q.eraseLead.comp p).natDegree < Q.natDegree*p.natDegree-1 := by
    rw [natDegree_comp]
    have hprev := Nat.mul_le_mul_right p.natDegree Q.eraseLead_natDegree_le
    have hprod : (Q.natDegree-1)*p.natDegree+p.natDegree =
        Q.natDegree*p.natDegree := by
      rw [← Nat.succ_mul, show (Q.natDegree-1).succ = Q.natDegree by omega]
    omega
  have hnext : p.nextCoeff = 0 := (nextCoeff_of_natDegree_pos (by omega)).trans hc
  unfold IsCentered
  rw [natDegree_comp, hcomp, coeff_add, coeff_eq_zero_of_natDegree_lt hgap, zero_add,
    ← natDegree_pow p Q.natDegree,
    ← nextCoeff_of_natDegree_pos (by rw [natDegree_pow]; exact Nat.mul_pos hm (by omega)),
    hp.nextCoeff_pow, hnext, nsmul_zero]

/-- All inverse coefficients of orders strictly below the inner degree
are preserved under monic target composition. The two normalized
inverse multipliers need only exist near zero. -/
theorem exterior_multiplier_composition_coeff (p Q : ℂ[X])
    (hp : p.Monic) (hQ : Q.Monic) (hn : 0 < p.natDegree) (hm : 0 < Q.natDegree)
    (g k : ℂ → ℂ) (hg0 : g 0 = 1) (hk0 : k 0 = 1)
    (hga : AnalyticAt ℂ g 0) (hka : AnalyticAt ℂ k 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hk : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial (Q.comp p)) t (k t) = 1)
    {j : ℕ} (hj : j < p.natDegree) :
    PowerSeries.coeff j (analyticTaylorSeries g) =
      PowerSeries.coeff j (analyticTaylorSeries k) := by
  obtain ⟨D, hDa, hD0, hD⟩ := bivariate_analytic_divided_difference
    (homogenizedPolynomial (Q.comp p)) g k hga hka (hg0.trans hk0.symm)
  rw [hg0, homogenizedPolynomial_partial_y_origin _ (hQ.comp hp hn.ne'), natDegree_comp] at hD0
  have hDne : D 0 ≠ 0 := hD0 ▸ Nat.cast_ne_zero.mpr (Nat.mul_pos hm hn).ne'
  let B : ℂ → ℂ := fun t => Q.reverse.divX.eval (t^p.natDegree)
  have hB : AnalyticAt ℂ B 0 :=
    (AnalyticOnNhd.eval_polynomial Q.reverse.divX _ (Set.mem_univ _)).comp (analyticAt_id.pow _)
  have hQ0 : Q.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse, hQ.leadingCoeff]
  have hrev (t : ℂ) : Q.reverse.eval (t^p.natDegree) =
      t^p.natDegree * B t + 1 := by
    have he := congrArg (fun q : ℂ[X] => q.eval (t^p.natDegree)) Q.reverse.X_mul_divX_add
    simpa only [eval_add, eval_mul, eval_X, eval_C, hQ0] using he.symm
  have he : (fun t => g t-k t) =ᶠ[𝓝 (0:ℂ)] (fun t => t^p.natDegree*(B t/D t)) := by
    filter_upwards [hg, hk, hDa.continuousAt.eventually_ne hDne] with t hg' hk' hdt
    have hd := hD t
    rw [hk', homogenized_comp_eval p Q hp hQ hn, hg', homogenizedPolynomial_eval_one Q hQ,
      hrev] at hd
    rw [← mul_div_assoc, eq_div_iff hdt]
    linear_combination -hd
  have hs := analyticTaylorSeries_congr _ _ he
  rw [analyticTaylorSeries_sub g k hga hka,
    analyticTaylorSeries_mul (fun t : ℂ => t^p.natDegree) (fun t => B t/D t)
      (analyticAt_id.pow _) (hB.div hDa hDne),
    analyticTaylorSeries_pow (fun t : ℂ => t) analyticAt_id, analyticTaylorSeries_id] at hs
  have h := congrArg (PowerSeries.coeff j) hs
  simpa only [map_sub, PowerSeries.coeff_X_pow_mul', if_neg (Nat.not_le_of_lt hj),
    sub_eq_zero] using h







/-- Apply the polynomial exterior area theorem after a monic change of
target. If the critical values of the composite fit in the disk of
radius `a^(m*n)`, this controls the inverse coefficients of the original
polynomial through order `n-1`. Here `m` and `n` are the outer and inner
degrees, respectively. -/
theorem exterior_area_of_target_composition (p Q : ℂ[X])
    (hp : p.Monic) (hQ : Q.Monic) (hn : 2 ≤ p.natDegree) (hm : 0 < Q.natDegree)
    (hc : IsCentered p) (a : ℝ) (ha : 0< a) (ha1 : a≤ 1)
    (hcv : ∀ ζ, IsCriticalPoint (Q.comp p) ζ →
      ‖(Q.comp p).eval ζ‖ ≤ a^(Q.natDegree*p.natDegree))
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticAt ℂ g 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (N : ℕ) (hN : N+1 < p.natDegree) :
    ∑ j∈range N, (j+1:ℝ)*(‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖/a^(j+2))^2 ≤ 1 := by
  let D := Q.comp p
  let q := affineNormalizedPolynomial D (a:ℂ) 0
  have ha₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha_norm : ‖(a:ℂ)‖=a := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have hd : D.natDegree = Q.natDegree * p.natDegree := natDegree_comp
  have hD : D.Monic := hQ.comp hp (by omega)
  have hdq : q.natDegree=D.natDegree := affineNormalizedPolynomial_natDegree D _ _ ha₀
  have hq : q.Monic := affineNormalizedPolynomial_monic D hD _ _ ha₀
  have hqn : 2 ≤ q.natDegree := by rw [hdq, hd]; nlinarith
  have hcq : IsCentered q := affineNormalizedPolynomial_centered_zero D
    (centered_target_composition p Q hp hQ hn hm hc) _ ha₀
  have hv (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : ‖q.eval ζ‖ ≤ 1 := by
    have hz := (affineNormalizedPolynomial_critical D (a:ℂ) 0 ζ ha₀).mp hζ
    rw [add_zero] at hz
    change ‖(affineNormalizedPolynomial D (a:ℂ) 0).eval ζ‖ ≤ 1
    rw [affineNormalizedPolynomial_eval, add_zero, norm_mul, norm_inv, norm_pow, ha_norm,
      ← div_eq_inv_mul, div_le_one (pow_pos ha _), hd]
    exact hcv _ hz
  obtain ⟨gq,hgq0,hgqa,hgq⟩ := exists_exterior_multiplier_on_unitDisk q hq hqn hv
  let k : ℂ → ℂ := fun t => gq ((a:ℂ)*t)
  have hk0 : k 0=1 := by simp [k,hgq0]
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have has : ‖(a:ℂ)‖≤ 1 := ha_norm.le.trans ha1
  have hka : AnalyticAt ℂ k 0 :=
    (hgqa _ (unit_disk_mul_mem has h0)).comp (analyticAt_const.mul analyticAt_id)
  have hk : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial D) t (k t)=1 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    by_cases ht₀ : t=0
    · simp [ht₀,hk0,homogenizedPolynomial_eval_zero D hD]
    have he := hgq ((a:ℂ)*t) (unit_disk_mul_mem has ht)
    rw [homogenizedPolynomial_eval_nonzero _ _ _ (mul_ne_zero ha₀ ht₀),hdq] at he
    change ((a:ℂ)*t)^D.natDegree*(affineNormalizedPolynomial D (a:ℂ) 0).eval
      (gq ((a:ℂ)*t)/((a:ℂ)*t))=1 at he
    rw [affineNormalizedPolynomial_eval,add_zero,mul_pow] at he
    have e : (a:ℂ)*(gq ((a:ℂ)*t)/((a:ℂ)*t))=k t/t := by dsimp only [k]; field_simp
    rw [e] at he
    rw [homogenizedPolynomial_eval_nonzero _ _ _ ht₀]
    convert he using 1
    field_simp
  have hcoeff (j : ℕ) (hj : j< p.natDegree) :
      ‖PowerSeries.coeff j (analyticTaylorSeries g)‖/a^j =
      ‖PowerSeries.coeff j (analyticTaylorSeries gq)‖ := by
    rw [exterior_multiplier_composition_coeff p Q hp hQ (by omega) hm g k
      hg0 hk0 hga hka hg hk hj]
    have he : PowerSeries.coeff j (analyticTaylorSeries k) =
        (a:ℂ)^j*PowerSeries.coeff j (analyticTaylorSeries gq) := by
      rw [analyticTaylorSeries_coeff,analyticTaylorSeries_coeff]
      dsimp only [k]
      rw [iteratedDeriv_unit_disk_dilation gq hgqa (a:ℂ) has j]
      ring
    rw [he,norm_mul,norm_pow,ha_norm,mul_div_cancel_left₀ _ (pow_ne_zero _ ha.ne')]
  calc
    _ = ∑ j∈range N, (j+1:ℝ)*‖PowerSeries.coeff (j+2) (analyticTaylorSeries gq)‖^2 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [hcoeff (j+2) (by omega)]
    _ ≤ 1 := polynomial_exterior_area_bound q hq hqn hcq hv gq hgq0 hgqa hgq N






private def shiftedSquare (c : ℂ) : ℂ[X] := X^2 - C c

private theorem shiftedSquare_monic (c : ℂ) : (shiftedSquare c).Monic :=
  monic_X_pow_sub_C c (by decide)

private theorem shiftedSquare_degree (c : ℂ) : (shiftedSquare c).natDegree = 2 :=
  natDegree_X_pow_sub_C

private theorem shiftedSquare_eval (c z : ℂ) : (shiftedSquare c).eval z = z^2-c := by
  simp [shiftedSquare]

private theorem shiftedSquare_critical (c z : ℂ) (h : (shiftedSquare c).derivative.eval z = 0) :
    z=0 := by
  simpa [shiftedSquare,derivative_pow] using h

private def chebyshevFourMonic : ℂ[X] :=
  (shiftedSquare (1/8)).comp (shiftedSquare (1/2))

/-- The monic polynomial obtained by dividing the eighth Chebyshev polynomial by 128. -/
private def chebyshevEightMonic : ℂ[X] :=
  (shiftedSquare (1/128)).comp chebyshevFourMonic

private theorem chebyshevEight_monic_degree :
    chebyshevEightMonic.Monic ∧ chebyshevEightMonic.natDegree=8 := by
  have hd : chebyshevFourMonic.natDegree=4 := by
    norm_num [chebyshevFourMonic,natDegree_comp,shiftedSquare_degree]
  have hm : chebyshevFourMonic.Monic :=
    (shiftedSquare_monic _).comp (shiftedSquare_monic _) (by rw [shiftedSquare_degree]; decide)
  exact ⟨(shiftedSquare_monic _).comp hm (by omega),
    by norm_num [chebyshevEightMonic,natDegree_comp,shiftedSquare_degree,hd]⟩

private theorem chebyshevEight_critical_bound (z : ℂ)
    (h : chebyshevEightMonic.derivative.eval z=0) : ‖chebyshevEightMonic.eval z‖≤ 1/128 := by
  rw [chebyshevEightMonic,derivative_comp,eval_mul,eval_comp] at h
  have hz : z=0 ∨ (shiftedSquare (1/2)).eval z=0 ∨ chebyshevFourMonic.eval z=0 := by
    rcases mul_eq_zero.mp h with h | h
    · rw [chebyshevFourMonic,derivative_comp,eval_mul,eval_comp] at h
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (shiftedSquare_critical _ _ h)
      · exact Or.inr (Or.inl (shiftedSquare_critical _ _ h))
    · exact Or.inr (Or.inr (shiftedSquare_critical _ _ h))
  rcases hz with rfl | h₂ | h₄
  · norm_num [chebyshevEightMonic,chebyshevFourMonic,eval_comp,shiftedSquare_eval,norm_div]
  · rw [chebyshevEightMonic,eval_comp,chebyshevFourMonic,eval_comp,h₂]
    norm_num [shiftedSquare_eval,norm_div]
  · rw [chebyshevEightMonic,eval_comp,h₄]
    norm_num [shiftedSquare_eval,norm_div]

private def doubleAngle (z : ℂ) : ℂ := 2*z^2-1

private theorem doubleAngle_error (z : ℂ) (r e : ℝ)
    (hr : |r|≤ 1) (he : 0≤ e) (hz : ‖z-(r:ℂ)‖≤ e) :
    |2*r^2-1|≤ 1 ∧
      ‖doubleAngle z-((2*r^2-1:ℝ):ℂ)‖≤ 2*e*(2+e) := by
  have hr₂ := mul_self_le_mul_self (abs_nonneg r) hr
  rw [←sq, sq_abs] at hr₂
  have hzn : ‖z‖≤ e+1 := calc
    ‖z‖ ≤ ‖z-(r:ℂ)‖ + ‖(r:ℂ)‖ := by rw [add_comm]; exact norm_le_insert' z (r:ℂ)
    _ ≤ e+1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using add_le_add hz hr
  have hplus : ‖z+(r:ℂ)‖≤ 2+e := calc
    ‖z+(r:ℂ)‖ ≤ ‖z‖+‖(r:ℂ)‖ := norm_add_le _ _
    _ ≤ 2+e := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith
  refine ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg r],by nlinarith⟩,?_⟩
  have hid : doubleAngle z-((2*r^2-1:ℝ):ℂ) = 2*(z-(r:ℂ))*(z+(r:ℂ)) := by
    push_cast
    unfold doubleAngle
    ring
  rw [hid,norm_mul,norm_mul,Complex.norm_ofNat]
  gcongr

private theorem mobius_imaginary_real_distance (τ r : ℝ) (ht : 0≤τ) (hr : |r|≤ 1) :
    ‖mobius ((τ:ℂ)*I) (r:ℂ)-(r:ℂ)‖≤τ := by
  let z := mobius ((τ:ℂ)*I) (r:ℂ)
  have hid : z-(r:ℂ)=(τ:ℂ)*I*(r:ℂ)*z := by
    have hden : z*(1-(τ:ℂ)*I*(r:ℂ))=(r:ℂ) :=
      div_mul_cancel₀ _ (imaginary_mobius_real_no_pole τ r)
    linear_combination hden
  change ‖z-(r:ℂ)‖≤τ
  have hz : ‖z‖≤ 1 := (norm_mobius_imaginary_real_le τ r).trans hr
  rw [hid,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  calc
    τ * |r| * ‖z‖ ≤ τ*1*1 := by gcongr
    _ = τ := by ring

private theorem chebyshevEight_moved_bound (τ r : ℝ) (ht : 0≤τ) (ht₁ : τ≤ 1/100)
    (hr : |r|≤ 1) : ‖chebyshevEightMonic.eval (mobius ((τ:ℂ)*I) (r:ℂ))‖≤ 1/64 := by
  let z := mobius ((τ:ℂ)*I) (r:ℂ)
  have he₀ : ‖z-(r:ℂ)‖≤ 1/100 := (mobius_imaginary_real_distance τ r ht hr).trans ht₁
  obtain ⟨hr₂,he₂⟩ := doubleAngle_error z r (1/100) hr (by norm_num) he₀
  obtain ⟨hr₄,he₄⟩ := doubleAngle_error (doubleAngle z) _ (1/24) hr₂ (by norm_num)
    (he₂.trans (by norm_num))
  obtain ⟨hr₈,he₈⟩ := doubleAngle_error (doubleAngle (doubleAngle z)) _ (1/5) hr₄ (by norm_num)
    (he₄.trans (by norm_num))
  let y : ℂ := doubleAngle (doubleAngle (doubleAngle z))
  have hy : ‖y‖≤ 2 := by
    have ht := norm_le_insert' y (((2*(2*(2*r^2-1)^2-1)^2-1:ℝ)):ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at ht
    dsimp only [y] at ht ⊢
    linarith only [ht,hr₈,he₈]
  change ‖chebyshevEightMonic.eval z‖≤ 1/64
  have hid : chebyshevEightMonic.eval z = y/128 := by
    simp only [chebyshevEightMonic,chebyshevFourMonic,eval_comp,shiftedSquare_eval,y,doubleAngle]
    ring
  rw [hid,norm_div,Complex.norm_ofNat]
  linarith

/-- On the image of the real unit interval under the imaginary Möbius
flow, a degree-eight Chebyshev polynomial bounds the exterior inverse
coefficients on the scale 3/5 for all parameters up to 1/100. -/
theorem moved_interval_exterior_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤ p.natDegree) (hc : IsCentered p) (τ : ℝ) (ht : 0≤τ) (ht₁ : τ≤ 1/100)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤ 1 ∧
      p.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ))
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticAt ℂ g 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (N : ℕ) (hN : N+1< p.natDegree) :
    let a := (3/5:ℝ)^((p.natDegree:ℝ)⁻¹)
    ∑ j∈range N, (j+1:ℝ)*(‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖/a^(j+2))^2 ≤ 1 := by
  let Q := chebyshevEightMonic
  obtain ⟨hQ,hdQ⟩ := chebyshevEight_monic_degree
  let a := (3/5:ℝ)^((p.natDegree:ℝ)⁻¹)
  have han : a^p.natDegree=3/5 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  apply exterior_area_of_target_composition p Q hp hQ hn (by dsimp [Q]; omega) hc a
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity))
    _ g hg0 hga hg N hN
  intro ζ hζ
  rw [Nat.mul_comm Q.natDegree p.natDegree,pow_mul,han,show Q.natDegree=8 from hdQ]
  change ((Q.comp p).derivative.eval ζ)=0 at hζ
  rw [derivative_comp,eval_mul,eval_comp] at hζ
  rw [eval_comp]
  rcases mul_eq_zero.mp hζ with hζ | hζ
  · obtain ⟨r,hr,hrv⟩ := hcv ζ hζ
    rw [hrv]
    exact (chebyshevEight_moved_bound τ r ht ht₁ hr).trans (by norm_num)
  · exact (chebyshevEight_critical_bound _ hζ).trans (by norm_num)








def monicIteratedDerivative (F : ℂ[X]) (k : ℕ) : ℂ[X] :=
  C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F

theorem iterated_derivative_top_coeff (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, hF.coeff_natDegree,
    nsmul_eq_mul, mul_one]

theorem monicIteratedDerivative_natDegree (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (monicIteratedDerivative F k).natDegree = F.natDegree-k := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, natDegree_C_mul (inv_ne_zero hc)]
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
  rw [iterated_derivative_top_coeff F hF k hk]
  exact hc

theorem monicIteratedDerivative_monic (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) : (monicIteratedDerivative F k).Monic := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  change (monicIteratedDerivative F k).leadingCoeff = 1
  rw [← coeff_natDegree, monicIteratedDerivative_natDegree F hF k hk,
    monicIteratedDerivative, coeff_C_mul, iterated_derivative_top_coeff F hF k hk,
    inv_mul_cancel₀ hc]

theorem monicIteratedDerivative_centered (F : ℂ[X]) (hF : F.Monic)
    (hcenter : IsCentered F) (k : ℕ) (hk : k < F.natDegree) :
    IsCentered (monicIteratedDerivative F k) := by
  change (monicIteratedDerivative F k).coeff ((monicIteratedDerivative F k).natDegree-1) = 0
  rw [monicIteratedDerivative_natDegree F hF k hk.le,
    monicIteratedDerivative, coeff_C_mul, coeff_iterate_derivative,
    show F.natDegree-k-1+k = F.natDegree-1 by omega]
  change F.coeff (F.natDegree-1) = 0 at hcenter
  rw [hcenter, smul_zero, mul_zero]

theorem monicIteratedDerivative_identity (F : ℂ[X]) (k : ℕ) (hk : k ≤ F.natDegree) :
    derivative^[k] F = C (F.natDegree.descFactorial k : ℂ)*monicIteratedDerivative F k := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]


theorem exists_root_enumeration (P : ℂ[X]) :
    ∃ ξ : Fin P.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ) = P.roots := by
  let L := P.roots.toList
  have hl : L.length = P.natDegree := by
    simp only [L, Multiset.length_toList, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  let ξ : Fin P.natDegree → ℂ := fun i => L.get (Fin.cast hl.symm i)
  refine ⟨ξ, ?_⟩
  have he : List.ofFn ξ = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [ξ, List.get_eq_getElem]
  rw [he]
  exact Multiset.coe_toList _

theorem root_enumeration_eval_eq_zero (P : ℂ[X]) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) (j : Fin m) : P.eval (ξ j) = 0 := by
  apply Polynomial.isRoot_of_mem_roots
  rw [← hξ]
  simp only [Multiset.mem_coe, List.mem_ofFn]
  exact ⟨j, rfl⟩







/-- Descending coefficients extended by zero beyond the constant term. -/
def descendingCoeff (P : ℂ[X]) (m j : ℕ) : ℂ :=
  if j≤ m then P.coeff (m-j) else 0

private theorem descendingCoeff_eq_esymm (P : ℂ[X]) (hp : P.Monic)
    (m : ℕ) (hd : P.natDegree=m) (j : ℕ) :
    descendingCoeff P m j = (-1:ℂ)^j * P.roots.esymm j := by
  by_cases hj : j≤ m
  · subst m
    rw [descendingCoeff,if_pos hj,
      Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P) (Nat.sub_le _ _),
      Nat.sub_sub_self hj,hp.leadingCoeff,one_mul]
  · have hcard := (IsAlgClosed.splits P).natDegree_eq_card_roots
    rw [descendingCoeff,if_neg hj,Multiset.esymm,Multiset.powersetCard_eq_empty j (by omega : P.roots.card < j),Multiset.map_zero,Multiset.sum_zero,mul_zero]

/-- Newton's recurrence before taking norms. It includes powers above
the degree and counts every complex root with its multiplicity. -/
theorem signed_root_power_sum (P : ℂ[X]) (hp : P.Monic) (m : ℕ) (hd : P.natDegree=m)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots) (k : ℕ) (hk : 0< k) :
    (∑ i, ξ i^k) = -(k:ℂ)*descendingCoeff P m k -
      ∑ j∈range (k-1), descendingCoeff P m (j+1)*(∑ i, ξ i^(k-(j+1))) := by
  classical
  have h := congrArg (fun q => (MvPolynomial.aeval ξ) q)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) ℂ k hk)
  simp only [MvPolynomial.psum,map_mul,map_sum,map_natCast,map_pow,map_neg,map_one,map_sub,
    MvPolynomial.aeval_esymm_eq_multiset_esymm,Fin.univ_val_map,hξ,MvPolynomial.aeval_X] at h
  rw [h]
  have hlead : (-1:ℂ)^(k+1)*k*P.roots.esymm k= -(k:ℂ)*descendingCoeff P m k := by
    rw [descendingCoeff_eq_esymm P hp m hd k,pow_succ]
    ring
  rw [hlead]
  congr 1
  simp only [sum_filter,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    Set.mem_Ioo,lt_irrefl,and_false,ite_false,add_zero]
  conv_lhs => rw [show k=(k-1)+1 by omega,sum_range_succ']
  simp only [lt_irrefl,false_and,ite_false,add_zero,Nat.sub_add_cancel (by omega : 1≤ k)]
  apply sum_congr rfl
  intro j hj
  have hpos : 0< j+1 := by omega
  have hlt : j+1< k := by have := mem_range.mp hj; omega
  simp only [hpos,hlt,and_self,ite_true,descendingCoeff_eq_esymm P hp m hd]

/-- For critical-point power sums the descending coefficients in Newton's
identities are the coefficients of the monic first derivative. -/
def criticalNewtonCoeff (p : ℂ[X]) (n k : ℕ) : ℂ :=
  ((n-k:ℕ):ℂ)/(n:ℂ)*p.coeff (n-k)

theorem descendingCoeff_monic_derivative (p : ℂ[X]) (n : ℕ) (hn : 0< n)
    (hd : p.natDegree=n) (k : ℕ) :
    descendingCoeff (monicIteratedDerivative p 1) (n-1) k = criticalNewtonCoeff p n k := by
  by_cases hk : k≤ n-1
  · simp only [descendingCoeff,if_pos hk,criticalNewtonCoeff,monicIteratedDerivative,hd,
      Nat.descFactorial_one,Function.iterate_one,coeff_C_mul,coeff_derivative,
      ←Nat.cast_succ,show (n-1-k).succ=n-k by omega,show n-1-k+1=n-k by omega,div_eq_mul_inv]
    ring
  · simp [descendingCoeff,hk,criticalNewtonCoeff,Nat.sub_eq_zero_of_le (by omega : n≤ k)]


theorem eval_sub_constant_at_critical_point (F : ℂ[X]) (n : ℕ) (hn : 0< n)
    (hdeg : F.natDegree≤ n) (z : ℂ) (hz : F.derivative.eval z=0) :
    F.eval z-F.coeff 0 =
      ∑ j∈range (n-1), (1-((j+1:ℕ):ℂ)/(n:ℂ))*F.coeff (j+1)*z^(j+1) := by
  let P := F-C (F.coeff 0)-C (n:ℂ)⁻¹*X*F.derivative
  have hPn : P.natDegree≤ n := by
    apply (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_sub_le _ _).trans (max_le hdeg (by simp))
    · apply natDegree_mul_le.trans
      have hX := natDegree_C_mul_le (n:ℂ)⁻¹ (X:ℂ[X])
      have hD := (natDegree_derivative_le F).trans (Nat.sub_le_sub_right hdeg 1)
      rw [natDegree_X] at hX
      omega
  have h₀ : P.coeff 0=0 := by
    simp only [P,coeff_sub,coeff_C_zero,sub_self,mul_assoc,coeff_C_mul,coeff_X_mul_zero,mul_zero]
  have hpos (j : ℕ) : P.coeff (j+1)=(1-((j+1:ℕ):ℂ)/(n:ℂ))*F.coeff (j+1) := by
    simp only [P,coeff_sub,coeff_C_succ,sub_zero,mul_assoc,coeff_C_mul,coeff_X_mul,
      coeff_derivative,Nat.cast_succ,div_eq_mul_inv]
    ring
  have hn₀ : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have htop : P.coeff n=0 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change n=a+1 at ha
    rw [ha,hpos,←ha,div_self hn₀,sub_self,zero_mul]
  have he := Polynomial.eval_eq_sum_range' (p:=P) (hPn.trans_lt (Nat.lt_succ_self n)) z
  rw [sum_range_succ,htop,zero_mul,add_zero,show n=n-1+1 by omega,sum_range_succ',h₀,zero_mul,add_zero] at he
  simp only [hpos] at he
  simpa only [P,eval_sub,eval_C,eval_mul,hz,mul_zero,sub_zero] using he



theorem polynomial_sample_power_sums {m : ℕ} (ξ v : Fin m → ℂ)
    (s : Finset ℕ) (b : ℕ → ℂ) (hv : ∀ i, v i=∑ j∈s, b j*ξ i^j) :
    (∑ i, v i) = (∑ j∈s, b j*(∑ i, ξ i^j)) ∧
    (∑ i, (v i)^2) = ∑ j∈s, ∑ k∈s, (b j*b k)*(∑ i, ξ i^(j+k)) := by
  constructor
  ·
    simp only [hv,mul_sum]
    rw [sum_comm]
  · have he (i : Fin m) : (v i)^2 = ∑ j∈s, ∑ k∈s, (b j*b k)*ξ i^(j+k) := by
      rw [hv,sq,sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [pow_add]; ring
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]



/-- The coefficient left at order j after subtracting z F'(z)/n. -/
def reducedCriticalCoeff (F : ℂ[X]) (n j : ℕ) : ℂ :=
  (1-(j:ℂ)/(n:ℂ))*F.coeff j

theorem critical_value_as_reduced_sum (F : ℂ[X]) {n : ℕ} (hn : 0< n) (hd : F.natDegree=n)
    (ζ : ℂ) (hζ : IsCriticalPoint F ζ) :
    F.eval ζ-F.coeff 0 = ∑ j∈Ico 1 n, reducedCriticalCoeff F n j * ζ^j := by
  rw [sum_Ico_eq_sum_range]
  simpa only [reducedCriticalCoeff,Nat.add_comm 1] using
    eval_sub_constant_at_critical_point F n hn hd.le ζ hζ







theorem taylor_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i, AnalyticAt ℂ (f i) 0) :
    analyticTaylorSeries (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, analyticTaylorSeries (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [analyticTaylorSeries_add (f i) (fun z => ∑ j ∈ s, f j z) (h i)
      (Finset.analyticAt_fun_sum _ (fun j _ => h j)), ih]

/-- Taylor coefficients of the two equations defining the exterior multiplier
and its Jacobian.  All degrees use the same normalization at infinity. -/
theorem exterior_inverse_jet_equations (p : ℂ[X]) (n : ℕ) (hp : p.Monic)
    (hd : p.natDegree=n) (hn : 0< n) (hc : IsCentered p)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    let G := analyticTaylorSeries g
    let U := analyticTaylorSeries H
    PowerSeries.coeff 0 G=1 ∧ PowerSeries.coeff 1 G=0 ∧ PowerSeries.coeff 0 U=1 ∧
    (∀ k, PowerSeries.coeff k (U^2) = (1-(k:ℂ))*PowerSeries.coeff k G) ∧
    (∀ k, (∑ j∈range (n+1), p.coeff j *
      (if n-j ≤ k then PowerSeries.coeff (k-(n-j)) (G^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ)) := by
  classical
  dsimp only
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hag := hga 0 h0
  have haH := hHa 0 h0
  have hnext : p.nextCoeff=0 := by rw [nextCoeff_of_natDegree_pos (by omega)]; exact hc
  have hg1 := (exterior_multiplier_derivative_zero p hp (by omega) g hg0 hga hg).deriv
  refine ⟨by simpa using hg0,by simpa [analyticTaylorSeries_coeff,iteratedDeriv_one,hnext] using hg1,
    by simpa using hH0,?_,?_⟩
  · intro k
    have he := analyticTaylorSeries_congr _ _
      (Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hH)
    rw [analyticTaylorSeries_pow H haH 2] at he
    rw [he]
    change PowerSeries.coeff k (analyticTaylorSeries (fun t => g t-t*deriv g t))=_
    rw [analyticTaylorSeries_sub g (fun t => t*deriv g t) hag (analyticAt_id.mul hag.deriv),
      map_sub,analyticTaylorSeries_id_mul_deriv g hag]
    ring
  · let f (j : ℕ) (t : ℂ) : ℂ := p.coeff j*t^(n-j)*g t^j
    have hf (j : ℕ) : AnalyticAt ℂ (f j) 0 :=
      (analyticAt_const.mul (analyticAt_id.pow _)).mul (hag.pow _)
    have he : (fun t => ∑ j∈range (n+1), f j t) =ᶠ[𝓝 (0:ℂ)] (fun _ => 1) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with t ht
      have hh := hg t ht
      simp only [homogenizedPolynomial,bivariateEval,map_sum,map_mul,map_pow,
        MvPolynomial.eval_C,MvPolynomial.eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,hd] at hh
      calc
        _ = ∑ j∈p.support, f j t := by
          symm
          apply Finset.sum_subset
          · intro j hj
            exact mem_range.mpr (by have := p.le_natDegree_of_mem_supp j hj; omega)
          · intro j _ hj
            have hz := notMem_support_iff.mp hj
            simp [f,hz]
        _ = 1 := hh
    have hseries := analyticTaylorSeries_congr _ _ he
    rw [taylor_finset_sum _ f hf,analyticTaylorSeries_const,map_one] at hseries
    have hj (j : ℕ) : analyticTaylorSeries (f j) =
        PowerSeries.C (p.coeff j) * (PowerSeries.X^(n-j) * (analyticTaylorSeries g)^j) := by
      change analyticTaylorSeries (fun t => p.coeff j*t^(n-j)*g t^j)=_
      rw [analyticTaylorSeries_mul (fun t : ℂ => p.coeff j*t^(n-j)) (fun t : ℂ => g t^j)
          (analyticAt_const.mul (analyticAt_id.pow _)) (hag.pow _),
        analyticTaylorSeries_mul (fun _ : ℂ => p.coeff j) (fun t : ℂ => t^(n-j))
          analyticAt_const (analyticAt_id.pow _),
        analyticTaylorSeries_const,analyticTaylorSeries_pow g hag,
        analyticTaylorSeries_pow (fun t:ℂ => t) analyticAt_id,analyticTaylorSeries_id,mul_assoc]
    intro k
    have hcoef := congrArg (PowerSeries.coeff k) hseries
    simpa only [map_sum,hj,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul'] using hcoef

/-- Newton's identities for the critical points, with the first moment of
their images and the same enumeration (including multiplicities). -/
theorem exists_critical_value_first_moment (p : ℂ[X]) (n : ℕ) (hn : 2≤ n)
    (hp : p.Monic) (hd : p.natDegree=n) :
    ∃ (ζ : Fin (n-1) → ℂ) (S : ℕ → ℂ), (∀ i, IsCriticalPoint p (ζ i)) ∧
      (∑ i, p.eval (ζ i)) = (p.derivative.roots.map p.eval).sum ∧
      (∀ k, 0< k → S k= -(k:ℂ)*criticalNewtonCoeff p n k -
        ∑ j∈range (k-1), criticalNewtonCoeff p n (j+1)*S (k-(j+1))) ∧
      (∑ i, p.eval (ζ i)) = ((n-1:ℕ):ℂ)*p.coeff 0+
        ∑ j∈Ico 1 n, reducedCriticalCoeff p n j*S j := by
  classical
  let P := monicIteratedDerivative p 1
  have hP : P.Monic := monicIteratedDerivative_monic p hp 1 (by omega)
  have hdeg : P.natDegree=n-1 := (monicIteratedDerivative_natDegree p hp 1 (by omega)).trans (by rw [hd])
  have hh := exists_root_enumeration P
  rw [hdeg] at hh
  obtain ⟨ζ,hζ⟩ := hh
  let S (k : ℕ) : ℂ := ∑ i, ζ i^k
  have hcrit (i : Fin (n-1)) : IsCriticalPoint p (ζ i) := by
    have h := root_enumeration_eval_eq_zero P ζ hζ i
    have hpos : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
    simpa [P,monicIteratedDerivative,hd,hpos,IsCriticalPoint] using h
  have hroots_eq : P.roots = p.derivative.roots := by
    have hpos : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hCne : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero hpos
    rw [show P = C ((n : ℂ)⁻¹) * p.derivative by simp [P, monicIteratedDerivative, hd], Polynomial.roots_C_mul _ hCne]
  have hsum_multiset : (∑ i, p.eval (ζ i)) = (p.derivative.roots.map p.eval).sum := by
    rw [← hroots_eq, ← hζ, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]; rfl
  refine ⟨ζ,S,hcrit,hsum_multiset,?_,?_⟩
  · intro k hk
    have h := signed_root_power_sum P hP (n-1) hdeg ζ hζ k hk
    simpa only [P,S,descendingCoeff_monic_derivative p n (by omega) hd] using h
  · have h := (polynomial_sample_power_sums ζ (fun i => p.eval (ζ i)-p.coeff 0)
      (Ico 1 n) (reducedCriticalCoeff p n)
      (fun i => critical_value_as_reduced_sum p (by omega) hd _ (hcrit i))).1
    rw [Finset.sum_sub_distrib] at h
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    change _ = _ + ∑ j∈Ico 1 n, reducedCriticalCoeff p n j * ∑ i, ζ i^j
    linear_combination h







def remainder5 (h : ℕ → ℂ) : ℂ :=
  (h 2)*(h 3)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
/-- Exact first moment identity for the square root of the inverse derivative. -/
theorem identity5 (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5)
    (hc : p.coeff 4=0) (G U : PowerSeries ℂ) (S : ℕ → ℂ)
    (g0 : PowerSeries.coeff 0 G=1) (g1 : PowerSeries.coeff 1 G=0)
    (u0 : PowerSeries.coeff 0 U=1)
    (hsqrt : ∀ k, PowerSeries.coeff k (U^2)=(1-(k:ℂ))*PowerSeries.coeff k G)
    (he : ∀ k, (∑ j∈range (5+1), p.coeff j *
      (if 5-j≤ k then PowerSeries.coeff (k-(5-j)) (G^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ))
    (hs : ∀ k, 0< k → S k= -(k:ℂ)*criticalNewtonCoeff p 5 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 5 (j+1)*S (k-(j+1))) :
    PowerSeries.coeff 5 U =
      (4*p.coeff 0 + ∑ j∈Ico 1 5, reducedCriticalCoeff p 5 j*S j)/10 +
        remainder5 (fun j => PowerSeries.coeff j U) := by
  let g (j : ℕ) := PowerSeries.coeff j G
  let h (j : ℕ) := PowerSeries.coeff j U
  have htop : p.coeff 5=1 := hd ▸ hp.coeff_natDegree
  have pw (m k : ℕ) : PowerSeries.coeff k (G^(m+1)) =
      ∑ j∈range (k+1), PowerSeries.coeff j (G^m)*PowerSeries.coeff (k-j) G := by
    rw [pow_succ,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have q2_0 : PowerSeries.coeff 0 (G^2) = 1 := by
    rw [pw 1 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_1 : PowerSeries.coeff 1 (G^2) = 0 := by
    rw [pw 1 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_2 : PowerSeries.coeff 2 (G^2) = 2*(g 2) := by
    rw [pw 1 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_3 : PowerSeries.coeff 3 (G^2) = 2*(g 3) := by
    rw [pw 1 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_4 : PowerSeries.coeff 4 (G^2) = 2*(g 4) + (g 2)^2 := by
    rw [pw 1 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_5 : PowerSeries.coeff 5 (G^2) = 2*(g 5) + 2*(g 2)*(g 3) := by
    rw [pw 1 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q3_0 : PowerSeries.coeff 0 (G^3) = 1 := by
    rw [pw 2 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0]
    <;> dsimp only [g]
    <;> ring
  have q3_1 : PowerSeries.coeff 1 (G^3) = 0 := by
    rw [pw 2 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1]
    <;> dsimp only [g]
    <;> ring
  have q3_2 : PowerSeries.coeff 2 (G^3) = 3*(g 2) := by
    rw [pw 2 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2]
    <;> dsimp only [g]
    <;> ring
  have q3_3 : PowerSeries.coeff 3 (G^3) = 3*(g 3) := by
    rw [pw 2 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3]
    <;> dsimp only [g]
    <;> ring
  have q3_4 : PowerSeries.coeff 4 (G^3) = 3*(g 4) + 3*(g 2)^2 := by
    rw [pw 2 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4]
    <;> dsimp only [g]
    <;> ring
  have q3_5 : PowerSeries.coeff 5 (G^3) = 3*(g 5) + 6*(g 2)*(g 3) := by
    rw [pw 2 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5]
    <;> dsimp only [g]
    <;> ring
  have q4_0 : PowerSeries.coeff 0 (G^4) = 1 := by
    rw [pw 3 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0]
    <;> dsimp only [g]
    <;> ring
  have q4_1 : PowerSeries.coeff 1 (G^4) = 0 := by
    rw [pw 3 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1]
    <;> dsimp only [g]
    <;> ring
  have q4_2 : PowerSeries.coeff 2 (G^4) = 4*(g 2) := by
    rw [pw 3 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2]
    <;> dsimp only [g]
    <;> ring
  have q4_3 : PowerSeries.coeff 3 (G^4) = 4*(g 3) := by
    rw [pw 3 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3]
    <;> dsimp only [g]
    <;> ring
  have q4_4 : PowerSeries.coeff 4 (G^4) = 4*(g 4) + 6*(g 2)^2 := by
    rw [pw 3 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4]
    <;> dsimp only [g]
    <;> ring
  have q4_5 : PowerSeries.coeff 5 (G^4) = 4*(g 5) + 12*(g 2)*(g 3) := by
    rw [pw 3 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5]
    <;> dsimp only [g]
    <;> ring
  have q5_0 : PowerSeries.coeff 0 (G^5) = 1 := by
    rw [pw 4 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0]
    <;> dsimp only [g]
    <;> ring
  have q5_1 : PowerSeries.coeff 1 (G^5) = 0 := by
    rw [pw 4 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1]
    <;> dsimp only [g]
    <;> ring
  have q5_2 : PowerSeries.coeff 2 (G^5) = 5*(g 2) := by
    rw [pw 4 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2]
    <;> dsimp only [g]
    <;> ring
  have q5_3 : PowerSeries.coeff 3 (G^5) = 5*(g 3) := by
    rw [pw 4 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3]
    <;> dsimp only [g]
    <;> ring
  have q5_4 : PowerSeries.coeff 4 (G^5) = 5*(g 4) + 10*(g 2)^2 := by
    rw [pw 4 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4]
    <;> dsimp only [g]
    <;> ring
  have q5_5 : PowerSeries.coeff 5 (G^5) = 5*(g 5) + 20*(g 2)*(g 3) := by
    rw [pw 4 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5]
    <;> dsimp only [g]
    <;> ring
  have p2 : p.coeff 3 = -5*(g 2) := by
    have eqn := he 2
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q5_2,q3_0] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p3 : p.coeff 2 = -5*(g 3) := by
    have eqn := he 3
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q5_3,q3_1,q2_0,p2] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p4 : p.coeff 1 = -5*(g 4) + 5*(g 2)^2 := by
    have eqn := he 4
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q5_4,q3_2,q2_1,p2,p3] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p5 : p.coeff 0 = -5*(g 5) + 5*(g 2)*(g 3) := by
    have eqn := he 5
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q5_5,q3_3,q2_2,p2,p3,p4] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have eq1 := hsqrt 1
  norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,u0] at eq1
  have u1 : PowerSeries.coeff 1 U=0 := eq1
  have gh2 : g 2 = -2*(h 2) := by
    have eqn := hsqrt 2
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/1
  have gh3 : g 3 = -(h 3) := by
    have eqn := hsqrt 3
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/2
  have gh4 : g 4 = -2*(h 4)/3 - (h 2)^2/3 := by
    have eqn := hsqrt 4
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/3
  have gh5 : g 5 = -(h 5)/2 - (h 2)*(h 3)/2 := by
    have eqn := hsqrt 5
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/4
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3
  norm_num [reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,hc,remainder5]
  simp only [s3,s2,s1]
  simp only [p2,p3,p4,p5]
  simp only [gh2,gh3,gh4,gh5]
  dsimp only [h]
  ring

def laurentRemainder5 (g : ℕ → ℂ) : ℂ :=
  (g 2)*(g 3)/2

theorem laurent_remainder5_of_sqrt (G U : PowerSeries ℂ)
    (u0 : PowerSeries.coeff 0 U=1)
    (hsqrt : ∀ k, PowerSeries.coeff k (U^2)=(1-(k:ℂ))*PowerSeries.coeff k G) :
    remainder5 (fun j => PowerSeries.coeff j U) =
      laurentRemainder5 (fun j => PowerSeries.coeff j G) := by
  let g := fun j => PowerSeries.coeff j G
  have h1 : PowerSeries.coeff 1 U=0 := by
    have eqn := hsqrt 1
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0] at eqn
    exact eqn
  have h2 : PowerSeries.coeff 2 U=-(g 2)/2 := by
    have eqn := hsqrt 2
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  have h3 : PowerSeries.coeff 3 U=-(g 3) := by
    have eqn := hsqrt 3
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1,h2] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  simp only [remainder5,laurentRemainder5,h2,h3]
  dsimp only [g]
  ring







def remainder6 (h : ℕ → ℂ) : ℂ :=
  (h 2)*(h 4) + (h 3)^2/2 - (h 2)^3/3

/-- Recover the five coefficients of a centered sextic from its inverse series. -/
theorem sextic_inverse_coefficients (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6)
    (hc : p.coeff 5=0) (G : PowerSeries ℂ)
    (g0 : PowerSeries.coeff 0 G=1) (g1 : PowerSeries.coeff 1 G=0)
    (he : ∀ k, (∑ j∈range (6+1), p.coeff j *
      (if 6-j≤ k then PowerSeries.coeff (k-(6-j)) (G^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ)) :
    let g (j : ℕ) := PowerSeries.coeff j G
    (p.coeff 4 = -6*(g 2)) ∧
    (p.coeff 3 = -6*(g 3)) ∧
    (p.coeff 2 = -6*(g 4) + 9*(g 2)^2) ∧
    (p.coeff 1 = -6*(g 5) + 12*(g 2)*(g 3)) ∧
    p.coeff 0 = -6*(g 6) + 6*(g 2)*(g 4) + 3*(g 3)^2 - 2*(g 2)^3 := by
  let g (j : ℕ) := PowerSeries.coeff j G
  have htop : p.coeff 6=1 := hd ▸ hp.coeff_natDegree
  have pw (m k : ℕ) : PowerSeries.coeff k (G^(m+1)) =
      ∑ j∈range (k+1), PowerSeries.coeff j (G^m)*PowerSeries.coeff (k-j) G := by
    rw [pow_succ,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have q2_0 : PowerSeries.coeff 0 (G^2) = 1 := by
    rw [pw 1 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_1 : PowerSeries.coeff 1 (G^2) = 0 := by
    rw [pw 1 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_2 : PowerSeries.coeff 2 (G^2) = 2*(g 2) := by
    rw [pw 1 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_3 : PowerSeries.coeff 3 (G^2) = 2*(g 3) := by
    rw [pw 1 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_4 : PowerSeries.coeff 4 (G^2) = 2*(g 4) + (g 2)^2 := by
    rw [pw 1 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_5 : PowerSeries.coeff 5 (G^2) = 2*(g 5) + 2*(g 2)*(g 3) := by
    rw [pw 1 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_6 : PowerSeries.coeff 6 (G^2) = 2*(g 6) + 2*(g 2)*(g 4) + (g 3)^2 := by
    rw [pw 1 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q3_0 : PowerSeries.coeff 0 (G^3) = 1 := by
    rw [pw 2 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0]
    <;> dsimp only [g]
    <;> ring
  have q3_1 : PowerSeries.coeff 1 (G^3) = 0 := by
    rw [pw 2 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1]
    <;> dsimp only [g]
    <;> ring
  have q3_2 : PowerSeries.coeff 2 (G^3) = 3*(g 2) := by
    rw [pw 2 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2]
    <;> dsimp only [g]
    <;> ring
  have q3_3 : PowerSeries.coeff 3 (G^3) = 3*(g 3) := by
    rw [pw 2 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3]
    <;> dsimp only [g]
    <;> ring
  have q3_4 : PowerSeries.coeff 4 (G^3) = 3*(g 4) + 3*(g 2)^2 := by
    rw [pw 2 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4]
    <;> dsimp only [g]
    <;> ring
  have q3_5 : PowerSeries.coeff 5 (G^3) = 3*(g 5) + 6*(g 2)*(g 3) := by
    rw [pw 2 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5]
    <;> dsimp only [g]
    <;> ring
  have q3_6 : PowerSeries.coeff 6 (G^3) = 3*(g 6) + 6*(g 2)*(g 4) + 3*(g 3)^2 + (g 2)^3 := by
    rw [pw 2 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5,q2_6]
    <;> dsimp only [g]
    <;> ring
  have q4_0 : PowerSeries.coeff 0 (G^4) = 1 := by
    rw [pw 3 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0]
    <;> dsimp only [g]
    <;> ring
  have q4_1 : PowerSeries.coeff 1 (G^4) = 0 := by
    rw [pw 3 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1]
    <;> dsimp only [g]
    <;> ring
  have q4_2 : PowerSeries.coeff 2 (G^4) = 4*(g 2) := by
    rw [pw 3 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2]
    <;> dsimp only [g]
    <;> ring
  have q4_3 : PowerSeries.coeff 3 (G^4) = 4*(g 3) := by
    rw [pw 3 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3]
    <;> dsimp only [g]
    <;> ring
  have q4_4 : PowerSeries.coeff 4 (G^4) = 4*(g 4) + 6*(g 2)^2 := by
    rw [pw 3 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4]
    <;> dsimp only [g]
    <;> ring
  have q4_5 : PowerSeries.coeff 5 (G^4) = 4*(g 5) + 12*(g 2)*(g 3) := by
    rw [pw 3 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5]
    <;> dsimp only [g]
    <;> ring
  have q4_6 : PowerSeries.coeff 6 (G^4) = 4*(g 6) + 12*(g 2)*(g 4) + 6*(g 3)^2 + 4*(g 2)^3 := by
    rw [pw 3 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5,q3_6]
    <;> dsimp only [g]
    <;> ring
  have q5_0 : PowerSeries.coeff 0 (G^5) = 1 := by
    rw [pw 4 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0]
    <;> dsimp only [g]
    <;> ring
  have q5_1 : PowerSeries.coeff 1 (G^5) = 0 := by
    rw [pw 4 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1]
    <;> dsimp only [g]
    <;> ring
  have q5_2 : PowerSeries.coeff 2 (G^5) = 5*(g 2) := by
    rw [pw 4 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2]
    <;> dsimp only [g]
    <;> ring
  have q5_3 : PowerSeries.coeff 3 (G^5) = 5*(g 3) := by
    rw [pw 4 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3]
    <;> dsimp only [g]
    <;> ring
  have q5_4 : PowerSeries.coeff 4 (G^5) = 5*(g 4) + 10*(g 2)^2 := by
    rw [pw 4 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4]
    <;> dsimp only [g]
    <;> ring
  have q5_5 : PowerSeries.coeff 5 (G^5) = 5*(g 5) + 20*(g 2)*(g 3) := by
    rw [pw 4 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5]
    <;> dsimp only [g]
    <;> ring
  have q5_6 : PowerSeries.coeff 6 (G^5) = 5*(g 6) + 20*(g 2)*(g 4) + 10*(g 3)^2 + 10*(g 2)^3 := by
    rw [pw 4 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5,q4_6]
    <;> dsimp only [g]
    <;> ring
  have q6_0 : PowerSeries.coeff 0 (G^6) = 1 := by
    rw [pw 5 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0]
    <;> dsimp only [g]
    <;> ring
  have q6_1 : PowerSeries.coeff 1 (G^6) = 0 := by
    rw [pw 5 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1]
    <;> dsimp only [g]
    <;> ring
  have q6_2 : PowerSeries.coeff 2 (G^6) = 6*(g 2) := by
    rw [pw 5 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2]
    <;> dsimp only [g]
    <;> ring
  have q6_3 : PowerSeries.coeff 3 (G^6) = 6*(g 3) := by
    rw [pw 5 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3]
    <;> dsimp only [g]
    <;> ring
  have q6_4 : PowerSeries.coeff 4 (G^6) = 6*(g 4) + 15*(g 2)^2 := by
    rw [pw 5 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4]
    <;> dsimp only [g]
    <;> ring
  have q6_5 : PowerSeries.coeff 5 (G^6) = 6*(g 5) + 30*(g 2)*(g 3) := by
    rw [pw 5 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5]
    <;> dsimp only [g]
    <;> ring
  have q6_6 : PowerSeries.coeff 6 (G^6) = 6*(g 6) + 30*(g 2)*(g 4) + 15*(g 3)^2 + 20*(g 2)^3 := by
    rw [pw 5 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5,q5_6]
    <;> dsimp only [g]
    <;> ring
  have p2 : p.coeff 4 = -6*(g 2) := by
    have eqn := he 2
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q6_2,q4_0] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p3 : p.coeff 3 = -6*(g 3) := by
    have eqn := he 3
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q6_3,q4_1,q3_0,p2] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p4 : p.coeff 2 = -6*(g 4) + 9*(g 2)^2 := by
    have eqn := he 4
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q6_4,q4_2,q3_1,q2_0,p2,p3] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p5 : p.coeff 1 = -6*(g 5) + 12*(g 2)*(g 3) := by
    have eqn := he 5
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q6_5,q4_3,q3_2,q2_1,p2,p3,p4] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p6 : p.coeff 0 = -6*(g 6) + 6*(g 2)*(g 4) + 3*(g 3)^2 - 2*(g 2)^3 := by
    have eqn := he 6
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q6_6,q4_4,q3_3,q2_2,p2,p3,p4,p5] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  exact ⟨p2,p3,p4,p5,p6⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
/-- Exact first moment identity for the square root of the inverse derivative. -/
theorem identity6 (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6)
    (hc : p.coeff 5=0) (G U : PowerSeries ℂ) (S : ℕ → ℂ)
    (g0 : PowerSeries.coeff 0 G=1) (g1 : PowerSeries.coeff 1 G=0)
    (u0 : PowerSeries.coeff 0 U=1)
    (hsqrt : ∀ k, PowerSeries.coeff k (U^2)=(1-(k:ℂ))*PowerSeries.coeff k G)
    (he : ∀ k, (∑ j∈range (6+1), p.coeff j *
      (if 6-j≤ k then PowerSeries.coeff (k-(6-j)) (G^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ))
    (hs : ∀ k, 0< k → S k= -(k:ℂ)*criticalNewtonCoeff p 6 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 6 (j+1)*S (k-(j+1))) :
    PowerSeries.coeff 6 U =
      (5*p.coeff 0 + ∑ j∈Ico 1 6, reducedCriticalCoeff p 6 j*S j)/12 +
        remainder6 (fun j => PowerSeries.coeff j U) := by
  let g (j : ℕ) := PowerSeries.coeff j G
  let h (j : ℕ) := PowerSeries.coeff j U
  obtain ⟨p2,p3,p4,p5,p6⟩ := sextic_inverse_coefficients p hp hd hc G g0 g1 he
  change p.coeff 4 = -6*(g 2) at p2
  change p.coeff 3 = -6*(g 3) at p3
  change p.coeff 2 = -6*(g 4) + 9*(g 2)^2 at p4
  change p.coeff 1 = -6*(g 5) + 12*(g 2)*(g 3) at p5
  change p.coeff 0 = -6*(g 6) + 6*(g 2)*(g 4) + 3*(g 3)^2 - 2*(g 2)^3 at p6
  have eq1 := hsqrt 1
  norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,u0] at eq1
  have u1 : PowerSeries.coeff 1 U=0 := eq1
  have gh2 : g 2 = -2*(h 2) := by
    have eqn := hsqrt 2
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/1
  have gh3 : g 3 = -(h 3) := by
    have eqn := hsqrt 3
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/2
  have gh4 : g 4 = -2*(h 4)/3 - (h 2)^2/3 := by
    have eqn := hsqrt 4
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/3
  have gh5 : g 5 = -(h 5)/2 - (h 2)*(h 3)/2 := by
    have eqn := hsqrt 5
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/4
  have gh6 : g 6 = -2*(h 6)/5 - 2*(h 2)*(h 4)/5 - (h 3)^2/5 := by
    have eqn := hsqrt 6
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/5
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4
  norm_num [reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,hc,remainder6]
  simp only [s4,s3,s2,s1]
  simp only [p2,p3,p4,p5,p6]
  simp only [gh2,gh3,gh4,gh5,gh6]
  dsimp only [h]
  ring

def laurentRemainder6 (g : ℕ → ℂ) : ℂ :=
  3*(g 2)*(g 4)/4 + (g 3)^2/2 + 5*(g 2)^3/48

theorem laurent_remainder6_of_sqrt (G U : PowerSeries ℂ)
    (u0 : PowerSeries.coeff 0 U=1)
    (hsqrt : ∀ k, PowerSeries.coeff k (U^2)=(1-(k:ℂ))*PowerSeries.coeff k G) :
    remainder6 (fun j => PowerSeries.coeff j U) =
      laurentRemainder6 (fun j => PowerSeries.coeff j G) := by
  let g := fun j => PowerSeries.coeff j G
  have h1 : PowerSeries.coeff 1 U=0 := by
    have eqn := hsqrt 1
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0] at eqn
    exact eqn
  have h2 : PowerSeries.coeff 2 U=-(g 2)/2 := by
    have eqn := hsqrt 2
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  have h3 : PowerSeries.coeff 3 U=-(g 3) := by
    have eqn := hsqrt 3
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1,h2] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  have h4 : PowerSeries.coeff 4 U=-3*(g 4)/2 - (g 2)^2/8 := by
    have eqn := hsqrt 4
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1,h2,h3] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  simp only [remainder6,laurentRemainder6,h2,h3,h4]
  dsimp only [g]
  ring







def remainder7 (h : ℕ → ℂ) : ℂ :=
  (h 2)*(h 5) + (h 3)*(h 4) - (h 2)^2*(h 3)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
/-- Exact first moment identity for the square root of the inverse derivative. -/
theorem identity7 (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7)
    (hc : p.coeff 6=0) (G U : PowerSeries ℂ) (S : ℕ → ℂ)
    (g0 : PowerSeries.coeff 0 G=1) (g1 : PowerSeries.coeff 1 G=0)
    (u0 : PowerSeries.coeff 0 U=1)
    (hsqrt : ∀ k, PowerSeries.coeff k (U^2)=(1-(k:ℂ))*PowerSeries.coeff k G)
    (he : ∀ k, (∑ j∈range (7+1), p.coeff j *
      (if 7-j≤ k then PowerSeries.coeff (k-(7-j)) (G^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ))
    (hs : ∀ k, 0< k → S k= -(k:ℂ)*criticalNewtonCoeff p 7 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 7 (j+1)*S (k-(j+1))) :
    PowerSeries.coeff 7 U =
      (6*p.coeff 0 + ∑ j∈Ico 1 7, reducedCriticalCoeff p 7 j*S j)/14 +
        remainder7 (fun j => PowerSeries.coeff j U) := by
  let g (j : ℕ) := PowerSeries.coeff j G
  let h (j : ℕ) := PowerSeries.coeff j U
  have htop : p.coeff 7=1 := hd ▸ hp.coeff_natDegree
  have pw (m k : ℕ) : PowerSeries.coeff k (G^(m+1)) =
      ∑ j∈range (k+1), PowerSeries.coeff j (G^m)*PowerSeries.coeff (k-j) G := by
    rw [pow_succ,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have q2_0 : PowerSeries.coeff 0 (G^2) = 1 := by
    rw [pw 1 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_1 : PowerSeries.coeff 1 (G^2) = 0 := by
    rw [pw 1 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_2 : PowerSeries.coeff 2 (G^2) = 2*(g 2) := by
    rw [pw 1 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_3 : PowerSeries.coeff 3 (G^2) = 2*(g 3) := by
    rw [pw 1 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_4 : PowerSeries.coeff 4 (G^2) = 2*(g 4) + (g 2)^2 := by
    rw [pw 1 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_5 : PowerSeries.coeff 5 (G^2) = 2*(g 5) + 2*(g 2)*(g 3) := by
    rw [pw 1 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_6 : PowerSeries.coeff 6 (G^2) = 2*(g 6) + 2*(g 2)*(g 4) + (g 3)^2 := by
    rw [pw 1 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_7 : PowerSeries.coeff 7 (G^2) = 2*(g 7) + 2*(g 2)*(g 5) + 2*(g 3)*(g 4) := by
    rw [pw 1 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q3_0 : PowerSeries.coeff 0 (G^3) = 1 := by
    rw [pw 2 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0]
    <;> dsimp only [g]
    <;> ring
  have q3_1 : PowerSeries.coeff 1 (G^3) = 0 := by
    rw [pw 2 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1]
    <;> dsimp only [g]
    <;> ring
  have q3_2 : PowerSeries.coeff 2 (G^3) = 3*(g 2) := by
    rw [pw 2 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2]
    <;> dsimp only [g]
    <;> ring
  have q3_3 : PowerSeries.coeff 3 (G^3) = 3*(g 3) := by
    rw [pw 2 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3]
    <;> dsimp only [g]
    <;> ring
  have q3_4 : PowerSeries.coeff 4 (G^3) = 3*(g 4) + 3*(g 2)^2 := by
    rw [pw 2 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4]
    <;> dsimp only [g]
    <;> ring
  have q3_5 : PowerSeries.coeff 5 (G^3) = 3*(g 5) + 6*(g 2)*(g 3) := by
    rw [pw 2 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5]
    <;> dsimp only [g]
    <;> ring
  have q3_6 : PowerSeries.coeff 6 (G^3) = 3*(g 6) + 6*(g 2)*(g 4) + 3*(g 3)^2 + (g 2)^3 := by
    rw [pw 2 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5,q2_6]
    <;> dsimp only [g]
    <;> ring
  have q3_7 : PowerSeries.coeff 7 (G^3) = 3*(g 7) + 6*(g 2)*(g 5) + 6*(g 3)*(g 4) + 3*(g 2)^2*(g 3) := by
    rw [pw 2 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5,q2_6,q2_7]
    <;> dsimp only [g]
    <;> ring
  have q4_0 : PowerSeries.coeff 0 (G^4) = 1 := by
    rw [pw 3 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0]
    <;> dsimp only [g]
    <;> ring
  have q4_1 : PowerSeries.coeff 1 (G^4) = 0 := by
    rw [pw 3 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1]
    <;> dsimp only [g]
    <;> ring
  have q4_2 : PowerSeries.coeff 2 (G^4) = 4*(g 2) := by
    rw [pw 3 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2]
    <;> dsimp only [g]
    <;> ring
  have q4_3 : PowerSeries.coeff 3 (G^4) = 4*(g 3) := by
    rw [pw 3 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3]
    <;> dsimp only [g]
    <;> ring
  have q4_4 : PowerSeries.coeff 4 (G^4) = 4*(g 4) + 6*(g 2)^2 := by
    rw [pw 3 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4]
    <;> dsimp only [g]
    <;> ring
  have q4_5 : PowerSeries.coeff 5 (G^4) = 4*(g 5) + 12*(g 2)*(g 3) := by
    rw [pw 3 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5]
    <;> dsimp only [g]
    <;> ring
  have q4_6 : PowerSeries.coeff 6 (G^4) = 4*(g 6) + 12*(g 2)*(g 4) + 6*(g 3)^2 + 4*(g 2)^3 := by
    rw [pw 3 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5,q3_6]
    <;> dsimp only [g]
    <;> ring
  have q4_7 : PowerSeries.coeff 7 (G^4) = 4*(g 7) + 12*(g 2)*(g 5) + 12*(g 3)*(g 4) + 12*(g 2)^2*(g 3) := by
    rw [pw 3 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5,q3_6,q3_7]
    <;> dsimp only [g]
    <;> ring
  have q5_0 : PowerSeries.coeff 0 (G^5) = 1 := by
    rw [pw 4 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0]
    <;> dsimp only [g]
    <;> ring
  have q5_1 : PowerSeries.coeff 1 (G^5) = 0 := by
    rw [pw 4 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1]
    <;> dsimp only [g]
    <;> ring
  have q5_2 : PowerSeries.coeff 2 (G^5) = 5*(g 2) := by
    rw [pw 4 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2]
    <;> dsimp only [g]
    <;> ring
  have q5_3 : PowerSeries.coeff 3 (G^5) = 5*(g 3) := by
    rw [pw 4 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3]
    <;> dsimp only [g]
    <;> ring
  have q5_4 : PowerSeries.coeff 4 (G^5) = 5*(g 4) + 10*(g 2)^2 := by
    rw [pw 4 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4]
    <;> dsimp only [g]
    <;> ring
  have q5_5 : PowerSeries.coeff 5 (G^5) = 5*(g 5) + 20*(g 2)*(g 3) := by
    rw [pw 4 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5]
    <;> dsimp only [g]
    <;> ring
  have q5_6 : PowerSeries.coeff 6 (G^5) = 5*(g 6) + 20*(g 2)*(g 4) + 10*(g 3)^2 + 10*(g 2)^3 := by
    rw [pw 4 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5,q4_6]
    <;> dsimp only [g]
    <;> ring
  have q5_7 : PowerSeries.coeff 7 (G^5) = 5*(g 7) + 20*(g 2)*(g 5) + 20*(g 3)*(g 4) + 30*(g 2)^2*(g 3) := by
    rw [pw 4 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5,q4_6,q4_7]
    <;> dsimp only [g]
    <;> ring
  have q6_0 : PowerSeries.coeff 0 (G^6) = 1 := by
    rw [pw 5 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0]
    <;> dsimp only [g]
    <;> ring
  have q6_1 : PowerSeries.coeff 1 (G^6) = 0 := by
    rw [pw 5 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1]
    <;> dsimp only [g]
    <;> ring
  have q6_2 : PowerSeries.coeff 2 (G^6) = 6*(g 2) := by
    rw [pw 5 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2]
    <;> dsimp only [g]
    <;> ring
  have q6_3 : PowerSeries.coeff 3 (G^6) = 6*(g 3) := by
    rw [pw 5 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3]
    <;> dsimp only [g]
    <;> ring
  have q6_4 : PowerSeries.coeff 4 (G^6) = 6*(g 4) + 15*(g 2)^2 := by
    rw [pw 5 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4]
    <;> dsimp only [g]
    <;> ring
  have q6_5 : PowerSeries.coeff 5 (G^6) = 6*(g 5) + 30*(g 2)*(g 3) := by
    rw [pw 5 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5]
    <;> dsimp only [g]
    <;> ring
  have q6_6 : PowerSeries.coeff 6 (G^6) = 6*(g 6) + 30*(g 2)*(g 4) + 15*(g 3)^2 + 20*(g 2)^3 := by
    rw [pw 5 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5,q5_6]
    <;> dsimp only [g]
    <;> ring
  have q6_7 : PowerSeries.coeff 7 (G^6) = 6*(g 7) + 30*(g 2)*(g 5) + 30*(g 3)*(g 4) + 60*(g 2)^2*(g 3) := by
    rw [pw 5 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5,q5_6,q5_7]
    <;> dsimp only [g]
    <;> ring
  have q7_0 : PowerSeries.coeff 0 (G^7) = 1 := by
    rw [pw 6 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0]
    <;> dsimp only [g]
    <;> ring
  have q7_1 : PowerSeries.coeff 1 (G^7) = 0 := by
    rw [pw 6 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1]
    <;> dsimp only [g]
    <;> ring
  have q7_2 : PowerSeries.coeff 2 (G^7) = 7*(g 2) := by
    rw [pw 6 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2]
    <;> dsimp only [g]
    <;> ring
  have q7_3 : PowerSeries.coeff 3 (G^7) = 7*(g 3) := by
    rw [pw 6 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3]
    <;> dsimp only [g]
    <;> ring
  have q7_4 : PowerSeries.coeff 4 (G^7) = 7*(g 4) + 21*(g 2)^2 := by
    rw [pw 6 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4]
    <;> dsimp only [g]
    <;> ring
  have q7_5 : PowerSeries.coeff 5 (G^7) = 7*(g 5) + 42*(g 2)*(g 3) := by
    rw [pw 6 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4,q6_5]
    <;> dsimp only [g]
    <;> ring
  have q7_6 : PowerSeries.coeff 6 (G^7) = 7*(g 6) + 42*(g 2)*(g 4) + 21*(g 3)^2 + 35*(g 2)^3 := by
    rw [pw 6 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4,q6_5,q6_6]
    <;> dsimp only [g]
    <;> ring
  have q7_7 : PowerSeries.coeff 7 (G^7) = 7*(g 7) + 42*(g 2)*(g 5) + 42*(g 3)*(g 4) + 105*(g 2)^2*(g 3) := by
    rw [pw 6 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4,q6_5,q6_6,q6_7]
    <;> dsimp only [g]
    <;> ring
  have p2 : p.coeff 5 = -7*(g 2) := by
    have eqn := he 2
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q7_2,q5_0] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p3 : p.coeff 4 = -7*(g 3) := by
    have eqn := he 3
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q7_3,q5_1,q4_0,p2] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p4 : p.coeff 3 = -7*(g 4) + 14*(g 2)^2 := by
    have eqn := he 4
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q7_4,q5_2,q4_1,q3_0,p2,p3] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p5 : p.coeff 2 = -7*(g 5) + 21*(g 2)*(g 3) := by
    have eqn := he 5
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q7_5,q5_3,q4_2,q3_1,q2_0,p2,p3,p4] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p6 : p.coeff 1 = -7*(g 6) + 14*(g 2)*(g 4) + 7*(g 3)^2 - 7*(g 2)^3 := by
    have eqn := he 6
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q7_6,q5_4,q4_3,q3_2,q2_1,p2,p3,p4,p5] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p7 : p.coeff 0 = -7*(g 7) + 7*(g 2)*(g 5) + 7*(g 3)*(g 4) - 7*(g 2)^2*(g 3) := by
    have eqn := he 7
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q7_7,q5_5,q4_4,q3_3,q2_2,p2,p3,p4,p5,p6] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have eq1 := hsqrt 1
  norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,u0] at eq1
  have u1 : PowerSeries.coeff 1 U=0 := eq1
  have gh2 : g 2 = -2*(h 2) := by
    have eqn := hsqrt 2
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/1
  have gh3 : g 3 = -(h 3) := by
    have eqn := hsqrt 3
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/2
  have gh4 : g 4 = -2*(h 4)/3 - (h 2)^2/3 := by
    have eqn := hsqrt 4
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/3
  have gh5 : g 5 = -(h 5)/2 - (h 2)*(h 3)/2 := by
    have eqn := hsqrt 5
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/4
  have gh6 : g 6 = -2*(h 6)/5 - 2*(h 2)*(h 4)/5 - (h 3)^2/5 := by
    have eqn := hsqrt 6
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/5
  have gh7 : g 7 = -(h 7)/3 - (h 2)*(h 5)/3 - (h 3)*(h 4)/3 := by
    have eqn := hsqrt 7
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/6
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  have s5 := hs 5 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5
  norm_num [reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,hc,remainder7]
  simp only [s5,s4,s3,s2,s1]
  simp only [p2,p3,p4,p5,p6,p7]
  simp only [gh2,gh3,gh4,gh5,gh6,gh7]
  dsimp only [h]
  ring

def laurentRemainder7 (g : ℕ → ℂ) : ℂ :=
  (g 2)*(g 5) + 3*(g 3)*(g 4)/2 + 5*(g 2)^2*(g 3)/8

theorem laurent_remainder7_of_sqrt (G U : PowerSeries ℂ)
    (u0 : PowerSeries.coeff 0 U=1)
    (hsqrt : ∀ k, PowerSeries.coeff k (U^2)=(1-(k:ℂ))*PowerSeries.coeff k G) :
    remainder7 (fun j => PowerSeries.coeff j U) =
      laurentRemainder7 (fun j => PowerSeries.coeff j G) := by
  let g := fun j => PowerSeries.coeff j G
  have h1 : PowerSeries.coeff 1 U=0 := by
    have eqn := hsqrt 1
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0] at eqn
    exact eqn
  have h2 : PowerSeries.coeff 2 U=-(g 2)/2 := by
    have eqn := hsqrt 2
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  have h3 : PowerSeries.coeff 3 U=-(g 3) := by
    have eqn := hsqrt 3
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1,h2] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  have h4 : PowerSeries.coeff 4 U=-3*(g 4)/2 - (g 2)^2/8 := by
    have eqn := hsqrt 4
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1,h2,h3] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  have h5 : PowerSeries.coeff 5 U=-2*(g 5) - (g 2)*(g 3)/2 := by
    have eqn := hsqrt 5
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1,h2,h3,h4] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  simp only [remainder7,laurentRemainder7,h2,h3,h4,h5]
  dsimp only [g]
  ring






theorem quintic_laurent_remainder_bound (g : ℕ → ℂ)
    (he : ∑ j∈range 2, (j+1:ℝ)*‖g (j+2)‖^2 ≤ 1) :
    ‖laurentRemainder5 g‖ ≤ 1/(4*Real.sqrt 2) := by
  have henergy : ‖g 2‖^2+2*‖g 3‖^2≤ 1 := by norm_num [sum_range_succ] at he; exact he
  have hS := Real.sq_sqrt (by norm_num : (0:ℝ)≤ 2)
  have hh : (Real.sqrt 2)^2*‖g 3‖^2=2*‖g 3‖^2 := by rw [hS]
  simp only [laurentRemainder5,norm_div,norm_mul,Complex.norm_ofNat]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [henergy,hh,sq_nonneg (‖g 2‖-Real.sqrt 2*‖g 3‖)]

private theorem sextic_remainder_majorant (t y z : ℝ) (ht : 0≤ t)
    (he : t^2+2*y^2+3*z^2≤ 1) : 3*t*z/4+y^2/2+5*t^3/48 ≤ 27/100 := by
  have ht2 : t^2≤ 1 := by nlinarith only [he,sq_nonneg y,sq_nonneg z]
  let m : ℝ := 1/4+t^2/16
  let k : ℝ := 4-4*t^2/5
  have hm : 0< m := by dsimp only [m]; positivity
  have hk : 0≤ m*k-1 := by dsimp only [m,k]; nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht2)]
  have hz : 3*t*z/4≤ 3*m*z^2+3*t^2*k/64 := by
    apply (mul_le_mul_iff_right₀ (show 0< 64*m by positivity)).mp
    nlinarith only [sq_nonneg (8*m*z-t),mul_nonneg (sq_nonneg t) hk]
  have hy : y^2/2≤ 2*m*y^2 := by dsimp only [m]; nlinarith only [sq_nonneg (t*y)]
  have hmajor : 3*t*z/4+y^2/2+5*t^3/48 ≤ m*(1-t^2)+3*t^2*k/64+5*t^3/48 := by
    linarith only [hz,hy,mul_le_mul_of_nonneg_left he hm.le]
  apply hmajor.trans
  dsimp only [m,k]
  have hmax := mul_nonneg (sq_nonneg (t-25/32))
    (show 0≤ t^2/10+5*t/96+125/6144 by positivity)
  nlinarith only [hmax]

theorem sextic_laurent_remainder_bound (g : ℕ → ℂ)
    (he : ∑ j∈range 3, (j+1:ℝ)*‖g (j+2)‖^2≤ 1) :
    ‖laurentRemainder6 g‖≤ 27/100 := by
  have e : ‖g 2‖^2+2*‖g 3‖^2+3*‖g 4‖^2≤ 1 := by norm_num [sum_range_succ] at he; linarith only [he]
  have h : ‖laurentRemainder6 g‖≤‖3*g 2*g 4/4‖+‖(g 3)^2/2‖+‖5*(g 2)^3/48‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  apply h.trans
  simpa [norm_div,norm_mul,norm_pow] using
    sextic_remainder_majorant ‖g 2‖ ‖g 3‖ ‖g 4‖ (norm_nonneg _) e

private theorem septic_remainder_majorant (x t z u : ℝ) (ht : 0≤ t)
    (he : x^2+2*t^2+3*z^2+4*u^2≤ 1) : x*u+3*t*z/2+5*x^2*t/8 ≤ 9/25 := by
  have htmax : t≤ 3/4 := by nlinarith only [he,sq_nonneg x,sq_nonneg z,sq_nonneg u,sq_nonneg (t-3/4)]
  let m : ℝ := 1/4+5*t/16+25*t^2/128
  let k : ℝ := 4-5*t+25*t^2/8
  have hm : 0< m := by dsimp only [m]; positivity
  have hd : 0≤ 16*m*(m-5*t/8)-1 := by dsimp only [m]; nlinarith only [sq_nonneg (t^2)]
  have hk : 0≤ m*k-1 := by dsimp only [m,k]; nlinarith only [sq_nonneg (t^2)]
  have hxu : x*u+5*x^2*t/8≤ m*x^2+4*m*u^2 := by
    apply (mul_le_mul_iff_right₀ (show 0< 16*m by positivity)).mp
    nlinarith only [sq_nonneg (8*m*u-x),mul_nonneg hd (sq_nonneg x)]
  have hz : 3*t*z/2≤ 3*m*z^2+3*t^2*k/16 := by
    apply (mul_le_mul_iff_right₀ (show 0< 16*m by positivity)).mp
    nlinarith only [sq_nonneg (4*m*z-t),mul_nonneg (sq_nonneg t) hk]
  have hmajor : x*u+3*t*z/2+5*x^2*t/8 ≤ m*(1-2*t^2)+3*t^2*k/16 := by
    linarith only [hxu,hz,mul_le_mul_of_nonneg_left he hm.le]
  apply hmajor.trans
  dsimp only [m,k]
  have hquart := mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr htmax)
  have hmax := mul_nonneg (sq_nonneg (t-2/5))
    (show 0≤ (535/384)*t+(535/384)*(4/5)-57/128 by linarith only [ht])
  nlinarith only [hquart,hmax,pow_nonneg ht 3]

theorem septic_laurent_remainder_bound (g : ℕ → ℂ)
    (he : ∑ j∈range 4, (j+1:ℝ)*‖g (j+2)‖^2≤ 1) :
    ‖laurentRemainder7 g‖≤ 9/25 := by
  have e : ‖g 2‖^2+2*‖g 3‖^2+3*‖g 4‖^2+4*‖g 5‖^2≤ 1 := by
    norm_num [sum_range_succ] at he; linarith only [he]
  have h : ‖laurentRemainder7 g‖≤‖g 2*g 5‖+‖3*g 3*g 4/2‖+‖5*(g 2)^2*g 3/8‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  apply h.trans
  simpa [norm_div,norm_mul,norm_pow] using
    septic_remainder_majorant ‖g 2‖ ‖g 3‖ ‖g 4‖ ‖g 5‖ (norm_nonneg _) e



def LaurentFirstMoment (n : ℕ) (R : (ℕ → ℂ) → ℂ) : Prop :=
  ∀ (p : ℂ[X]), p.Monic → p.natDegree = n → IsCentered p →
    ∀ (g H : ℂ → ℂ), g 0 = 1 → AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
    (∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) →
    (∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) →
    ∃ ζ : Fin (n - 1) → ℂ, (∀ i, IsCriticalPoint p (ζ i)) ∧
      iteratedDeriv n H 0 / (n.factorial : ℂ) =
        (1 / (2 * n) : ℝ) • (∑ i, p.eval (ζ i)) + R (fun j => PowerSeries.coeff j (analyticTaylorSeries g))

theorem quintic_laurent_first_moment : LaurentFirstMoment 5 laurentRemainder5 := by
  intro p hp hd hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨g0, g1, u0, hsqrt, he⟩ := exterior_inverse_jet_equations p 5 hp hd (by decide)
    hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨ζ, S, hζ, _, hs, hmean⟩ := exists_critical_value_first_moment p 5 (by decide) hp hd
  refine ⟨ζ, hζ, ?_⟩
  have hc' : p.coeff 4 = 0 := by simpa [IsCentered, hd] using hc
  have hh := identity5 p hp hd hc' _ _ S g0 g1 u0 hsqrt he hs
  simp only [Nat.reduceSub, Nat.cast_ofNat] at hmean
  rw [← hmean, laurent_remainder5_of_sqrt _ _ u0 hsqrt] at hh
  rw [← analyticTaylorSeries_coeff, hh, Complex.real_smul]
  push_cast; ring

theorem sextic_laurent_first_moment : LaurentFirstMoment 6 laurentRemainder6 := by
  intro p hp hd hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨g0, g1, u0, hsqrt, he⟩ := exterior_inverse_jet_equations p 6 hp hd (by decide)
    hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨ζ, S, hζ, _, hs, hmean⟩ := exists_critical_value_first_moment p 6 (by decide) hp hd
  refine ⟨ζ, hζ, ?_⟩
  have hc' : p.coeff 5 = 0 := by simpa [IsCentered, hd] using hc
  have hh := identity6 p hp hd hc' _ _ S g0 g1 u0 hsqrt he hs
  simp only [Nat.reduceSub, Nat.cast_ofNat] at hmean
  rw [← hmean, laurent_remainder6_of_sqrt _ _ u0 hsqrt] at hh
  rw [← analyticTaylorSeries_coeff, hh, Complex.real_smul]
  push_cast; ring

theorem septic_laurent_first_moment : LaurentFirstMoment 7 laurentRemainder7 := by
  intro p hp hd hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨g0, g1, u0, hsqrt, he⟩ := exterior_inverse_jet_equations p 7 hp hd (by decide)
    hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨ζ, S, hζ, _, hs, hmean⟩ := exists_critical_value_first_moment p 7 (by decide) hp hd
  refine ⟨ζ, hζ, ?_⟩
  have hc' : p.coeff 6 = 0 := by simpa [IsCentered, hd] using hc
  have hh := identity7 p hp hd hc' _ _ S g0 g1 u0 hsqrt he hs
  simp only [Nat.reduceSub, Nat.cast_ofNat] at hmean
  rw [← hmean, laurent_remainder7_of_sqrt _ _ u0 hsqrt] at hh
  rw [← analyticTaylorSeries_coeff, hh, Complex.real_smul]
  push_cast; ring








end PowerSeriesAndSqrt

private theorem scaled_remainder_bound (n N : ℕ) (K a : ℝ) (ha : 0<a)
    (R : (ℕ → ℂ) → ℂ) (G : ℕ → ℂ)
    (hh : R G=(a:ℂ)^n*R (fun j => G j/(a:ℂ)^j))
    (hb : ∀ U : ℕ → ℂ, ∑ j∈range N, (j+1:ℝ)*‖U (j+2)‖^2≤1 → ‖R U‖≤K)
    (he : ∑ j∈range N, (j+1:ℝ)*(‖G (j+2)‖/a^(j+2))^2≤1) :
    ‖R G‖≤K*a^n := by
  have he' := hb (fun j => G j/(a:ℂ)^j) (by
    simpa only [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] using he)
  rw [hh,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,mul_comm K]
  exact mul_le_mul_of_nonneg_left he' (pow_nonneg ha.le _)

private theorem first_moment_im_le (n : ℕ) (hn : 2≤n) (R : (ℕ → ℂ) → ℂ)
    (htrace : LaurentFirstMoment n R) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hc : IsCentered p) (τ T : ℝ) (hi : ∀ ζ, IsCriticalPoint p ζ → (p.eval ζ).im≤τ)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t)
    (hR : ‖R (fun j => PowerSeries.coeff j (analyticTaylorSeries g))‖≤T) :
    (iteratedDeriv n H 0/(n.factorial:ℂ)).im≤(1/(2*n):ℝ)*((n:ℝ)-1)*τ+T := by
  obtain ⟨ζ,hζ,hc₀⟩ := htrace p hp hd hc g H hg0 hga hg hH0 hHa hH
  have hs : ∑ i, (p.eval (ζ i)).im ≤ ∑ _i : Fin (n-1), τ := sum_le_sum fun i _ => hi _ (hζ i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega : 1≤n),
    Nat.cast_one] at hs
  have he := (Complex.im_le_norm _).trans hR
  rw [hc₀,add_im,smul_im,Complex.im_sum]
  change 1/(2*n:ℝ)*(∑ i, (p.eval (ζ i)).im) + _ ≤ _
  rw [mul_assoc (1/(2*n:ℝ))]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) he

/-- The imaginary part of the first critical-value moment is of order τ.
Only the nonlinear remainder pays the exterior area bound on the moved interval. -/
theorem moved_interval_first_moment_im_le (n : ℕ) (K : ℝ)
    (hnK : (n=5 ∧ K=9/50) ∨ (n=6 ∧ K=27/100) ∨ (n=7 ∧ K=9/25))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (τ : ℝ) (ht : 0≤τ) (ht₁ : τ≤1/100)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧
      p.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ))
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    max 0 (iteratedDeriv n H 0/(n.factorial:ℂ)).im ≤
      (1/(2*n):ℝ)*((n:ℝ)-1)*τ+K*(3/5) := by
  have hn : 2≤n := by rcases hnK with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  have hK : 0≤K := by rcases hnK with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  apply max_le (by have hn' : (2:ℝ)≤n := by exact_mod_cast hn
                   have : 0≤(n:ℝ)-1 := by linarith
                   positivity)
  have hi (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : (p.eval ζ).im≤τ := by
    obtain ⟨r,hr,he⟩ := hcv ζ hζ
    rw [he]
    exact mobius_imaginary_real_im_le τ r ht hr
  let a := (3/5:ℝ)^((p.natDegree:ℝ)⁻¹)
  have ha : 0<a := Real.rpow_pos_of_pos (by norm_num) _
  have ha₀ : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have han : a^n=3/5 := by rw [←hd]; exact Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  let G := fun j => PowerSeries.coeff j (analyticTaylorSeries g)
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hg' := Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hg
  have harea := moved_interval_exterior_area p hp (by omega) hc τ ht ht₁ hcv g hg0 (hga 0 h0) hg'
  rcases hnK with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply first_moment_im_le 5 (by decide) _ quintic_laurent_first_moment p hp hd hc τ _ hi
      g H hg0 hga hg hH0 hHa hH
    rw [←han]
    apply scaled_remainder_bound 5 2 (9/50) a ha _ G _ _ (harea 2 (by omega))
    · dsimp only [laurentRemainder5]
      field_simp
    · intro U hU
      apply (quintic_laurent_remainder_bound U hU).trans
      have hs : (7/5:ℝ) ≤ Real.sqrt 2 := by
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2), Real.sqrt_nonneg 2]
      apply (div_le_iff₀ (by positivity : 0<4*Real.sqrt 2)).mpr
      linarith only [hs]
  · apply first_moment_im_le 6 (by decide) _ sextic_laurent_first_moment p hp hd hc τ _ hi
      g H hg0 hga hg hH0 hHa hH
    rw [←han]
    apply scaled_remainder_bound 6 3 _ a ha _ G _ sextic_laurent_remainder_bound (harea 3 (by omega))
    dsimp only [laurentRemainder6]
    field_simp
  · apply first_moment_im_le 7 (by decide) _ septic_laurent_first_moment p hp hd hc τ _ hi
      g H hg0 hga hg hH0 hHa hH
    rw [←han]
    apply scaled_remainder_bound 7 4 _ a ha _ G _ septic_laurent_remainder_bound (harea 4 (by omega))
    dsimp only [laurentRemainder7]
    field_simp




theorem prove_H3 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro n hn5 hn7 τ G hτ_pos hτ_le hGm hGd hGc hGcrit φ g hφ_diff hφ0 hφ_eq hg_diff hg0 hg_sq
  have hφ_an : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := hφ_diff.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := hg_diff.analyticOnNhd isOpen_ball
  have hφ_hom : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial G) t (φ t) = 1 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [homogenizedPolynomial_eval_zero G hGm, hφ0, one_pow]
    · rw [homogenizedPolynomial_eval_nonzero G t (φ t) ht0, hGd]
      exact hφ_eq t ht ht0
  have hGcrit' : ∀ ζ, IsCriticalPoint G ζ → ∃ r : ℝ, |r| ≤ 1 ∧ G.eval ζ = mobius ((τ : ℂ) * I) (r : ℂ) := by
    intro ζ hζ
    obtain ⟨r, hr, heq⟩ := hGcrit ζ hζ
    refine ⟨r, hr, ?_⟩
    simpa only [mobius, mul_assoc, mul_comm (I) (τ : ℂ)] using heq
  have hGcent : IsCentered G := by simpa [IsCentered, hGd] using hGc
  have hg_jac : ∀ t ∈ ball (0 : ℂ) 1, g t ^ 2 = exteriorJacobian φ t := hg_sq
  let K : ℝ := if n = 5 then (9 / 50 : ℝ) else if n = 6 then 27 / 100 else 9 / 25
  have hnK : (n = 5 ∧ K = 9 / 50) ∨ (n = 6 ∧ K = 27 / 100) ∨ (n = 7 ∧ K = 9 / 25) := by
    have hcases : n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hcases with h | h | h <;> simp [K, h]
  have hmain := moved_interval_first_moment_im_le n K hnK G hGm hGd hGcent τ hτ_pos.le hτ_le
    hGcrit' φ g hφ0 hφ_an hφ_hom hg0 hg_an hg_jac
  have hle : (iteratedDeriv n g 0 / (n.factorial : ℂ)).im ≤
      (1 / (2 * n) : ℝ) * ((n : ℝ) - 1) * τ + K * (3 / 5) :=
    (le_max_right 0 _).trans hmain
  have heq : (1 / (2 * n) : ℝ) * ((n : ℝ) - 1) * τ + K * (3 / 5) =
      ((n : ℝ) - 1) / (2 * (n : ℝ)) * τ + K * (3 / 5) := by ring
  simpa only [K, heq] using hle

end

end Erdos114H4R2H3CurvedH3

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H4_R1.H3 :=
  Erdos114H4R2H3CurvedH3.prove_H3

