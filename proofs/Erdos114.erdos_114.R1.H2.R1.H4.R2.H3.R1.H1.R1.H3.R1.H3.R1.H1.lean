import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1.H1`:
1. Circular-arc exterior area bound via `f_s(z) = z(sz+1)/(z+s)` + Gronwall area theorem +
   Degree 5/6/7 trace identities + small Laurent remainder bounds, giving
   `b*c - κ*gr*δ ≤ ⟪h_n(p), u⟫_ℝ`.
2. Closed-unit-disk Parseval bound `‖h_{2n}(Q)‖ ≤ H_n` from the universal length bound `hU`.
3. Scaled closed-disk remainder bound `‖h_n(q) - (1/(2n)) ∑ q(ζ_i)‖ ≤ κ_n * r`.
-/

namespace Erdos114H4R2H3ArcH1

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








/-- Moving the center of the chord disk towards its arc by two fifths of
the half-diameter increases the radius by a factor of at most 27/25.
The signed projection is retained for the coefficient estimate. -/
theorem shifted_chord_disk_geometry (u v : ℂ) (C δ : ℝ) (hu : ‖u‖=1)
    (hv : ‖v‖=1) (hC : 0< C) (hδ : 0<δ) (hsq : C^2+δ^2=1)
    (hball : ‖v-C • u‖≤δ) :
    C ≤ ⟪v,u⟫_ℝ ∧ ‖v-(C+(2/5)*δ) • u‖ ≤ (27/25)*δ := by
  have hs := (sq_le_sq₀ (norm_nonneg _) hδ.le).mpr hball
  rw [norm_sub_sq_real,hv,norm_smul,Real.norm_eq_abs,abs_of_pos hC,hu,
    real_inner_smul_right] at hs
  have hproj : C ≤ ⟪v,u⟫_ℝ := by
    by_contra! h
    nlinarith only [hs,hsq,mul_pos hC (sub_pos.mpr h)]
  refine ⟨hproj,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real,hv,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hu,
    real_inner_smul_right]
  nlinarith only [hs, mul_nonneg hδ.le (sub_nonneg.mpr hproj),sq_nonneg δ]


end PowerSeriesAndSqrt

namespace QuarticGapProof

noncomputable section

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
    beta_kernel_ofReal s t x (by simpa only [Set.uIcc_of_le zero_le_one] using hx)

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

def pochhammerCoefficient (a : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a / (k.factorial : ℝ)

theorem pochhammerCoefficient_pos (a : ℝ) (ha : 0 < a) (k : ℕ) :
    0 < pochhammerCoefficient a k :=
  div_pos (ascPochhammer_pos k a ha) (by positivity)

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

theorem positive_gamma_ratio_beta (x : ℝ) (hx : 0 < x) :
    Real.Gamma x / Real.Gamma ((1 + x) / 2) ^ 2 =
      1 / (x * realBetaIntegral ((1 + x) / 2) ((1 + x) / 2)) := by
  have ha : 0 < (1 + x) / 2 := by linarith
  have hg := (Real.Gamma_pos_of_pos ha).ne'
  have hgx := (Real.Gamma_pos_of_pos hx).ne'
  rw [realBetaIntegral_eq_gamma _ _ ha ha,
    show (1 + x) / 2 + (1 + x) / 2 = x + 1 by ring, Real.Gamma_add_one hx.ne']
  field_simp



theorem beta5_lo : (52827 / 12500 : ℝ) ≤ realBetaIntegral (2 / 5) (2 / 5) := by
  have hsum : (2788231 / 1000000 : ℝ) ≤ betaHalfPartial (2 / 5) 24 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (2 / 5 : ℝ)) ^ 5 = 8 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (2 / 5 : ℝ)) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : (378929 / 250000 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (2 / 5 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (2 / 5) (by norm_num) (by norm_num) 24).1
  have hm := mul_le_mul hpref hsum (by norm_num) (by positivity)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta5_hi : realBetaIntegral (3 / 5) (3 / 5) ≤ (48307 / 20000 : ℝ) := by
  have hsum : betaHalfPartial (3 / 5) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (3 / 5) ≤
      (1830489 / 1000000 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (3 / 5 : ℝ)) ^ 5 = 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 5 : ℝ)) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : 2 * (1 / 2 : ℝ) ^ (3 / 5 : ℝ) ≤ (329877 / 250000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by norm_num)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (3 / 5) (by norm_num) (by norm_num) 24).2
  have hsnonneg : 0 ≤ betaHalfPartial (3 / 5) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (3 / 5) :=
    add_nonneg (Finset.sum_nonneg fun k _ => betaHalfTerm_nonneg _ (by norm_num) (by norm_num) k)
      (by positivity)
  have hm := mul_le_mul hpref hsum hsnonneg (by norm_num)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta6_lo : (80201 / 20000 : ℝ) ≤ realBetaIntegral (5 / 12) (5 / 12) := by
  have hsum : (2676391 / 1000000 : ℝ) ≤ betaHalfPartial (5 / 12) 24 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (5 / 12 : ℝ)) ^ 12 = 128 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (5 / 12 : ℝ)) 12,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : (1498307 / 1000000 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (5 / 12 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (by positivity)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (5 / 12) (by norm_num) (by norm_num) 24).1
  have hm := mul_le_mul hpref hsum (by norm_num) (by positivity)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta6_hi : realBetaIntegral (7 / 12) (7 / 12) ≤ (251903 / 100000 : ℝ) := by
  have hsum : betaHalfPartial (7 / 12) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (7 / 12) ≤
      (94357 / 50000 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (7 / 12 : ℝ)) ^ 12 = 32 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (7 / 12 : ℝ)) 12,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : 2 * (1 / 2 : ℝ) ^ (7 / 12 : ℝ) ≤ (33371 / 25000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (by norm_num)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (7 / 12) (by norm_num) (by norm_num) 24).2
  have hsnonneg : 0 ≤ betaHalfPartial (7 / 12) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (7 / 12) :=
    add_nonneg (Finset.sum_nonneg fun k _ => betaHalfTerm_nonneg _ (by norm_num) (by norm_num) k)
      (by positivity)
  have hm := mul_le_mul hpref hsum hsnonneg (by norm_num)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta7_lo : (386573 / 100000 : ℝ) ≤ realBetaIntegral (3 / 7) (3 / 7) := by
  have hsum : (325181 / 125000 : ℝ) ≤ betaHalfPartial (3 / 7) 24 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (3 / 7 : ℝ)) ^ 7 = 16 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 7 : ℝ)) 7,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : (742997 / 500000 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (3 / 7 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by positivity)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (3 / 7) (by norm_num) (by norm_num) 24).1
  have hm := mul_le_mul hpref hsum (by norm_num) (by positivity)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta7_hi : realBetaIntegral (4 / 7) (4 / 7) ≤ (64921 / 25000 : ℝ) := by
  have hsum : betaHalfPartial (4 / 7) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (4 / 7) ≤
      (12059 / 6250 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (4 / 7 : ℝ)) ^ 7 = 8 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (4 / 7 : ℝ)) 7,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : 2 * (1 / 2 : ℝ) ^ (4 / 7 : ℝ) ≤ (1345901 / 1000000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by norm_num)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (4 / 7) (by norm_num) (by norm_num) 24).2
  have hsnonneg : 0 ≤ betaHalfPartial (4 / 7) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (4 / 7) :=
    add_nonneg (Finset.sum_nonneg fun k _ => betaHalfTerm_nonneg _ (by norm_num) (by norm_num) k)
      (by positivity)
  have hm := mul_le_mul hpref hsum hsnonneg (by norm_num)
  norm_num at hm; linarith

end

end QuarticGapProof

open QuarticGapProof Polynomial

section CircleIntegral

noncomputable section

private noncomputable def complexMulEquiv (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc)).restrictScalars ℝ

private lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

private lemma le_hausdorffMeasure_one_image_of_norm_ge {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    ENNReal.ofReal c * volume s ≤ (μH[1] : Measure ℂ) (f '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · let g : ℂ → ℝ := Function.invFunOn f s
      have hleft : ∀ x ∈ s, g (f x) = x := by
        intro x hx
        have hx' : f x ∈ f '' s := ⟨x, hx, rfl⟩
        have hmem : g (f x) ∈ s := Function.invFunOn_mem hx'
        have hfeq : f (g (f x)) = f x := Function.invFunOn_eq hx'
        have hle := hf (g (f x)) hmem x hx
        rw [hfeq, sub_self, norm_zero] at hle
        have h0 : ‖g (f x) - x‖ = 0 :=
          le_antisymm (by nlinarith [norm_nonneg (g (f x) - x)]) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) g (f '' s) := by
        refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
        rcases hu with ⟨x, hx, rfl⟩
        rcases hv with ⟨y, hy, rfl⟩
        rw [hleft x hx, hleft y hy, dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc)]
        have h1 := hf x hx y hy
        rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
        exact h1
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real] at h1
      have himg : g '' (f '' s) = s := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [hleft y hy]
        · intro hx
          exact ⟨f x, ⟨x, hx, rfl⟩, hleft x hx⟩
      rw [himg] at h1
      have hcoe : ((Real.toNNReal c⁻¹ : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ :=
        ENNReal.ofReal_inv_of_pos hc_pos
      rw [hcoe] at h1
      have hne0 : ENNReal.ofReal c ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hc_pos]
      have hnetop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
      calc ENNReal.ofReal c * volume s
          ≤ ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * (μH[1] : Measure ℂ) (f '' s)) := by gcongr
        _ = (ENNReal.ofReal c * (ENNReal.ofReal c)⁻¹) * (μH[1] : Measure ℂ) (f '' s) := by
            rw [mul_assoc]
        _ = (μH[1] : Measure ℂ) (f '' s) := by
            rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

private def gridPt (a b : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (M : ℝ))

private lemma gridPt_zero (a b : ℝ) (M : ℕ) : gridPt a b M 0 = a := by
  simp [gridPt]

private lemma gridPt_end (a b : ℝ) {M : ℕ} (hM : 0 < M) : gridPt a b M M = b := by
  unfold gridPt
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma gridPt_sub_succ (a b : ℝ) (M j : ℕ) :
    gridPt a b M (j + 1) - gridPt a b M j = (b - a) / (M : ℝ) := by
  unfold gridPt
  push_cast
  ring

private lemma gridPt_mono {a b : ℝ} (hab : a ≤ b) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridPt a b M i ≤ gridPt a b M j := by
  unfold gridPt
  have hstep : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

private lemma gridPt_Icc_subset {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Set.Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Set.Icc a b := by
  intro x hx
  have hlo : a ≤ gridPt a b M j :=
    (gridPt_zero a b M).symm.trans_le (gridPt_mono hab M (Nat.zero_le j))
  have hhi : gridPt a b M (j + 1) ≤ b :=
    (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq (gridPt_end a b hM)
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private lemma Icc_eq_biUnion_grid {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Set.Icc a b = ⋃ j ∈ Finset.range M, Set.Icc (gridPt a b M j) (gridPt a b M (j + 1)) := by
  ext x
  simp only [Set.mem_Icc, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, hM, ?_, ?_⟩ <;> simp [gridPt, le_antisymm hxb hax]
    · have hstep_pos : 0 < (b - a) / (M : ℝ) :=
        div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM)
      let k := min (M - 1) (Nat.floor ((x - a) / ((b - a) / (M : ℝ))))
      refine ⟨k, by omega, ?_, ?_⟩
      · unfold gridPt
        have hk : (k : ℝ) ≤ (x - a) / ((b - a) / (M : ℝ)) := by
          have h1 : (k : ℝ) ≤ (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
          exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) (le_of_lt hstep_pos)))
        have hmul := (le_div_iff₀ hstep_pos).mp hk
        linarith
      · by_cases htop : M - 1 ≤ Nat.floor ((x - a) / ((b - a) / (M : ℝ)))
        · have hk : k = M - 1 := min_eq_left htop
          rw [hk, show M - 1 + 1 = M by omega, gridPt_end a b hM]
          exact hxb
        · have hk : k = Nat.floor ((x - a) / ((b - a) / (M : ℝ))) := min_eq_right (by omega)
          rw [hk]
          unfold gridPt
          have hltf : (x - a) / ((b - a) / (M : ℝ)) <
              (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hmul := (div_lt_iff₀ hstep_pos).mp hltf
          push_cast
          linarith
  · rintro ⟨j, hj, h1, h2⟩
    exact gridPt_Icc_subset hab hM hj ⟨h1, h2⟩

private lemma hausdorffMeasure_one_image_grid_sum {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Set.Icc a b)) (hinj : InjOn γ (Set.Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Set.Icc a b) =
      ∑ j ∈ Finset.range M, (μH[1] : Measure ℂ) (γ '' Set.Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
  let E : Set ℂ := γ '' ((Finset.range (M + 1)).image (gridPt a b M) : Set ℝ)
  have hE_zero : (μH[1] : Measure ℂ) E = 0 :=
    hausdorffMeasure_one_finite_eq_zero ((Finset.finite_toSet _).image γ)
  have hpiece_eq : ∀ j ∈ Finset.range M,
      (μH[1] : Measure ℂ) (γ '' Set.Icc (gridPt a b M j) (gridPt a b M (j + 1))) =
        (μH[1] : Measure ℂ) (γ '' Set.Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    refine le_antisymm ?_ (measure_mono (image_mono Set.Ioo_subset_Icc_self))
    have hsub : γ '' Set.Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆
        γ '' Set.Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨x, ⟨h1, h2⟩, rfl⟩
    have hpair_zero : (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} = 0 :=
      hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _)
    calc (μH[1] : Measure ℂ) (γ '' Set.Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ (μH[1] : Measure ℂ) (γ '' Set.Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
            {γ (gridPt a b M j), γ (gridPt a b M (j + 1))}) := measure_mono hsub
      _ ≤ (μH[1] : Measure ℂ) (γ '' Set.Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} :=
          measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (γ '' Set.Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
          rw [hpair_zero, add_zero]
  have hmeas : ∀ j ∈ Finset.range M,
      MeasurableSet (γ '' Set.Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    have hj' : j < M := Finset.mem_range.mp hj
    have hle : gridPt a b M j ≤ gridPt a b M (j + 1) := gridPt_mono hab M (Nat.le_succ j)
    have hkc : IsCompact (γ '' Set.Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono (gridPt_Icc_subset hab hM hj'))
    have hset : γ '' Set.Ioo (gridPt a b M j) (gridPt a b M (j + 1)) =
        (γ '' Set.Icc (gridPt a b M j) (gridPt a b M (j + 1))) \
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, Set.Ioo_subset_Icc_self hx, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := hinj (gridPt_Icc_subset hab hM hj' (Set.Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (left_mem_Icc.mpr hle)) h1
          linarith [hx.1]
        · have := hinj (gridPt_Icc_subset hab hM hj' (Set.Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (right_mem_Icc.mpr hle)) h2
          linarith [hx.2]
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne hx.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne hx.2 fun h => hne (Or.inr (by rw [h]; rfl))
    rw [hset]
    exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
  have hdisj : PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun j => γ '' Set.Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hi' : i < M := Finset.mem_range.mp hi
    have hj' : j < M := Finset.mem_range.mp hj
    have hxe : x = y := hinj (gridPt_Icc_subset hab hM hi' (Set.Ioo_subset_Icc_self hx))
      (gridPt_Icc_subset hab hM hj' (Set.Ioo_subset_Icc_self hy)) hxy.symm
    subst hxe
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := gridPt_mono hab M (show i + 1 ≤ j by omega)
      linarith [hx.2, hy.1]
    · have := gridPt_mono hab M (show j + 1 ≤ i by omega)
      linarith [hy.2, hx.1]
  have hunion : γ '' Set.Icc a b ⊆
      (⋃ j ∈ Finset.range M, γ '' Set.Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Icc_eq_biUnion_grid hab hM] at hx
    rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    rcases eq_or_lt_of_le hxj.1 with rfl | h1
    · exact Or.inr ⟨gridPt a b M j, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
    · rcases eq_or_lt_of_le hxj.2 with rfl | h2
      · exact Or.inr ⟨gridPt a b M (j + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ⟨x, ⟨h1, h2⟩, rfl⟩⟩)
  have hrev : (⋃ j ∈ Finset.range M, γ '' Set.Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ⊆ γ '' Set.Icc a b :=
    iUnion₂_subset fun j hj => image_mono (Set.Ioo_subset_Icc_self.trans (gridPt_Icc_subset hab hM (Finset.mem_range.mp hj)))
  have heq_open : (μH[1] : Measure ℂ) (γ '' Set.Icc a b) =
      (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Set.Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    refine le_antisymm ?_ (measure_mono hrev)
    calc (μH[1] : Measure ℂ) (γ '' Set.Icc a b)
        ≤ (μH[1] : Measure ℂ) ((⋃ j ∈ Finset.range M, γ '' Set.Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E) :=
          measure_mono hunion
      _ ≤ (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Set.Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) E := measure_union_le _ _
      _ = _ := by rw [hE_zero, add_zero]
  rw [heq_open, measure_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun j hj => (hpiece_eq j hj).symm

private lemma le_hausdorffMeasure_one_image_Icc {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Icc a b)) :
    ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) ≤ (μH[1] : Measure ℂ) (γ '' Set.Icc a b) := by
  have hcont : ContinuousOn γ (Set.Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same, ENNReal.ofReal_zero]
    exact bot_le
  have happrox : ∀ ε > 0,
      ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)) ≤ (μH[1] : Measure ℂ) (γ '' Set.Icc a b) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Set.Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) ≤
          (μH[1] : Measure ℂ) (γ '' Set.Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Set.Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hmvt : ∀ x ∈ Set.Icc t₀ t₁, ∀ y ∈ Set.Icc t₀ t₁,
          ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ ≤ ε * ‖x - y‖ := by
        intro x hx y hy
        let g : ℝ → ℂ := fun t => γ t - (t : ℂ) * γ' t₀
        have hg_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt g (γ' t - γ' t₀) t := by
          intro t ht
          have h1 := hderiv t (hsub ht)
          have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * γ' t₀) (γ' t₀) t := by
            have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
            simpa using hof.mul_const (γ' t₀)
          exact h1.sub h2
        have hg_bound : ∀ t ∈ Set.Icc t₀ t₁, ‖deriv g t‖ ≤ ε := by
          intro t ht
          rw [(hg_deriv t ht).deriv]
          have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, hlen]
          exact le_of_lt (by simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist)
        have hconv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hg_deriv t ht).differentiableAt) hg_bound hy hx
        have hgeq : g x - g y = (γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀ := by
          simp only [g, Complex.ofReal_sub]; ring
        rwa [hgeq] at hconv
      have hvol : volume (Set.Icc t₀ t₁) = ENNReal.ofReal ((b - a) / (M : ℝ)) := by
        rw [Real.volume_Icc, hlen]
      have hlb := le_hausdorffMeasure_one_image_of_norm_ge (f := γ) (s := Set.Icc t₀ t₁)
        (c := max 0 (‖γ' t₀‖ - ε)) (le_max_left _ _) (fun x hx y hy => ?_)
      · rw [hvol, ← ENNReal.ofReal_mul (le_max_left _ _)] at hlb
        exact hlb
      · rcases le_or_gt (‖γ' t₀‖ - ε) 0 with hneg | hpos
        · rw [max_eq_left hneg, zero_mul]; exact norm_nonneg _
        · rw [max_eq_right (le_of_lt hpos)]
          have hm := hmvt x hx y hy
          have htri : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ - ‖γ x - γ y‖ ≤
              ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ := by
            have h := norm_sub_norm_le (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)
            rwa [norm_sub_rev (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)] at h
          have hnorm_eq : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
            rw [norm_mul, Complex.norm_real]
          nlinarith
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Set.Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (Nat.le_succ j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ ≤
          (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ)) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Set.Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Set.Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_le : ∀ t ∈ Set.Icc t₀ t₁, ‖γ' t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle hi1 intervalIntegrable_const hdiff_le
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
        ≤ ENNReal.ofReal (∑ j ∈ Finset.range M,
            max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ Finset.range M,
              (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
              2 * ε * (b - a) =
              ∑ j ∈ Finset.range M,
                ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                  2 * ε * ((b - a) / (M : ℝ))) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_step]
          rw [h1]
          refine Finset.sum_le_sum fun j hj => ?_
          have hr := hriem j hj
          have hm : ‖γ' (gridPt a b M j)‖ - ε ≤ max 0 (‖γ' (gridPt a b M j)‖ - ε) :=
            le_max_right _ _
          nlinarith
      _ = ∑ j ∈ Finset.range M,
            ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (le_max_left _ _) (le_of_lt hstep_pos)
      _ ≤ ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Set.Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
          Finset.sum_le_sum fun j hj => hcell j hj
  by_cases htop : (μH[1] : Measure ℂ) (γ '' Set.Icc a b) = ⊤
  · rw [htop]; exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hlb := happrox _ hε
    rw [ENNReal.ofReal_le_iff_le_toReal htop] at hlb
    have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have hba : b - a ≠ 0 := by linarith
      field_simp [hba]
    linarith

-- Section 2: Model petal parameterization for z^n - 1

private lemma hausdorffMeasure_one_image_Icc_le {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Set.Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  have hcont : ContinuousOn γ (Set.Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Set.Icc_self, image_singleton, hausdorffMeasure_one_finite_eq_zero (finite_singleton _)]
    exact bot_le
  have happrox : ∀ ε > 0,
      (μH[1] : Measure ℂ) (γ '' Set.Icc a b) ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Set.Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        (μH[1] : Measure ℂ) (γ '' Set.Icc (gridPt a b M j) (gridPt a b M (j + 1))) ≤
          ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Set.Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hderiv_bound : ∀ t ∈ Set.Icc t₀ t₁, ‖deriv γ t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        rw [(hderiv t (hsub ht)).deriv]
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have hlip : LipschitzOnWith (Real.toNNReal (‖γ' t₀‖ + ε)) γ (Set.Icc t₀ t₁) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal _ (by linarith [norm_nonneg (γ' t₀)])]
        exact (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hderiv t (hsub ht)).differentiableAt) hderiv_bound hy hx
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc, hlen] at h1
      have hcoe : ((Real.toNNReal (‖γ' t₀‖ + ε) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (‖γ' t₀‖ + ε) := rfl
      rw [hcoe, ← ENNReal.ofReal_mul (by linarith [norm_nonneg (γ' t₀)])] at h1
      exact h1
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Set.Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (Nat.le_succ j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ)) ≤
          ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Set.Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Set.Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_ge : ∀ t ∈ Set.Icc t₀ t₁, ‖γ' t₀‖ - ε ≤ ‖γ' t‖ := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hi1 hdiff_ge
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Set.Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ ∑ j ∈ Finset.range M,
            ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) :=
          Finset.sum_le_sum fun j hj => hcell j hj
      _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
            (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (by linarith [norm_nonneg (γ' (gridPt a b M j))]) (le_of_lt hstep_pos)
      _ ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ Finset.range M,
              (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
              2 * ε * (b - a) =
              ∑ j ∈ Finset.range M,
                ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                  2 * ε * ((b - a) / (M : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_step]
          rw [h1]
          refine Finset.sum_le_sum fun j hj => ?_
          have hr := hriem j hj
          nlinarith
  have hfin : (μH[1] : Measure ℂ) (γ '' Set.Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (happrox 1 zero_lt_one)
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
  have hub := happrox _ hε
  rw [← ENNReal.ofReal_toReal hfin] at hub
  have hle := (ENNReal.ofReal_le_ofReal_iff (by
    have hint_nn : 0 ≤ ∫ t in a..b, ‖γ' t‖ :=
      intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
    nlinarith)).mp hub
  have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
    have hba : b - a ≠ 0 := by linarith
    field_simp [hba]
  linarith

private lemma hausdorffMeasure_one_image_Icc_eq {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Set.Icc a b) = ∫⁻ t in Set.Icc a b, ENNReal.ofReal ‖γ' t‖ := by
  have heq : (μH[1] : Measure ℂ) (γ '' Set.Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) :=
    le_antisymm (hausdorffMeasure_one_image_Icc_le hab hinj hderiv hcont')
      (le_hausdorffMeasure_one_image_Icc hab hinj hderiv hcont')
  rw [heq, intervalIntegral.integral_of_le hab]
  have hint : IntegrableOn (fun t => ‖γ' t‖) (Set.Ioc a b) volume :=
    (hcont'.norm.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => norm_nonneg _)]
  exact setLIntegral_congr MeasureTheory.Ioc_ae_eq_Icc

private lemma hausdorffMeasure_one_image_Ioo_eq {a b : ℝ} (hab : a < b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Set.Ioo a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Ioo a b)) :
    MeasurableSet (γ '' Set.Ioo a b) ∧
    (μH[1] : Measure ℂ) (γ '' Set.Ioo a b) = ∫⁻ t in Set.Ioo a b, ENNReal.ofReal ‖γ' t‖ := by
  let c : ℕ → ℝ := fun k => a + (b - a) / ((k : ℝ) + 3)
  let d : ℕ → ℝ := fun k => b - (b - a) / ((k : ℝ) + 3)
  have hsub : ∀ k, Set.Icc (c k) (d k) ⊆ Set.Ioo a b := by
    intro k t ht
    have hpos : 0 < (b - a) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
    exact ⟨lt_of_lt_of_le (by linarith [ht.1]) ht.1, lt_of_le_of_lt ht.2 (by linarith [ht.2])⟩
  have hcd : ∀ k, c k ≤ d k := by
    intro k
    have h1 : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / 3 := by
      gcongr; linarith
    dsimp only [c, d]; linarith
  have hmono : Monotone (fun k => Set.Icc (c k) (d k)) := by
    intro j k hjk t ht
    have hle : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / ((j : ℝ) + 3) := by
      gcongr
    exact ⟨by dsimp only [c] at *; linarith [ht.1], by dsimp only [d] at *; linarith [ht.2]⟩
  have hunion : (⋃ k : ℕ, Set.Icc (c k) (d k)) = Set.Ioo a b := by
    refine Subset.antisymm (iUnion_subset hsub) fun t ht => ?_
    rw [mem_iUnion]
    have hmin : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / min (t - a) (b - t))
    refine ⟨k, ?_, ?_⟩
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [c]
      linarith [min_le_left (t - a) (b - t)]
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [d]
      linarith [min_le_right (t - a) (b - t)]
  have himg_union : γ '' Set.Ioo a b = ⋃ k : ℕ, γ '' Set.Icc (c k) (d k) := by
    rw [← hunion, image_iUnion]
  have hmeas : MeasurableSet (γ '' Set.Ioo a b) := by
    rw [himg_union]
    refine MeasurableSet.iUnion fun k => ?_
    have hcont_k : ContinuousOn γ (Set.Icc (c k) (d k)) :=
      fun t ht => (hderiv t (hsub k ht)).continuousAt.continuousWithinAt
    exact (isCompact_Icc.image_of_continuousOn hcont_k).isClosed.measurableSet
  refine ⟨hmeas, ?_⟩
  have hmono_img : Monotone (fun k => γ '' Set.Icc (c k) (d k)) :=
    fun j k hjk => image_mono (hmono hjk)
  rw [himg_union, hmono_img.measure_iUnion]
  have hstep : ∀ k, (μH[1] : Measure ℂ) (γ '' Set.Icc (c k) (d k)) =
      ∫⁻ t in Set.Icc (c k) (d k), ENNReal.ofReal ‖γ' t‖ := fun k =>
    hausdorffMeasure_one_image_Icc_eq (hcd k) (hinj.mono (hsub k))
      (fun t ht => hderiv t (hsub k ht)) (hcont'.mono (hsub k))
  simp_rw [hstep]
  have hlint_eq : ∀ k, ∫⁻ t in Set.Icc (c k) (d k), ENNReal.ofReal ‖γ' t‖ =
      ∫⁻ t : ℝ, (Set.Icc (c k) (d k)).indicator (fun s => ENNReal.ofReal ‖γ' s‖) t :=
    fun k => (lintegral_indicator measurableSet_Icc _).symm
  simp_rw [hlint_eq]
  rw [← lintegral_iSup']
  · rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ioo a b
    · rw [indicator_of_mem ht]
      have ht' := hunion ▸ ht
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp ht'
      refine le_antisymm ?_ (le_iSup_of_le k₀ (by rw [indicator_of_mem hk₀]))
      refine iSup_le fun k => ?_
      by_cases hk : t ∈ Set.Icc (c k) (d k)
      · rw [indicator_of_mem hk]
      · rw [indicator_of_notMem hk]; exact bot_le
    · rw [indicator_of_notMem ht]
      refine le_antisymm (iSup_le fun k => ?_) bot_le
      have hnot : t ∉ Set.Icc (c k) (d k) := fun hk => ht (hsub k hk)
      rw [indicator_of_notMem hnot]
  · intro k
    have hcont_k : ContinuousOn (fun s => ENNReal.ofReal ‖γ' s‖) (Set.Icc (c k) (d k)) :=
      ENNReal.continuous_ofReal.comp_continuousOn (hcont'.norm.mono (hsub k))
    exact (aemeasurable_indicator_iff measurableSet_Icc).mpr (hcont_k.aemeasurable measurableSet_Icc)
  · exact ae_of_all _ fun t j k hjk =>
      indicator_le_indicator_of_subset (hmono hjk) (fun _ => bot_le) t


private lemma hasStrictFDerivAt_of_complex_hasStrictDerivAt {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasStrictDerivAt f f' z) (hne : f' ≠ 0) :
    HasStrictFDerivAt f (complexMulEquiv f' hne : ℂ →L[ℝ] ℂ) z := by
  have h1 : HasStrictFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ) z :=
    hf.hasStrictFDerivAt.restrictScalars ℝ
  convert h1 using 1
  ext v
  simp [complexMulEquiv, mul_comm]

private lemma poly_derivative_ne_zero {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) : Q.derivative ≠ 0 := by
  intro h0
  have hsub : n - 1 + 1 = n := by omega
  have hc : (derivative Q).coeff (n - 1) = (n : ℂ) := by
    have h1 : (derivative Q).coeff (n - 1) = Q.coeff n * (n : ℂ) := by
      rw [Polynomial.coeff_derivative, hsub]
      have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hsub
      rw [hcast]
    rw [h1, ← hQd, hQm.coeff_natDegree, one_mul]
  rw [h0, Polynomial.coeff_zero] at hc
  exact Nat.cast_ne_zero.mpr (by omega) hc.symm

private lemma poly_norm_bound_of_eval_le {Q : ℂ[X]} (hQm : Q.Monic) (hQd : 1 ≤ Q.natDegree)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖Q.eval z‖ ≤ M → ‖z‖ ≤ R := by
  set n := Q.natDegree
  set K := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max 1 (M + K + 1), by positivity, fun z hz => ?_⟩
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := le_of_lt ((le_max_left _ _).trans_lt hgt)
  have hzMK : M + K + 1 < ‖z‖ := (le_max_right _ _).trans_lt hgt
  have hsum : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
    have h := congr_arg (Polynomial.eval z) hQm.as_sum
    simpa [n, Polynomial.eval_finsetSum] using h
  have hle : ‖z ^ n‖ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
    calc ‖z ^ n‖
        = ‖Q.eval z - ∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := by rw [hsum, add_sub_cancel_right]
      _ ≤ ‖Q.eval z‖ + ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := norm_sub_le _ _
      _ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
          gcongr; exact norm_sum_le _ _
  have hterm : ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ ≤ K * ‖z‖ ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
      (norm_nonneg _)
  have hpow1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  rw [norm_pow, hpow] at hle
  nlinarith

private lemma poly_roots_sub_C_nodup {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    (Q - C w).roots.Nodup ∧ (Q - C w).roots.card = n := by
  have hdeg : (Q - C w).natDegree = n := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hQd
    · rw [Polynomial.natDegree_C]; omega
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hcard : (Q - C w).roots.card = n := by
    rw [← hdeg]
    exact (IsAlgClosed.splits (Q - C w)).natDegree_eq_card_roots.symm
  refine ⟨?_, hcard⟩
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_contra hgt
  push Not at hgt
  have hmul : 2 ≤ (Q - C w).rootMultiplicity z := hgt
  have hdvd : (X - C z) ^ 2 ∣ Q - C w :=
    (Polynomial.le_rootMultiplicity_iff hne).1 hmul
  obtain ⟨q, hq⟩ := hdvd
  have hqz : Q.eval z = w := by
    have h0 := congr_arg (Polynomial.eval z) hq
    simp at h0
    exact sub_eq_zero.mp h0
  have hd := congr_arg Polynomial.derivative hq
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
    mul_one] at hd
  have hdz := congr_arg (Polynomial.eval z) hd
  simp at hdz
  exact hreg z hqz hdz

private lemma poly_regular_roots_equiv {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    ∃ z : Fin n → ℂ, Function.Injective z ∧
      (∀ j, Q.eval (z j) = w) ∧
      (∀ u : ℂ, Q.eval u = w → ∃ j, z j = u) ∧
      ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
        ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
  obtain ⟨hnodup, hcard⟩ := poly_roots_sub_C_nodup hn hQd hreg
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.roots_zero, Multiset.card_zero] at hcard
    omega
  obtain ⟨l, hl⟩ := Quotient.exists_rep (Q - C w).roots
  have hl' : (l : Multiset ℂ) = (Q - C w).roots := hl
  have hlen : l.length = n := by
    have : (l : Multiset ℂ).card = n := by rw [hl', hcard]
    simpa using this
  have hlnodup : l.Nodup := by
    rw [← Multiset.coe_nodup, hl']
    exact hnodup
  let z : Fin n → ℂ := fun j => l[j.1]'(by omega)
  have hofFn : (List.ofFn z : Multiset ℂ) = (Q - C w).roots := by
    rw [← hl']
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [z]
  have hinj : Function.Injective z := by
    intro i j hij
    have h1 : (⟨i.1, by omega⟩ : Fin l.length) = ⟨j.1, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hlnodup hij
    exact Fin.ext (by simpa using congr_arg Fin.val h1)
  have heval : ∀ j, Q.eval (z j) = w := by
    intro j
    have hmem : z j ∈ (Q - C w).roots := by
      rw [← hofFn]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero] at hmem
    exact hmem
  have hsurj : ∀ u : ℂ, Q.eval u = w → ∃ j, z j = u := by
    intro u hu
    have hmem : u ∈ (Q - C w).roots := by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, hu, sub_self]
    rw [← hofFn] at hmem
    exact List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
  have hsum : ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
      ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
    rw [← hofFn]
    simp [List.map_ofFn, List.sum_ofFn]
  exact ⟨z, hinj, heval, hsurj, hsum⟩

private lemma poly_hasStrictDerivAt (Q : ℂ[X]) (z : ℂ) :
    HasStrictDerivAt (fun w : ℂ => Q.eval w) (Q.derivative.eval z) z := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    have hfun : (fun w : ℂ => (p + q).eval w) = (fun w : ℂ => p.eval w + q.eval w) := by
      ext w; exact Polynomial.eval_add
    rw [hfun, Polynomial.derivative_add, Polynomial.eval_add]
    exact h
  | monomial k a =>
    have hpow : HasStrictDerivAt (fun w : ℂ => w ^ k) ((k : ℂ) * z ^ (k - 1)) z :=
      hasStrictDerivAt_pow k z
    have hmul := hpow.const_mul a
    have hfun : (fun w : ℂ => (monomial k a).eval w) = (fun w : ℂ => a * w ^ k) := by
      ext w; exact Polynomial.eval_monomial
    have hder : (derivative (monomial k a)).eval z = a * ((k : ℂ) * z ^ (k - 1)) := by
      rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      ring
    rw [hfun, hder]
    exact hmul



private def unitCirc (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)

private def unitCirc' (t : ℝ) : ℂ :=
  Complex.I * Complex.exp ((t : ℂ) * Complex.I)

private lemma unitCirc_norm (t : ℝ) : ‖unitCirc t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private lemma unitCirc_continuous : Continuous unitCirc :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private lemma unitCirc'_continuous : Continuous unitCirc' :=
  continuous_const.mul unitCirc_continuous

private lemma unitCirc_hasStrictDerivAt (t : ℝ) :
    HasStrictDerivAt unitCirc (unitCirc' t) t := by
  have h1 : HasStrictDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasStrictDerivAt (x := t)).mul_const Complex.I
  have h2 := (Complex.hasStrictDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
  rw [mul_comm (Complex.exp _) Complex.I] at h2
  exact h2

private lemma unitCirc_norm_sub_le (s t : ℝ) : ‖unitCirc s - unitCirc t‖ ≤ |s - t| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := 1)
    (fun x _ => (unitCirc_hasStrictDerivAt x).hasDerivAt.differentiableAt)
    (fun x _ => by
      rw [(unitCirc_hasStrictDerivAt x).hasDerivAt.deriv]
      simp [unitCirc', Complex.norm_exp_ofReal_mul_I])
    (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using h

private lemma unitCirc_injOn_Ioo : InjOn unitCirc (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
  intro s hs t ht heq
  rw [unitCirc, unitCirc, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hk' : ((s : ℂ) - (t : ℂ) - (k : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by
    linear_combination hk
  have hzero : (s : ℂ) - (t : ℂ) - (k : ℂ) * (2 * Real.pi) = 0 :=
    (mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero
  have hreal : s - t - (k : ℝ) * (2 * Real.pi) = 0 := by
    have := congr_arg Complex.re hzero
    simpa using this
  have hlt1 : -(2 * Real.pi) < s - t := by linarith [hs.1, ht.2]
  have hlt2 : s - t < 2 * Real.pi := by linarith [hs.2, ht.1]
  have hk_lt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lt2 : (k : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_lt1
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt2
    omega
  subst hk0
  simp at hreal
  linarith

private lemma exists_unitCirc_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi), unitCirc t = w := by
  have hexp : Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at h
    exact h
  by_cases harg : 0 ≤ w.arg
  · refine ⟨w.arg, ⟨harg, lt_of_le_of_lt (Complex.arg_le_pi w) (by linarith [Real.pi_pos])⟩, hexp⟩
  · push Not at harg
    refine ⟨w.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩, ?_⟩
    rw [unitCirc, Complex.ofReal_add, add_mul, Complex.exp_add]
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
    exact hexp

private lemma local_branches_at_reg_circ {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo a b)
    (hreg : ∀ z : ℂ, Q.eval z = unitCirc r₀ → Q.derivative.eval z ≠ 0) :
    ∃ (δ : ℝ) (ψ : Fin n → ℝ → ℂ), 0 < δ ∧ Set.Ioo (r₀ - δ) (r₀ + δ) ⊆ Set.Ioo a b ∧
      (∀ j, ContinuousOn (ψ j) (Set.Ioo (r₀ - δ) (r₀ + δ))) ∧
      (∀ j, ∀ r ∈ Set.Ioo (r₀ - δ) (r₀ + δ), Q.eval (ψ j r) = unitCirc r) ∧
      (∀ r ∈ Set.Ioo (r₀ - δ) (r₀ + δ), Function.Injective (fun j => ψ j r)) ∧
      (∀ r ∈ Set.Ioo (r₀ - δ) (r₀ + δ), ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, ψ j r = z) := by
  obtain ⟨z, hinj, heval, hsurj, -⟩ := poly_regular_roots_equiv hn hQd hreg
  let hf : ∀ j : Fin n, HasStrictFDerivAt (fun w => Q.eval w)
      (complexMulEquiv (Q.derivative.eval (z j)) (hreg (z j) (heval j)) : ℂ →L[ℝ] ℂ) (z j) :=
    fun j => hasStrictFDerivAt_of_complex_hasStrictDerivAt
      (poly_hasStrictDerivAt Q (z j)) (hreg (z j) (heval j))
  let e : Fin n → OpenPartialHomeomorph ℂ ℂ := fun j =>
    (hf j).toOpenPartialHomeomorph (fun w => Q.eval w)
  have he_src : ∀ j, z j ∈ (e j).source := fun j =>
    (hf j).mem_toOpenPartialHomeomorph_source
  have he_coe : ∀ j w, e j w = Q.eval w := fun j w =>
    congr_fun (hf j).toOpenPartialHomeomorph_coe w
  have he_symm_apply : ∀ j w, w ∈ (e j).target → Q.eval ((e j).symm w) = w := fun j w hw => by
    rw [← he_coe j ((e j).symm w)]
    exact (e j).right_inv hw
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      (∀ j, Metric.ball (z j) ε ⊆ (e j).source) ∧
      (∀ i j, i ≠ j → Disjoint (Metric.ball (z i) ε) (Metric.ball (z j) ε)) := by
    have hε1 : ∀ j, ∃ ε > 0, Metric.ball (z j) ε ⊆ (e j).source := fun j =>
      Metric.isOpen_iff.mp (e j).open_source (z j) (he_src j)
    choose ε1 hε1_pos hε1_sub using hε1
    have hpair : ∀ i j : Fin n, ∃ d > 0, i ≠ j → d ≤ dist (z i) (z j) / 2 := by
      intro i j
      by_cases h : i = j
      · exact ⟨1, zero_lt_one, fun hne => absurd h hne⟩
      · refine ⟨dist (z i) (z j) / 2, by positivity [dist_pos.mpr (hinj.ne h)], fun _ => le_rfl⟩
    choose d hd_pos hd_le using hpair
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact Finset.univ_nonempty
    let ε_src := (Finset.univ.image ε1).min' (hne_fin.image _)
    let ε_sep := ((Finset.univ ×ˢ Finset.univ).image (fun p : Fin n × Fin n => d p.1 p.2)).min'
      ((hne_fin.product hne_fin).image _)
    have hε_src_pos : 0 < ε_src := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact hε1_pos j
    have hε_sep_pos : 0 < ε_sep := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
      exact hd_pos p.1 p.2
    refine ⟨min ε_src ε_sep, lt_min hε_src_pos hε_sep_pos, ?_, ?_⟩
    · intro j
      refine (Metric.ball_subset_ball ?_).trans (hε1_sub j)
      exact (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · intro i j hij
      rw [Set.disjoint_left]
      intro w hwi hwj
      have h1 : min ε_src ε_sep ≤ dist (z i) (z j) / 2 :=
        ((min_le_right _ _).trans (Finset.min'_le _ _
          (Finset.mem_image_of_mem (fun p : Fin n × Fin n => d p.1 p.2)
            (Finset.mem_univ (i, j))))).trans (hd_le i j hij)
      have htri := dist_triangle (z i) w (z j)
      rw [dist_comm w (z j)] at htri
      simp only [Metric.mem_ball, dist_comm w] at hwi hwj
      linarith
  obtain ⟨ε, hε_pos, hε_sub, hε_disj⟩ := hε_exists
  let Uj : Fin n → Set ℂ := fun j => (e j).target ∩ (e j).symm ⁻¹' Metric.ball (z j) ε
  have hUj_open : ∀ j, IsOpen (Uj j) := fun j =>
    (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target Metric.isOpen_ball
  have hUj_mem : ∀ j, unitCirc r₀ ∈ Uj j := fun j => by
    have ht : unitCirc r₀ ∈ (e j).target := by
      rw [← heval j, ← he_coe j]
      exact (e j).map_source (he_src j)
    refine ⟨ht, ?_⟩
    show (e j).symm (unitCirc r₀) ∈ Metric.ball (z j) ε
    rw [← heval j, ← he_coe j, (e j).left_inv (he_src j)]
    exact Metric.mem_ball_self hε_pos
  have hU_open : IsOpen (⋂ j : Fin n, Uj j) := isOpen_iInter_of_finite hUj_open
  have hU_mem : unitCirc r₀ ∈ ⋂ j : Fin n, Uj j := Set.mem_iInter.mpr hUj_mem
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU_open (unitCirc r₀) hU_mem
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le hQm (by omega) 1 (by norm_num)
  let K : Set ℂ := Metric.closedBall 0 R \ ⋃ j : Fin n, Metric.ball (z j) ε
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).diff (isOpen_iUnion fun j => Metric.isOpen_ball)
  have hδ₂_exists : ∃ δ₂ > 0, ∀ w ∈ K, δ₂ ≤ ‖Q.eval w - unitCirc r₀‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨w₀, hw₀K, hw₀min⟩ := hK_comp.exists_isMinOn hKne
        ((Q.continuous.sub continuous_const).norm.continuousOn)
      have hw₀_pos : 0 < ‖Q.eval w₀ - unitCirc r₀‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        obtain ⟨j, hj⟩ := hsurj w₀ heq
        exact hw₀K.2 (Set.mem_iUnion.mpr ⟨j, by rw [← hj]; exact Metric.mem_ball_self hε_pos⟩)
      exact ⟨‖Q.eval w₀ - unitCirc r₀‖, hw₀_pos, fun w hw => hw₀min hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun w hw => by rw [hKne] at hw; exact hw.elim⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hδ₂_exists
  let δ := min (min (min (r₀ - a) (b - r₀)) δ₁) δ₂
  have hδ_pos : 0 < δ := by
    have ha : 0 < r₀ - a := sub_pos.mpr hr₀.1
    have hb : 0 < b - r₀ := sub_pos.mpr hr₀.2
    positivity
  let ψ : Fin n → ℝ → ℂ := fun j r => (e j).symm (unitCirc r)
  have hmemU : ∀ r ∈ Set.Ioo (r₀ - δ) (r₀ + δ), unitCirc r ∈ ⋂ j : Fin n, Uj j := by
    intro r hr
    apply hδ₁_sub
    rw [Metric.mem_ball, Complex.dist_eq]
    have h0 := unitCirc_norm_sub_le r r₀
    have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h2 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine ⟨δ, ψ, hδ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have h1 : δ ≤ r₀ - a := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 : δ ≤ b - r₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · intro j
    have hmap : MapsTo unitCirc (Set.Ioo (r₀ - δ) (r₀ + δ)) (e j).target :=
      fun r hr => (Set.mem_iInter.mp (hmemU r hr) j).1
    exact (e j).continuousOn_symm.comp unitCirc_continuous.continuousOn hmap
  · intro j r hr
    exact he_symm_apply j (unitCirc r) (Set.mem_iInter.mp (hmemU r hr) j).1
  · intro r hr i j hij
    by_contra hne
    have hi : ψ i r ∈ Metric.ball (z i) ε := (Set.mem_iInter.mp (hmemU r hr) i).2
    have hj : ψ j r ∈ Metric.ball (z j) ε := (Set.mem_iInter.mp (hmemU r hr) j).2
    dsimp only at hij
    rw [hij] at hi
    exact Set.disjoint_left.mp (hε_disj i j hne) hi hj
  · intro r hr w hw
    have hdist : ‖Q.eval w - unitCirc r₀‖ < δ₂ := by
      rw [hw]
      have h0 := unitCirc_norm_sub_le r r₀
      have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h2 : δ ≤ δ₂ := min_le_right _ _
      linarith
    have hwR : w ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR_bound w (by rw [hw, unitCirc_norm])
    have hw_union : w ∈ ⋃ j : Fin n, Metric.ball (z j) ε := by
      by_contra hnot
      have := hδ₂_le w ⟨hwR, hnot⟩
      linarith
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw_union
    refine ⟨j, ?_⟩
    have hw_src : w ∈ (e j).source := hε_sub j hj
    dsimp [ψ]
    rw [← hw, ← he_coe j w, (e j).left_inv hw_src]

private lemma clopen_subset_eq_univ_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {A : Set S} (hA : IsClopen A) (hne : A.Nonempty) :
    A = Set.univ := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  exact hA.eq_univ hne

private lemma unique_lift_on_uIcc_circ {Q : ℂ[X]} {a b r₀ c : ℝ}
    (hr₀ : r₀ ∈ Set.Ioo a b) (hc : c ∈ Set.Ioo a b)
    (hreg : ∀ r ∈ Set.Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → Q.derivative.eval z ≠ 0)
    {u v : ℝ → ℂ} (hu : ContinuousOn u (uIcc r₀ c)) (hv : ContinuousOn v (uIcc r₀ c))
    (hQu : ∀ r ∈ uIcc r₀ c, Q.eval (u r) = unitCirc r)
    (hQv : ∀ r ∈ uIcc r₀ c, Q.eval (v r) = unitCirc r)
    (heq₀ : u r₀ = v r₀) :
    ∀ r ∈ uIcc r₀ c, u r = v r := by
  let S : Set ℝ := uIcc r₀ c
  have hS_sub : S ⊆ Set.Ioo a b := by
    intro r hr
    rw [Set.mem_uIcc] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
    · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
  have hA_closed : IsClosed {r : S | u r.1 = v r.1} := by
    have hcu : Continuous (fun r : S => u r.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun r : S => v r.1) := continuousOn_iff_continuous_domRestrict.mp hv
    exact isClosed_eq hcu hcv
  have hA_open : IsOpen {r : S | u r.1 = v r.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨r, hrS⟩ heq
    have hne : Q.derivative.eval (u r) ≠ 0 := hreg r (hS_sub hrS) (u r) (hQu r hrS)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (u r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : u r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hcu : Continuous (fun t : S => u t.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun t : S => v t.1) := continuousOn_iff_continuous_domRestrict.mp hv
    have hnbhd : {t : S | u t.1 ∈ e.source ∧ v t.1 ∈ e.source} ∈ 𝓝 (⟨r, hrS⟩ : S) := by
      refine Filter.inter_mem ?_ ?_
      · exact hcu.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
      · exact hcv.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rw [← heq]; exact hsrc))
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨t, htS⟩ ⟨htu, htv⟩
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    exact e.injOn htu htv (by rw [hcoe, hcoe, hQu t htS, hQv t htS])
  have huniv : {r : S | u r.1 = v r.1} = Set.univ :=
    clopen_subset_eq_univ_of_isPreconnected isPreconnected_uIcc ⟨hA_closed, hA_open⟩
      ⟨⟨r₀, Set.left_mem_uIcc⟩, heq₀⟩
  intro r hr
  have : (⟨r, hr⟩ : S) ∈ ({t : S | u t.1 = v t.1} : Set S) := by rw [huniv]; trivial
  exact this

private lemma exists_branches_on_Ioo_circ {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    (hreg : ∀ r ∈ Set.Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → Q.derivative.eval z ≠ 0) :
    ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Set.Ioo a b, Q.eval (γ j r) = unitCirc r) ∧
      (∀ j, ∀ r ∈ Set.Ioo a b, HasStrictDerivAt (γ j) (unitCirc' r / Q.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => unitCirc' r / Q.derivative.eval (γ j r)) (Set.Ioo a b)) ∧
      (∀ r ∈ Set.Ioo a b, Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Set.Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, γ j r = z) := by
  set r₀ : ℝ := (a + b) / 2 with hr₀_def
  have hr₀ : r₀ ∈ Set.Ioo a b := ⟨by linarith [hr₀_def], by linarith [hr₀_def]⟩
  obtain ⟨z₀, hz₀_inj, hz₀_eval, -, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r₀ hr₀)
  let Good : ℝ → Prop := fun c =>
    ∃ γ : Fin n → ℝ → ℂ, (∀ j, γ j r₀ = z₀ j) ∧
      (∀ j, ContinuousOn (γ j) (uIcc r₀ c)) ∧
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γ j r) = unitCirc r)
  have hGood_r₀ : Good r₀ :=
    ⟨fun j _ => z₀ j, fun _ => rfl, fun _ => continuousOn_const, fun j r hr => by
      rw [Set.uIcc_self, Set.mem_singleton_iff] at hr; rw [hr]; exact hz₀_eval j⟩
  have hstep : ∀ c ∈ Set.Ioo a b, ∀ c' ∈ Set.Ioo a b, Good c →
      (∃ ψ : Fin n → ℝ → ℂ,
        (∀ j, ContinuousOn (ψ j) (uIcc c c')) ∧
        (∀ j, ∀ r ∈ uIcc c c', Q.eval (ψ j r) = unitCirc r) ∧
        (∀ z : ℂ, Q.eval z = unitCirc c → ∃ k, ψ k c = z)) →
      Good c' := by
    intro c hc c' hc' ⟨γ, hγ0, hγc, hγQ⟩ ⟨ψ, hψc, hψQ, hψsurj⟩
    have hmatch : ∀ j : Fin n, ∃ k : Fin n, ψ k c = γ j c := fun j =>
      hψsurj (γ j c) (hγQ j c right_mem_uIcc)
    choose perm hperm using hmatch
    classical
    let γ' : Fin n → ℝ → ℂ := fun j r => if r ∈ uIcc r₀ c then γ j r else ψ (perm j) r
    have hsub : uIcc r₀ c' ⊆ uIcc r₀ c ∪ uIcc c c' := by
      intro r hr
      rw [Set.mem_uIcc] at hr
      by_cases hrc : r ∈ uIcc r₀ c
      · exact Or.inl hrc
      · refine Or.inr ?_
        rw [Set.mem_uIcc] at hrc ⊢
        push Not at hrc
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hrc.1 h1).le, h2⟩
        · have hrc_lt : r < c := by
            by_contra hge; push Not at hge
            exact not_lt.mpr h2 (hrc.2 hge)
          exact Or.inr ⟨h1, hrc_lt.le⟩
    refine ⟨γ', ?_, ?_, ?_⟩
    · intro j
      simp [γ', Set.left_mem_uIcc, hγ0 j]
    · intro j
      have hc1 : ContinuousOn (γ' j) (uIcc r₀ c) :=
        (hγc j).congr fun r hr => by simp [γ', hr]
      have hc2 : ContinuousOn (γ' j) (uIcc c c') := by
        refine (hψc (perm j)).congr fun r hr => ?_
        by_cases hrc : r ∈ uIcc r₀ c
        · simp only [γ', hrc, ↓reduceIte]
          have hsub_both : uIcc c r ⊆ uIcc r₀ c ∧ uIcc c r ⊆ uIcc c c' := by
            constructor
            · intro t ht
              rw [Set.mem_uIcc] at ht hrc ⊢
              rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
            · intro t ht
              rw [Set.mem_uIcc] at ht hr ⊢
              rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
          have hr_mem : r ∈ Set.Ioo a b := by
            rw [Set.mem_uIcc] at hrc
            rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
            · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
          exact (unique_lift_on_uIcc_circ hc hr_mem hreg
            ((hγc j).mono hsub_both.1) ((hψc (perm j)).mono hsub_both.2)
            (fun t ht => hγQ j t (hsub_both.1 ht))
            (fun t ht => hψQ (perm j) t (hsub_both.2 ht))
            (hperm j).symm) r right_mem_uIcc
        · simp [γ', hrc]
      exact (hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).mono hsub
    · intro j r hr
      by_cases hrc : r ∈ uIcc r₀ c
      · simp only [γ', hrc, ↓reduceIte]; exact hγQ j r hrc
      · simp only [γ', hrc, ↓reduceIte]
        have hr2 : r ∈ uIcc c c' := (hsub hr).resolve_left hrc
        exact hψQ (perm j) r hr2
  have hGood_open : IsOpen {x : Set.Ioo a b | Good x.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_circ (by omega) hQm hQd hc (hreg c hc)
    have hnbhd : {x : Set.Ioo a b | x.1 ∈ Set.Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Set.Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨c', hc'⟩ hcc'
    have hsub_u : uIcc c c' ⊆ Set.Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c hc c' hc' hGc ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c ⟨by linarith, by linarith⟩⟩
  have hGood_closed : IsClosed {x : Set.Ioo a b | Good x.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hnotGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_circ (by omega) hQm hQd hc (hreg c hc)
    have hnbhd : {x : Set.Ioo a b | x.1 ∈ Set.Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Set.Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨c', hc'⟩ hcc' hGc'
    apply hnotGc
    have hsub_u : uIcc c' c ⊆ Set.Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c' hc' c hc hGc' ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c' hcc'⟩
  have hGood_univ : {x : Set.Ioo a b | Good x.1} = Set.univ :=
    clopen_subset_eq_univ_of_isPreconnected isPreconnected_Ioo ⟨hGood_closed, hGood_open⟩
      ⟨⟨r₀, hr₀⟩, hGood_r₀⟩
  have hGood_all : ∀ c ∈ Set.Ioo a b, Good c := fun c hc => by
    have : (⟨c, hc⟩ : Set.Ioo a b) ∈ ({x : Set.Ioo a b | Good x.1} : Set (Set.Ioo a b)) := by
      rw [hGood_univ]; trivial
    exact this
  classical
  let γ : Fin n → ℝ → ℂ := fun j r =>
    if hr : r ∈ Set.Ioo a b then (Classical.choose (hGood_all r hr)) j r else 0
  have hγ_eq_choose : ∀ c (hc : c ∈ Set.Ioo a b),
      ∀ (γc : Fin n → ℝ → ℂ), (∀ j, γc j r₀ = z₀ j) →
      (∀ j, ContinuousOn (γc j) (uIcc r₀ c)) →
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γc j r) = unitCirc r) →
      ∀ j, ∀ r ∈ uIcc r₀ c, γ j r = γc j r := by
    intro c hc γc h0 hcc hcQ j r hr
    have hr_mem : r ∈ Set.Ioo a b := by
      rw [Set.mem_uIcc] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
      · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
    simp only [γ, hr_mem, ↓reduceDIte]
    have hspec := Classical.choose_spec (hGood_all r hr_mem)
    have hsub_r : uIcc r₀ r ⊆ uIcc r₀ c := by
      intro t ht
      rw [Set.mem_uIcc] at ht hr ⊢
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
    exact unique_lift_on_uIcc_circ hr₀ hr_mem hreg
      (hspec.2.1 j) ((hcc j).mono hsub_r)
      (hspec.2.2 j) (fun t ht => hcQ j t (hsub_r ht))
      (by rw [hspec.1 j, h0 j]) r right_mem_uIcc
  have hγQ : ∀ j, ∀ r ∈ Set.Ioo a b, Q.eval (γ j r) = unitCirc r := by
    intro j r hr
    simp only [γ, hr, ↓reduceDIte]
    exact (Classical.choose_spec (hGood_all r hr)).2.2 j r right_mem_uIcc
  have hγ_cont : ∀ j, ContinuousOn (γ j) (Set.Ioo a b) := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    rintro ⟨r, hr⟩
    obtain ⟨c, hc, hrc⟩ : ∃ c ∈ Set.Ioo a b, r ∈ interior (uIcc r₀ c) ∨ r = r₀ := by
      by_cases h : r = r₀
      · exact ⟨r₀, hr₀, Or.inr h⟩
      · rcases lt_or_gt_of_ne h with hlt | hgt
        · refine ⟨(a + r) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_ge (by linarith [hr.1] : (a + r) / 2 ≤ r₀), interior_Icc]
          exact ⟨by linarith [hr.1], hlt⟩
        · refine ⟨(r + b) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_le (by linarith [hr.2] : r₀ ≤ (r + b) / 2), interior_Icc]
          exact ⟨hgt, by linarith [hr.2]⟩
    rcases hrc with hint | rfl
    · obtain ⟨γc, h0, hcc, hcQ⟩ := hGood_all c hc
      have heq_on : ∀ t ∈ uIcc r₀ c, γ j t = γc j t := hγ_eq_choose c hc γc h0 hcc hcQ j
      have hca : ContinuousAt (γ j) r := by
        have hca' : ContinuousAt (γc j) r := (hcc j).continuousAt (mem_interior_iff_mem_nhds.mp hint)
        refine hca'.congr ?_
        filter_upwards [mem_interior_iff_mem_nhds.mp hint] with t ht
        exact (heq_on t ht).symm
      exact hca.comp continuous_subtype_val.continuousAt
    · set cL := (a + r₀) / 2 with hcL_def
      set cR := (r₀ + b) / 2 with hcR_def
      have hcL : cL ∈ Set.Ioo a b := ⟨by linarith [hr₀.1, hcL_def], by linarith [hr₀.2, hcL_def]⟩
      have hcR : cR ∈ Set.Ioo a b := ⟨by linarith [hr₀.1, hcR_def], by linarith [hr₀.2, hcR_def]⟩
      obtain ⟨γL, h0L, hcL_cont, hQL⟩ := hGood_all cL hcL
      obtain ⟨γR, h0R, hcR_cont, hQR⟩ := hGood_all cR hcR
      have h1 : ContinuousOn (γ j) (Set.Icc cL r₀) := by
        have : Set.Icc cL r₀ = uIcc r₀ cL := (Set.uIcc_of_ge (by linarith [hr₀.1, hcL_def])).symm
        rw [this]
        exact (hcL_cont j).congr fun t ht => hγ_eq_choose cL hcL γL h0L hcL_cont hQL j t ht
      have h2 : ContinuousOn (γ j) (Set.Icc r₀ cR) := by
        have : Set.Icc r₀ cR = uIcc r₀ cR := (Set.uIcc_of_le (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact (hcR_cont j).congr fun t ht => hγ_eq_choose cR hcR γR h0R hcR_cont hQR j t ht
      have hU : ContinuousOn (γ j) (Set.Icc cL cR) := by
        have : Set.Icc cL cR = Set.Icc cL r₀ ∪ Set.Icc r₀ cR :=
          (Set.Icc_union_Icc_eq_Icc (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have hca : ContinuousAt (γ j) r₀ :=
        hU.continuousAt (Icc_mem_nhds (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def]))
      exact ContinuousAt.comp (f := Subtype.val) (g := γ j) hca continuous_subtype_val.continuousAt
  have hγ_deriv : ∀ j, ∀ r ∈ Set.Ioo a b,
      HasStrictDerivAt (γ j) (unitCirc' r / Q.derivative.eval (γ j r)) r := by
    intro j r hr
    have hne : Q.derivative.eval (γ j r) ≠ 0 := hreg r hr (γ j r) (hγQ j r hr)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (γ j r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : γ j r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hinv_f := hf.to_localInverse
    rw [hγQ j r hr] at hinv_f
    have hcomp_f := hinv_f.comp r (unitCirc_hasStrictDerivAt r).hasStrictFDerivAt
    have hlin : (((complexMulEquiv (Q.derivative.eval (γ j r)) hne).symm : ℂ →L[ℝ] ℂ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (unitCirc' r))) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (unitCirc' r / Q.derivative.eval (γ j r)) := by
      ext
      simp [complexMulEquiv, div_eq_inv_mul, mul_comm]
    have hcomp : HasStrictDerivAt (fun t : ℝ => e.symm (unitCirc t))
        (unitCirc' r / Q.derivative.eval (γ j r)) r := by
      rw [hlin] at hcomp_f
      exact hcomp_f
    have hca : ContinuousAt (γ j) r := (hγ_cont j).continuousAt (isOpen_Ioo.mem_nhds hr)
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    have hmem : ∀ᶠ t in 𝓝 r, γ j t = e.symm (unitCirc t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr,
        hca.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with t ht htsrc
      have hQt : Q.eval (γ j t) = unitCirc t := hγQ j t ht
      have hli := e.left_inv htsrc
      rw [hcoe, hQt] at hli
      exact hli.symm
    exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.symm hmem)
  have hγ'_cont : ∀ j, ContinuousOn (fun r => unitCirc' r / Q.derivative.eval (γ j r)) (Set.Ioo a b) := by
    intro j
    exact unitCirc'_continuous.continuousOn.div
      (Q.derivative.continuous.comp_continuousOn (hγ_cont j))
      (fun r hr => hreg r hr (γ j r) (hγQ j r hr))
  have hγ_inj : ∀ r ∈ Set.Ioo a b, Function.Injective (fun j => γ j r) := by
    intro r hr i j hij
    have hspec := Classical.choose_spec (hGood_all r hr)
    have hi_eq : ∀ t ∈ uIcc r₀ r, γ i t = (Classical.choose (hGood_all r hr)) i t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 i
    have hj_eq : ∀ t ∈ uIcc r₀ r, γ j t = (Classical.choose (hGood_all r hr)) j t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 j
    have heq_all := unique_lift_on_uIcc_circ hr hr₀ hreg
      ((hspec.2.1 i).mono (by rw [Set.uIcc_comm])) ((hspec.2.1 j).mono (by rw [Set.uIcc_comm]))
      (fun t ht => hspec.2.2 i t (by rwa [Set.uIcc_comm] at ht))
      (fun t ht => hspec.2.2 j t (by rwa [Set.uIcc_comm] at ht))
      (by rw [← hi_eq r right_mem_uIcc, ← hj_eq r right_mem_uIcc]; exact hij)
    have h0 := heq_all r₀ right_mem_uIcc
    rw [hspec.1 i, hspec.1 j] at h0
    exact hz₀_inj h0
  have hγ_surj : ∀ r ∈ Set.Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, γ j r = z := by
    intro r hr z hz
    obtain ⟨w, hwinj, hweval, hwsurj, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r hr)
    have himg_sub : Finset.univ.image (fun j : Fin n => γ j r) ⊆
        Finset.univ.image (fun j : Fin n => w j) := by
      intro u hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨k, hk⟩ := hwsurj (γ j r) (hγQ j r hr)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    have hcard_eq : (Finset.univ.image (fun j : Fin n => γ j r)).card =
        (Finset.univ.image (fun j : Fin n => w j)).card := by
      rw [Finset.card_image_of_injective _ (hγ_inj r hr),
        Finset.card_image_of_injective _ hwinj]
    have heq_set := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
    obtain ⟨k, hk⟩ := hwsurj z hz
    have hz_mem : z ∈ Finset.univ.image (fun j : Fin n => γ j r) := by
      rw [heq_set]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hz_mem
    exact ⟨j, hj⟩
  exact ⟨γ, hγQ, hγ_deriv, hγ'_cont, hγ_inj, hγ_surj⟩


theorem circle_inverse_speed_lintegral_eq_lemniscateLength {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∫⁻ t in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (S P (Complex.exp (Complex.I * (t : ℂ)))) =
      Erdos114.lemniscateLength P := by
  intro S
  have hP'_ne : P.derivative ≠ 0 := poly_derivative_ne_zero hn hPm hPd
  -- Finite set of critical angles in (0, 2*pi)
  let CritAngles : Set ℝ :=
    {t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | ∃ c ∈ P.derivative.roots.toFinset, P.eval c = unitCirc t}
  have hCrit_fin : CritAngles.Finite := by
    have himg_sub : unitCirc '' CritAngles ⊆ P.eval '' (P.derivative.roots.toFinset : Set ℂ) := by
      rintro _ ⟨t, ⟨_, c, hc, hce⟩, rfl⟩
      exact ⟨c, Finset.mem_coe.mpr hc, hce⟩
    have himg_fin : (unitCirc '' CritAngles).Finite :=
      ((Finset.finite_toSet _).image P.eval).subset himg_sub
    exact himg_fin.of_finite_image (unitCirc_injOn_Ioo.mono fun _ ht => ht.1)
  classical
  let pts : Finset ℝ := insert (0 : ℝ) (insert (2 * Real.pi) hCrit_fin.toFinset)
  have h0_mem : (0 : ℝ) ∈ pts := Finset.mem_insert_self _ _
  have h2pi_mem : 2 * Real.pi ∈ pts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hpts_card : 2 ≤ pts.card := by
    have hsub : ({0, 2 * Real.pi} : Finset ℝ) ⊆ pts := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0_mem
      · exact h2pi_mem
    have hpair : ({0, 2 * Real.pi} : Finset ℝ).card = 2 :=
      Finset.card_pair (by linarith [Real.pi_pos])
    linarith [Finset.card_le_card hsub]
  let m : ℕ := pts.card - 1
  have hm_eq : pts.card = m + 1 := by omega
  let a : Fin (m + 1) ↪o ℝ := pts.orderEmbOfFin hm_eq
  have ha_mem : ∀ k : Fin (m + 1), a k ∈ pts := fun k => Finset.orderEmbOfFin_mem pts hm_eq k
  have ha_bounds : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ 2 * Real.pi := by
    intro x hx
    simp only [pts, Finset.mem_insert, Set.Finite.mem_toFinset] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
    · exact ⟨le_of_lt hx.1.1, le_of_lt hx.1.2⟩
  have ha_range : Set.range a = (pts : Set ℝ) := Finset.range_orderEmbOfFin pts hm_eq
  have ha_zero : a ⟨0, by omega⟩ = 0 := by
    have hge : 0 ≤ a ⟨0, by omega⟩ := (ha_bounds _ (ha_mem _)).1
    have hmem : (0 : ℝ) ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr h0_mem
    obtain ⟨k, hk⟩ := hmem
    have hle : a ⟨0, by omega⟩ ≤ a k := a.monotone (Fin.zero_le k)
    linarith
  have ha_last : a ⟨m, by omega⟩ = 2 * Real.pi := by
    have hle : a ⟨m, by omega⟩ ≤ 2 * Real.pi := (ha_bounds _ (ha_mem _)).2
    have hmem : 2 * Real.pi ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr h2pi_mem
    obtain ⟨k, hk⟩ := hmem
    have hge : a k ≤ a ⟨m, by omega⟩ := a.monotone (by exact Nat.le_of_lt_succ k.2)
    linarith
  let lo : Fin m → ℝ := fun i => a ⟨i.1, by omega⟩
  let hi : Fin m → ℝ := fun i => a ⟨i.1 + 1, by omega⟩
  have hlo_lt_hi : ∀ i : Fin m, lo i < hi i := fun i =>
    a.strictMono (show (⟨i.1, by omega⟩ : Fin (m + 1)) < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self _)
  have hIoo_sub : ∀ i : Fin m, Set.Ioo (lo i) (hi i) ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
    intro i t ht
    have h1 : 0 ≤ lo i := by
      rw [← ha_zero]; exact a.monotone (Nat.zero_le i.1)
    have h2 : hi i ≤ 2 * Real.pi := by
      rw [← ha_last]; exact a.monotone (by exact i.2)
    exact ⟨lt_of_le_of_lt h1 ht.1, lt_of_lt_of_le ht.2 h2⟩
  have hIoo_disj_pts : ∀ i : Fin m, ∀ t ∈ Set.Ioo (lo i) (hi i), t ∉ pts := by
    intro i t ht hmem
    have hmem' : t ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr hmem
    obtain ⟨k, rfl⟩ := hmem'
    have h1 : (⟨i.1, by omega⟩ : Fin (m + 1)) < k := a.lt_iff_lt.mp ht.1
    have h2 : k < (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) := a.lt_iff_lt.mp ht.2
    have h1' : i.1 < k.1 := h1
    have h2' : k.1 < i.1 + 1 := h2
    omega
  have hIoo_reg : ∀ i : Fin m, ∀ t ∈ Set.Ioo (lo i) (hi i),
      ∀ z : ℂ, P.eval z = unitCirc t → P.derivative.eval z ≠ 0 := by
    intro i t ht z hz hdz
    have hz_root : z ∈ P.derivative.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP'_ne, Polynomial.IsRoot.def]
      exact hdz
    have ht_crit : t ∈ CritAngles := ⟨hIoo_sub i ht, z, hz_root, hz⟩
    have ht_pts : t ∈ pts :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hCrit_fin.mem_toFinset.mpr ht_crit))
    exact hIoo_disj_pts i t ht ht_pts
  have hIoo_pair_disj : Pairwise fun i₁ i₂ : Fin m =>
      Disjoint (Set.Ioo (lo i₁) (hi i₁)) (Set.Ioo (lo i₂) (hi i₂)) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : hi i₁ ≤ lo i₂ := a.monotone (show (i₁.1 + 1 : ℕ) ≤ i₂.1 by omega)
      linarith [ht₁.2, ht₂.1]
    · have hle : hi i₂ ≤ lo i₁ := a.monotone (show (i₂.1 + 1 : ℕ) ≤ i₁.1 by omega)
      linarith [ht₂.2, ht₁.1]
  have hcover_Ico : ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi), t ∉ pts →
      ∃ i : Fin m, t ∈ Set.Ioo (lo i) (hi i) := by
    intro t ht hnot
    let S_lt : Finset (Fin (m + 1)) := Finset.univ.filter fun k => a k < t
    have h0_lt : (⟨0, by omega⟩ : Fin (m + 1)) ∈ S_lt := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ha_zero]
      exact lt_of_le_of_ne ht.1 (fun h => hnot (h ▸ h0_mem))
    let kmax := S_lt.max' ⟨⟨0, by omega⟩, h0_lt⟩
    have hkmax_mem : kmax ∈ S_lt := Finset.max'_mem S_lt _
    have hkmax_lt : a kmax < t := (Finset.mem_filter.mp hkmax_mem).2
    have hkmax_ne_m : kmax.1 < m := by
      have hkm : kmax.1 ≤ m := Nat.le_of_lt_succ kmax.2
      by_contra hge
      have heq : kmax = ⟨m, by omega⟩ := Fin.ext (show kmax.1 = m by omega)
      rw [heq, ha_last] at hkmax_lt
      linarith [ht.2]
    refine ⟨⟨kmax.1, hkmax_ne_m⟩, hkmax_lt, ?_⟩
    have hnext_not : (⟨kmax.1 + 1, by omega⟩ : Fin (m + 1)) ∉ S_lt := by
      intro hmem
      have hle := Finset.le_max' S_lt _ hmem
      have : kmax.1 + 1 ≤ kmax.1 := hle
      omega
    rw [Finset.mem_filter] at hnext_not
    have hge : t ≤ hi ⟨kmax.1, hkmax_ne_m⟩ := by
      by_contra hlt; push Not at hlt
      exact hnext_not ⟨Finset.mem_univ _, hlt⟩
    exact lt_of_le_of_ne hge (fun heq => hnot (heq ▸ ha_mem _))
  -- Construct branches on each interval I_i = Set.Ioo (lo i) (hi i)
  have hbr : ∀ i : Fin m, ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Set.Ioo (lo i) (hi i), P.eval (γ j r) = unitCirc r) ∧
      (∀ j, ∀ r ∈ Set.Ioo (lo i) (hi i),
        HasStrictDerivAt (γ j) (unitCirc' r / P.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => unitCirc' r / P.derivative.eval (γ j r)) (Set.Ioo (lo i) (hi i))) ∧
      (∀ r ∈ Set.Ioo (lo i) (hi i), Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Set.Ioo (lo i) (hi i), ∀ z : ℂ, P.eval z = unitCirc r → ∃ j, γ j r = z) :=
    fun i => exists_branches_on_Ioo_circ hn hPm hPd (hlo_lt_hi i) (hIoo_reg i)
  choose γ hγP hγ_deriv hγ'_cont hγ_inj hγ_surj using hbr
  let γ' : Fin m → Fin n → ℝ → ℂ := fun i j r => unitCirc' r / P.derivative.eval (γ i j r)
  -- Each branch is injective on its interval
  have hγ_injOn : ∀ (i : Fin m) (j : Fin n), InjOn (γ i j) (Set.Ioo (lo i) (hi i)) := by
    intro i j r₁ hr₁ r₂ hr₂ heq
    have h1 : unitCirc r₁ = unitCirc r₂ := by
      rw [← hγP i j r₁ hr₁, ← hγP i j r₂ hr₂, heq]
    exact unitCirc_injOn_Ioo (hIoo_sub i hr₁) (hIoo_sub i hr₂) h1
  -- Branch images are pairwise disjoint across Fin m x Fin n
  let imgSet : Fin m × Fin n → Set ℂ := fun p => γ p.1 p.2 '' Set.Ioo (lo p.1) (hi p.1)
  have himg_disj : Pairwise fun p₁ p₂ : Fin m × Fin n => Disjoint (imgSet p₁) (imgSet p₂) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have hu : unitCirc t₁ = unitCirc t₂ := by
      rw [← hγP p₁.1 p₁.2 t₁ ht₁, ← hγP p₂.1 p₂.2 t₂ ht₂, heq]
    have ht_eq : t₁ = t₂ := unitCirc_injOn_Ioo (hIoo_sub p₁.1 ht₁) (hIoo_sub p₂.1 ht₂) hu
    subst ht_eq
    have hi_eq : p₁.1 = p₂.1 := by
      by_contra hne_i
      exact Set.disjoint_left.mp (hIoo_pair_disj hne_i) ht₁ ht₂
    have hj_eq : p₁.2 = p₂.2 := by
      cases p₁; cases p₂; dsimp only at hi_eq heq ⊢
      subst hi_eq
      exact hγ_inj _ t₁ ht₁ heq.symm
    exact hne (Prod.ext hi_eq hj_eq)
  -- Bad set F_bad of points mapping to unitCirc '' pts is finite
  let Fbad : Set ℂ := {z : ℂ | ∃ t ∈ pts, P.eval z = unitCirc t}
  have hFbad_fin : Fbad.Finite := by
    have hP_ne : P ≠ 0 := hPm.ne_zero
    have heq : Fbad = ⋃ t ∈ pts, {z : ℂ | P.eval z = unitCirc t} := by
      ext z; simp [Fbad]
    rw [heq]
    refine Set.Finite.biUnion (Finset.finite_toSet pts) fun t _ => ?_
    have hsub : {z : ℂ | P.eval z = unitCirc t} ⊆ ((P - C (unitCirc t)).roots.toFinset : Set ℂ) := by
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots, Polynomial.IsRoot.def]
      · have hz' : P.eval z = unitCirc t := hz; simp [hz']
      · intro h0
        have hdeg : (P - C (unitCirc t)).natDegree = n := by
          rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · exact hPd
          · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, hPd]; omega
        rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    exact (Finset.finite_toSet _).subset hsub
  -- Lemniscate decomposition: lemniscate P = (⋃ p, imgSet p) ∪ Fbad
  have hlem_eq : Erdos114.lemniscate P = (⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, ht, hteq⟩ := exists_unitCirc_of_norm_eq_one hz
      by_cases hmem : t ∈ pts
      · exact Or.inr ⟨t, hmem, hteq.symm⟩
      · obtain ⟨i, hi_t⟩ := hcover_Ico t ht hmem
        obtain ⟨j, hj⟩ := hγ_surj i t hi_t z hteq.symm
        exact Or.inl (mem_iUnion.mpr ⟨(i, j), t, hi_t, hj⟩)
    · rintro (hz | ⟨t, _, hteq⟩)
      · obtain ⟨⟨i, j⟩, t, ht, rfl⟩ := mem_iUnion.mp hz
        show ‖P.eval (γ i j t)‖ = 1
        rw [hγP i j t ht, unitCirc_norm]
      · show ‖P.eval z‖ = 1
        rw [hteq, unitCirc_norm]
  -- Hausdorff measure identity: μH[1] (lemniscate P) = ∑ p, ∫⁻ t in I_p, ofReal ‖γ' p t‖
  have hhaus_branch : ∀ p : Fin m × Fin n,
      MeasurableSet (imgSet p) ∧
      (μH[1] : Measure ℂ) (imgSet p) = ∫⁻ t in Set.Ioo (lo p.1) (hi p.1), ENNReal.ofReal ‖γ' p.1 p.2 t‖ :=
    fun p => hausdorffMeasure_one_image_Ioo_eq (hlo_lt_hi p.1) (hγ_injOn p.1 p.2)
      (fun t ht => (hγ_deriv p.1 p.2 t ht).hasDerivAt) (hγ'_cont p.1 p.2)
  have hhaus_eq : Erdos114.lemniscateLength P =
      ∑ p : Fin m × Fin n, ∫⁻ t in Set.Ioo (lo p.1) (hi p.1), ENNReal.ofReal ‖γ' p.1 p.2 t‖ := by
    rw [Erdos114.lemniscateLength, hlem_eq]
    have hdiff : (μH[1] : Measure ℂ) ((⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad) =
        (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) := by
      refine le_antisymm ?_ (measure_mono subset_union_left)
      calc (μH[1] : Measure ℂ) ((⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad)
          ≤ (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) + (μH[1] : Measure ℂ) Fbad :=
            measure_union_le _ _
        _ = (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) := by
            rw [hausdorffMeasure_one_finite_eq_zero hFbad_fin, add_zero]
    rw [hdiff, measure_iUnion himg_disj (fun p => (hhaus_branch p).1), tsum_fintype]
    exact Finset.sum_congr rfl fun p _ => (hhaus_branch p).2
  -- For each θ, relate the line intersection count to the sum of branch counts for a.e. h
  -- On each regular subinterval Set.Ioo (lo i) (hi i), S P (exp (I * t)) = ∑ j, ‖γ' i j t‖
  have hS_eq : ∀ i : Fin m, ∀ t ∈ Set.Ioo (lo i) (hi i),
      S P (Complex.exp (Complex.I * (t : ℂ))) = ∑ j : Fin n, ‖γ' i j t‖ := by
    intro i t ht
    have hcirc : Complex.exp (Complex.I * (t : ℂ)) = unitCirc t := by
      simp [unitCirc, mul_comm]
    rw [hcirc]
    obtain ⟨z, hz_inj, hz_eval, _, hz_sum⟩ :=
      poly_regular_roots_equiv (by omega) hPd (hIoo_reg i t ht)
    dsimp only [S]
    rw [hz_sum]
    have hbij : ∃ σ : Fin n ≃ Fin n, ∀ j, γ i (σ j) t = z j := by
      let f : Fin n → Fin n := fun j => Classical.choose (hγ_surj i t ht (z j) (hz_eval j))
      have hf_spec : ∀ j, γ i (f j) t = z j :=
        fun j => Classical.choose_spec (hγ_surj i t ht (z j) (hz_eval j))
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ heq
        apply hz_inj
        rw [← hf_spec j₁, ← hf_spec j₂, heq]
      exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj), hf_spec⟩
    obtain ⟨σ, hσ⟩ := hbij
    calc ∑ j : Fin n, (‖P.derivative.eval (z j)‖)⁻¹
        = ∑ j : Fin n, (‖P.derivative.eval (γ i (σ j) t)‖)⁻¹ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hσ j]
      _ = ∑ k : Fin n, (‖P.derivative.eval (γ i k t)‖)⁻¹ :=
          Fintype.sum_equiv σ _ _ (fun _ => rfl)
      _ = ∑ k : Fin n, ‖γ' i k t‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [γ']
          rw [norm_div]
          have hu' : ‖unitCirc' t‖ = 1 := by
            simp [unitCirc', Complex.norm_exp_ofReal_mul_I]
          rw [hu', one_div]
  have hlint_i : ∀ i : Fin m,
      ∫⁻ t in Set.Ioo (lo i) (hi i), ENNReal.ofReal (S P (Complex.exp (Complex.I * (t : ℂ)))) =
      ∑ j : Fin n, ∫⁻ t in Set.Ioo (lo i) (hi i), ENNReal.ofReal ‖γ' i j t‖ := by
    intro i
    have hcongr : ∫⁻ t in Set.Ioo (lo i) (hi i), ENNReal.ofReal (S P (Complex.exp (Complex.I * (t : ℂ)))) =
        ∫⁻ t in Set.Ioo (lo i) (hi i), ∑ j : Fin n, ENNReal.ofReal ‖γ' i j t‖ := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      rw [hS_eq i t ht, ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg _)]
    rw [hcongr]
    refine lintegral_finsetSum' Finset.univ fun j _ => ?_
    have hcont : ContinuousOn (fun t => ENNReal.ofReal ‖γ' i j t‖) (Set.Ioo (lo i) (hi i)) :=
      ENNReal.continuous_ofReal.comp_continuousOn (hγ'_cont i j).norm
    exact hcont.aemeasurable measurableSet_Ioo
  have hIoo_ae : (Set.Ioo (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume] ⋃ i : Fin m, Set.Ioo (lo i) (hi i) := by
    have hsub : (⋃ i : Fin m, Set.Ioo (lo i) (hi i)) ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
      iUnion_subset hIoo_sub
    have hdiff_sub : Set.Ioo (0 : ℝ) (2 * Real.pi) \ (⋃ i : Fin m, Set.Ioo (lo i) (hi i)) ⊆ (pts : Set ℝ) := by
      intro t ⟨ht, hnot⟩
      by_contra hnot_pts
      obtain ⟨i, hi_t⟩ := hcover_Ico t ⟨le_of_lt ht.1, ht.2⟩ hnot_pts
      exact hnot (mem_iUnion.mpr ⟨i, hi_t⟩)
    have hdiff_zero : volume (Set.Ioo (0 : ℝ) (2 * Real.pi) \ (⋃ i : Fin m, Set.Ioo (lo i) (hi i))) = 0 :=
      measure_mono_null hdiff_sub ((Finset.finite_toSet pts).measure_zero volume)
    exact Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨by
      rw [sdiff_eq_empty.mpr hsub, measure_empty], hdiff_zero⟩)
  rw [setLIntegral_congr hIoo_ae, lintegral_iUnion (fun _ => measurableSet_Ioo) hIoo_pair_disj,
    tsum_fintype]
  simp_rw [hlint_i]
  rw [← Fintype.sum_prod_type', hhaus_eq]

theorem circle_inverse_speed_lintegral_Icc_eq {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∫⁻ t in Set.Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (S P (Complex.exp (Complex.I * (t : ℂ)))) =
      Erdos114.lemniscateLength P := by
  intro S
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact circle_inverse_speed_lintegral_eq_lemniscateLength hn hPm hPd

theorem circle_inverse_speed_integral_le_lemniscateLength {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      S P (Complex.exp (Complex.I * (θ : ℂ)))) ≤ Erdos114.lemniscateLength P := by
  intro S
  have hlint_total := circle_inverse_speed_lintegral_eq_lemniscateLength hn hPm hPd
  dsimp only at hlint_total
  have hS_nonneg : ∀ t : ℝ, 0 ≤ S P (Complex.exp (Complex.I * (t : ℂ))) := fun t =>
    Multiset.sum_nonneg fun x hx => by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
      exact inv_nonneg.mpr (norm_nonneg _)
  by_cases hInt : IntegrableOn (fun θ : ℝ => S P (Complex.exp (Complex.I * (θ : ℂ))))
      (Set.Ioo (0 : ℝ) (2 * Real.pi)) volume
  · rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hS_nonneg)] at hlint_total
    exact le_of_eq hlint_total
  · rw [integral_undef hInt, ENNReal.ofReal_zero]
    exact bot_le

end

end CircleIntegral

section UniversalBounds567

noncomputable section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators





/-! ### Part 1: Three-unit-chords midpoint geometry and explicit circular-arc conformal map -/

private theorem three_unit_chords (w a b : ℂ) (hw : ‖w‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |‖w - a‖ ^ 2 + ‖w - b‖ ^ 2 - ‖a - b‖ ^ 2| = ‖w - a‖ * ‖w - b‖ * ‖a + b‖ := by
  let Xval : ℝ := ‖w - a‖ ^ 2 + ‖w - b‖ ^ 2 - ‖a - b‖ ^ 2
  have hX : (Xval : ℂ) = (w - a) * conj (w - b) + (w - b) * conj (w - a) := by
    dsimp only [Xval]; push_cast; simp only [← Complex.mul_conj', map_sub]; ring
  have hs (z : ℂ) (hz : ‖z‖ = 1) : w * z * conj (w - z) = z - w := by
    calc _ = z * (w * conj w) - w * (z * conj z) := by rw [map_sub]; ring
      _ = z - w := by simp [Complex.mul_conj', hw, hz]
  have h : (w * a * b) * (Xval : ℂ) = -(w - a) * (w - b) * (a + b) := by
    rw [hX]; linear_combination a * (w - a) * (hs b hb) + b * (w - b) * (hs a ha)
  have hn := congrArg norm h
  simpa only [norm_mul, norm_neg, hw, ha, hb, one_mul, Complex.norm_real, Real.norm_eq_abs] using hn

private theorem complex_parallelogram (u v : ℂ) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring

private theorem unit_circle_midpoint_disk (a b : ℂ) (δ : ℝ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hδpos : 0 < δ) (hδle : δ ≤ 173 / 200) (hab : ‖a - b‖ = 2 * δ) :
    let m : ℂ := (a + b) / 2
    let c : ℝ := Real.sqrt (1 - δ ^ 2)
    ‖m‖ = c ∧ 0 < c ∧
    ∀ w : ℂ, ‖w‖ = 1 → ‖w - a‖ ≤ 2 * δ → ‖w - b‖ ≤ 2 * δ →
      ‖w - m‖ ≤ δ ∧ c ≤ ⟪w, m / (c : ℂ)⟫_ℝ := by
  dsimp only
  have hsmall : (2 * δ) ^ 2 < 3 := by nlinarith
  have hP := complex_parallelogram a b
  rw [ha, hb, hab] at hP
  have hc_pos : 0 < Real.sqrt (1 - δ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hc_sq : Real.sqrt (1 - δ ^ 2) ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hm_norm : ‖(a + b) / 2‖ = Real.sqrt (1 - δ ^ 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) hc_pos.le).mp
    rw [norm_div, Complex.norm_ofNat, div_pow, hc_sq]
    linarith
  refine ⟨hm_norm, hc_pos, ?_⟩
  intro w hw hwa hwb
  have hball : ‖w - (a + b) / 2‖ ≤ δ := by
    have hs : 1 < ‖a + b‖ ^ 2 := by linarith
    have hA := pow_le_pow_left₀ (norm_nonneg _) hwa 2
    have hB := pow_le_pow_left₀ (norm_nonneg _) hwb 2
    let x : ℝ := ‖w - a‖ ^ 2 + ‖w - b‖ ^ 2 - (2 * δ) ^ 2
    have hx : x ≤ 0 := by
      by_contra! h
      have hxA : x ≤ ‖w - a‖ ^ 2 := by dsimp only [x]; linarith
      have hxB : x ≤ ‖w - b‖ ^ 2 := by dsimp only [x]; linarith
      have hxprod := mul_le_mul hxA hxB h.le (sq_nonneg _)
      have hp := mul_pos (h.trans_le hxA) (h.trans_le hxB)
      have he := three_unit_chords w a b hw ha hb
      rw [hab] at he
      change |x| = _ at he
      rw [abs_of_pos h] at he
      have hsq : x ^ 2 = (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2) * ‖a + b‖ ^ 2 := by rw [he]; ring
      nlinarith only [hxprod, hsq, mul_pos hp (sub_pos.mpr hs)]
    have hm : w - (a + b) / 2 = ((w - a) + (w - b)) / 2 := by ring
    have hdiff : (w - a) - (w - b) = b - a := by ring
    have hpara := complex_parallelogram (w - a) (w - b)
    rw [hdiff, norm_sub_rev b a, hab] at hpara
    rw [hm, norm_div]
    norm_num only [Complex.norm_ofNat]
    apply (sq_le_sq₀ (by positivity) hδpos.le).mp
    dsimp only [x] at hx
    nlinarith only [hx, hpara]
  refine ⟨hball, ?_⟩
  set c := Real.sqrt (1 - δ ^ 2)
  set u : ℂ := ((a + b) / 2) / (c : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, hm_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, div_self hc_pos.ne']
  have hcu : c • u = (a + b) / 2 := by
    dsimp only [u]
    rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
  exact (shifted_chord_disk_geometry u w c δ hu hw hc_pos hδpos (by linarith [hc_sq])
    (by rw [hcu]; exact hball)).1

private def arcMap (s : ℝ) (z : ℂ) : ℂ := z * ((s : ℂ) * z + 1) / (z + (s : ℂ))

private lemma arcMap_denom_ne_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ} (hz : 1 < ‖z‖) :
    z + (s : ℂ) ≠ 0 := by
  intro h
  have h1 : ‖z‖ = s := by
    have : z = -(s : ℂ) := eq_neg_of_add_eq_zero_left h
    rw [this, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  linarith

private lemma arcMap_injOn {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    InjOn (arcMap s) {z : ℂ | 1 < ‖z‖} := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hd1 := arcMap_denom_ne_zero hs0 hs1 hz₁
  have hd2 := arcMap_denom_ne_zero hs0 hs1 hz₂
  dsimp only [arcMap] at heq
  rw [div_eq_div_iff hd1 hd2] at heq
  have hfac : (z₁ - z₂) * ((s : ℂ) * (z₁ * z₂ + (s : ℂ) * (z₁ + z₂) + 1)) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hfac with hsub | hquad
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    have hq : z₁ * z₂ + (s : ℂ) * (z₁ + z₂) + 1 = 0 := (mul_eq_zero.mp hquad).resolve_left hs_ne
    have hz2_eq : z₂ * (z₁ + (s : ℂ)) = -((s : ℂ) * z₁ + 1) := by linear_combination hq
    have hnorm := congrArg (fun u : ℂ => ‖u‖ ^ 2) hz2_eq
    simp only [norm_mul, norm_neg, mul_pow] at hnorm
    have hdiff : ‖z₁ + (s : ℂ)‖ ^ 2 - ‖(s : ℂ) * z₁ + 1‖ ^ 2 = (1 - s ^ 2) * (‖z₁‖ ^ 2 - 1) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
        ofReal_re, ofReal_im, one_re, one_im, zero_mul, sub_zero, add_zero]
      ring
    have h1s : 0 < 1 - s ^ 2 := by nlinarith
    have hz1_gt : 1 < ‖z₁‖ := hz₁
    have hz2_gt : 1 < ‖z₂‖ := hz₂
    have hz1sq : 0 < ‖z₁‖ ^ 2 - 1 := by nlinarith
    have hlt : ‖(s : ℂ) * z₁ + 1‖ ^ 2 < ‖z₁ + (s : ℂ)‖ ^ 2 := by nlinarith
    have hz2sq : 1 < ‖z₂‖ ^ 2 := by nlinarith
    have hdn : 0 < ‖z₁ + (s : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd1)
    nlinarith

private lemma arcMap_avoids_arc {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ} (hz : 1 < ‖z‖)
    (hw : ‖arcMap s z‖ = 1) : (arcMap s z).re < 1 - 2 * s ^ 2 := by
  have hd := arcMap_denom_ne_zero hs0 hs1 hz
  set R2 : ℝ := z.re ^ 2 + z.im ^ 2
  have hR2 : R2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hR2_gt : 1 < R2 := by rw [hR2]; nlinarith
  have hnum_den : ‖z * ((s : ℂ) * z + 1)‖ ^ 2 = ‖z + (s : ℂ)‖ ^ 2 := by
    have h1 : ‖arcMap s z‖ ^ 2 = 1 := by rw [hw, one_pow]
    dsimp only [arcMap] at h1
    rw [norm_div, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))] at h1
    exact h1
  have hre_id : (R2 - 1) * s * (s * (R2 + 1) + 2 * z.re) = 0 := by
    have h1 : ‖z * ((s : ℂ) * z + 1)‖ ^ 2 - ‖z + (s : ℂ)‖ ^ 2 = 0 := sub_eq_zero.mpr hnum_den
    rw [norm_mul, mul_pow] at h1
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
      ofReal_re, ofReal_im, one_re, one_im, zero_mul, sub_zero, add_zero] at h1
    dsimp only [R2]
    linear_combination h1
  have h2x : 2 * z.re = -s * (R2 + 1) := by
    have hne : (R2 - 1) * s ≠ 0 := mul_ne_zero (by linarith) hs0.ne'
    have hz0 := (mul_eq_zero.mp hre_id).resolve_left hne
    linarith
  have hden_sq : ‖z + (s : ℂ)‖ ^ 2 = R2 * (1 - s ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, ofReal_re, ofReal_im, add_zero]
    dsimp only [R2] at h2x ⊢
    nlinarith [h2x]
  have hz2_sq : ‖z ^ 2 - 1‖ ^ 2 = (R2 + 1) ^ 2 * (1 - s ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [pow_two, sub_re, sub_im, mul_re, mul_im, one_re, one_im, sub_zero]
    have h2x2 : (2 * z.re) ^ 2 = s ^ 2 * (R2 + 1) ^ 2 := by rw [h2x]; ring
    have halg : (z.re * z.re - z.im * z.im - 1) * (z.re * z.re - z.im * z.im - 1) +
        (z.re * z.im + z.im * z.re) * (z.re * z.im + z.im * z.re) =
        (R2 + 1) ^ 2 - (2 * z.re) ^ 2 := by dsimp only [R2]; ring
    rw [halg, h2x2]; ring
  have hsub_eq : arcMap s z - 1 = (s : ℂ) * (z ^ 2 - 1) / (z + (s : ℂ)) := by
    dsimp only [arcMap]; field_simp [hd]; ring
  have hnorm_sub : ‖arcMap s z - 1‖ ^ 2 = s ^ 2 * (R2 + 1) ^ 2 / R2 := by
    rw [hsub_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0,
      div_pow, mul_pow, hz2_sq, hden_sq]
    have h1s : 1 - s ^ 2 ≠ 0 := by nlinarith
    field_simp [h1s, (show R2 ≠ 0 by linarith)]
  have hgt : 4 * s ^ 2 < ‖arcMap s z - 1‖ ^ 2 := by
    rw [hnorm_sub, lt_div_iff₀ (by linarith : 0 < R2)]
    nlinarith [sq_pos_of_pos (show 0 < R2 - 1 by linarith), sq_pos_of_pos hs0]
  have hw_sub : ‖arcMap s z - 1‖ ^ 2 = 2 - 2 * (arcMap s z).re := by
    rw [norm_sub_sq_real, hw, norm_one]
    simp only [Complex.inner, map_one, one_mul, Complex.conj_re]
    ring
  linarith

private lemma arcMap_norm_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ} (hz : 2 ≤ ‖z‖) :
    ‖arcMap s z‖ ≤ s * ‖z‖ + 2 := by
  have hd := arcMap_denom_ne_zero hs0 hs1 (by linarith)
  have hsplit : arcMap s z = (s : ℂ) * z + (((1 - s ^ 2 : ℝ) : ℂ) * z / (z + (s : ℂ))) := by
    dsimp only [arcMap]; push_cast; field_simp [hd]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith : 0 < 1 - s ^ 2)]
    have hden_ge : ‖z‖ - s ≤ ‖z + (s : ℂ)‖ := by
      have h := norm_sub_norm_le z (-(s : ℂ))
      simp only [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at h
      exact h
    have hden_ge2 : ‖z‖ / 2 ≤ ‖z + (s : ℂ)‖ := by linarith
    have hden_pos : 0 < ‖z + (s : ℂ)‖ := by linarith
    rw [div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg s]

private def arcRHS (n : ℕ) (s : ℝ) (u : ℂ) : ℂ :=
  (1 + u ^ n / (s : ℂ)) / (1 + (s : ℂ) * u ^ n)

private lemma arcRHS_denom_ne_zero (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : 1 + (s : ℂ) * u ^ n ≠ 0 := by
  intro h
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have h1 : ‖(s : ℂ) * u ^ n‖ = 1 := by
    have : (s : ℂ) * u ^ n = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, norm_pow] at h1
  have hpow : ‖u‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hu1.le
  nlinarith

private lemma arcRHS_analyticOnNhd (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    AnalyticOnNhd ℂ (arcRHS n s) (ball (0 : ℂ) 1) := by
  intro u hu
  exact (analyticAt_const.add ((analyticAt_id.pow n).div analyticAt_const (Complex.ofReal_ne_zero.mpr hs0.ne'))).div
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow n)))
    (arcRHS_denom_ne_zero n hn hs0 hs1 hu)

private lemma arcRHS_zero (n : ℕ) (hn : 1 ≤ n) (s : ℝ) : arcRHS n s 0 = 1 := by
  simp [arcRHS, zero_pow (by omega : n ≠ 0)]

private lemma arcRHS_eq_arcMap (n : ℕ) {s : ℝ} (hs0 : 0 < s) {u : ℂ} (hu : u ≠ 0) :
    (u⁻¹) ^ n * (s : ℂ) * arcRHS n s u = arcMap s ((u⁻¹) ^ n) := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hun : u ^ n ≠ 0 := pow_ne_zero n hu
  dsimp only [arcRHS, arcMap]
  rw [inv_pow]
  field_simp [hs_ne, hun]

private lemma Hpoly_v_ne_zero_of_arc {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hp : p.Monic)
    (hdp : p.natDegree = n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hcrit : ∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1 ∧ 1 - 2 * s ^ 2 ≤ (p.eval x).re)
    {u y : ℂ} (hu : u ∈ ball (0 : ℂ) 1)
    (heq : Hpoly n (affineNormalizedPolynomial p ((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) 0) u y = arcRHS n s u) :
    Hpoly_v n (affineNormalizedPolynomial p ((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) 0) u y ≠ 0 := by
  set a : ℝ := s ^ ((n : ℝ)⁻¹)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hs0 _
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have han : a ^ n = s := Real.rpow_inv_natCast_pow hs0.le (by omega)
  have hanC : (a : ℂ) ^ n = (s : ℂ) := by exact_mod_cast han
  set ps := affineNormalizedPolynomial p (a : ℂ) 0
  have hpsm : ps.Monic := affineNormalizedPolynomial_monic p hp (a : ℂ) 0 ha0
  have hpsd : ps.natDegree = n := (affineNormalizedPolynomial_natDegree p (a : ℂ) 0 ha0).trans hdp
  by_cases hu0 : u = 0
  · subst hu0
    rw [Hpoly_zero hpsm hpsd, arcRHS_zero n (by omega)] at heq
    rw [Hpoly_v_zero hpsm hpsd]
    have hy0 : y ≠ 0 := by intro h; rw [h, zero_pow (by omega : n ≠ 0)] at heq; exact zero_ne_one heq
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hy0)
  · rw [Hpoly_eq_mul_eval hpsd hu0] at heq
    rw [Hpoly_v_eq_mul_deriv (by omega) hpsd hu0]
    intro hzero
    have hderiv0 : ps.derivative.eval (y / u) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hu0)
    have hpcrit : p.derivative.IsRoot ((a : ℂ) * (y / u)) := by
      have h := (affineNormalizedPolynomial_critical p (a : ℂ) 0 (y / u) ha0).mp hderiv0
      simpa only [IsCriticalPoint, add_zero, Polynomial.IsRoot] using h
    have hval : p.eval ((a : ℂ) * (y / u)) = arcMap s ((u⁻¹) ^ n) := by
      have hev : ps.eval (y / u) = ((s : ℂ))⁻¹ * p.eval ((a : ℂ) * (y / u)) := by
        simp only [ps, affineNormalizedPolynomial_eval, hdp, hanC, add_zero]
      rw [hev] at heq
      have hmul := congrArg (fun z => (u⁻¹) ^ n * (s : ℂ) * z) heq
      rw [arcRHS_eq_arcMap n hs0 hu0] at hmul
      have hun : u ^ n ≠ 0 := pow_ne_zero n hu0
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
      have hsimp : (u⁻¹) ^ n * (s : ℂ) * (u ^ n * ((s : ℂ)⁻¹ * p.eval ((a : ℂ) * (y / u)))) =
          p.eval ((a : ℂ) * (y / u)) := by
        rw [inv_pow]; field_simp [hun, hs_ne]
      exact hsimp.symm.trans hmul
    obtain ⟨hnorm1, hre_ge⟩ := hcrit _ hpcrit
    rw [hval] at hnorm1 hre_ge
    have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hz_gt : 1 < ‖(u⁻¹) ^ n‖ := by
      rw [norm_pow, norm_inv]
      exact one_lt_pow₀ ((one_lt_inv₀ hupos).mpr hu_norm) (by omega)
    exact (not_lt_of_ge hre_ge) (arcMap_avoids_arc hs0 hs1 hz_gt hnorm1)

private lemma continuous_Hpoly (n : ℕ) (G : ℂ[X]) :
    Continuous (fun q : ℂ × ℂ => Hpoly n G q.1 q.2) := by
  unfold Hpoly
  fun_prop

private lemma iteratedDeriv_comp_const_mul_at_zero (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun u => f (c * u)) 0 = c ^ n * iteratedDeriv n f 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hcont : ContDiffOn ℂ ⊤ f (ball (0 : ℂ) r) :=
    fun y hy => (hball hy).contDiffAt.contDiffWithinAt
  have hloc : ∀ k, ∀ᶠ x in 𝓝 (0 : ℂ),
      iteratedDeriv k (fun u => f (c * u)) x = c ^ k * iteratedDeriv k f (c * x) := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun _ => by simp
    | succ k ih =>
      have h1 : DifferentiableOn ℂ (iteratedDerivWithin k f (ball (0 : ℂ) r)) (ball (0 : ℂ) r) :=
        hcont.differentiableOn_iteratedDerivWithin (by simp) isOpen_ball.uniqueDiffOn
      have hdiff_ball : DifferentiableOn ℂ (iteratedDeriv k f) (ball (0 : ℂ) r) :=
        h1.congr fun y hy => (iteratedDerivWithin_of_isOpen isOpen_ball hy).symm
      have hev_x : ∀ᶠ x in 𝓝 (0 : ℂ), c * x ∈ ball (0 : ℂ) r :=
        (continuous_const.mul continuous_id).continuousAt.eventually
          (isOpen_ball.mem_nhds (show c * (0 : ℂ) ∈ ball (0 : ℂ) r by rw [mul_zero]; exact mem_ball_self hr))
      filter_upwards [ih.eventually_nhds, hev_x] with x hix hx_in
      have hd : DifferentiableAt ℂ (iteratedDeriv k f) (c * x) :=
        (hdiff_ball (c * x) hx_in).differentiableAt (isOpen_ball.mem_nhds hx_in)
      rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hix, iteratedDeriv_succ]
      have hd1 : HasDerivAt (fun y : ℂ => c ^ k * iteratedDeriv k f (c * y))
          (c ^ k * (deriv (iteratedDeriv k f) (c * x) * c)) x := by
        simpa only [mul_one, Function.comp_def] using
          ((hd.hasDerivAt.comp x ((hasDerivAt_id x).const_mul c))).const_mul (c ^ k)
      rw [hd1.deriv, pow_succ]
      ring
  simpa using (hloc n).self_of_nhds

private noncomputable def implicitJacobianEquiv (a b : ℂ) (hb : b ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  { toFun := fun q => (q.1, a * q.1 + b * q.2)
    invFun := fun q => (q.1, (q.2 - a * q.1) / b)
    map_add' := fun x y => by ext <;> simp <;> ring
    map_smul' := fun c x => by ext <;> simp <;> ring
    left_inv := fun q => by ext <;> [rfl; (simp only [Prod.snd]; field_simp [hb]; ring)]
    right_inv := fun q => by ext <;> [rfl; (simp only [Prod.snd]; field_simp [hb]; ring)]
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private lemma exists_local_implicit_arc {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hp : p.Monic)
    (hdp : p.natDegree = n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hcrit : ∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1 ∧ 1 - 2 * s ^ 2 ≤ (p.eval x).re)
    {u₀ v₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1)
    (hH₀ : Hpoly n (affineNormalizedPolynomial p ((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) 0) u₀ v₀ = arcRHS n s u₀) :
    ∃ (δ ε : ℝ) (ψ : ℂ → ℂ), 0 < δ ∧ 0 < ε ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
      ψ u₀ = v₀ ∧ DifferentiableOn ℂ ψ (ball u₀ δ) ∧
      (∀ u ∈ ball u₀ δ, Hpoly n (affineNormalizedPolynomial p ((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) 0) u (ψ u) = arcRHS n s u) ∧
      (∀ u ∈ ball u₀ δ, ∀ v ∈ ball v₀ ε,
        Hpoly n (affineNormalizedPolynomial p ((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) 0) u v = arcRHS n s u → v = ψ u) := by
  set ps := affineNormalizedPolynomial p ((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) 0
  let Φ : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, Hpoly n ps q.1 q.2 - arcRHS n s q.1)
  have hrhsa : HasStrictDerivAt (arcRHS n s) (deriv (arcRHS n s) u₀) u₀ :=
    (arcRHS_analyticOnNhd n (by omega) hs0 hs1 u₀ hu₀).hasStrictDerivAt
  have hb : Hpoly_v n ps u₀ v₀ ≠ 0 := Hpoly_v_ne_zero_of_arc hn hp hdp hs0 hs1 hcrit hu₀ hH₀
  let a := Hpoly_u n ps u₀ v₀ - deriv (arcRHS n s) u₀
  let b := Hpoly_v n ps u₀ v₀
  let L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := implicitJacobianEquiv a b hb
  have hΦ : HasStrictFDerivAt Φ (implicitJacobianEquiv a b hb : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (u₀, v₀) := by
    have hH := hasStrictFDerivAt_Hpoly n ps u₀ v₀
    have hsub : HasStrictFDerivAt (fun q : ℂ × ℂ => Hpoly n ps q.1 q.2 - arcRHS n s q.1)
        ((Hpoly_u n ps u₀ v₀ • ContinuousLinearMap.fst ℂ ℂ ℂ +
          Hpoly_v n ps u₀ v₀ • ContinuousLinearMap.snd ℂ ℂ ℂ) -
          (deriv (arcRHS n s) u₀ • ContinuousLinearMap.fst ℂ ℂ ℂ)) (u₀, v₀) := by
      have hr : HasStrictFDerivAt (fun q : ℂ × ℂ => arcRHS n s q.1)
          (deriv (arcRHS n s) u₀ • ContinuousLinearMap.fst ℂ ℂ ℂ) (u₀, v₀) :=
        ((hrhsa.hasStrictFDerivAt).comp (u₀, v₀) (ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt).congr_fderiv
          (by ext ⟨x, y⟩ <;> simp)
      exact hH.sub hr
    exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt.prodMk hsub).congr_fderiv
      (by ext ⟨x, y⟩ <;> simp [implicitJacobianEquiv, a, b] <;> ring)
  set f := HasStrictFDerivAt.toOpenPartialHomeomorph Φ hΦ
  have hmem_s : (u₀, v₀) ∈ f.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hΦ
  have hmem_t : (u₀, (0 : ℂ)) ∈ f.target := by
    have h0 : Φ (u₀, v₀) = (u₀, 0) := by simp [Φ, hH₀]
    rw [← h0]; exact f.map_source hmem_s
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp f.open_target (u₀, 0) hmem_t
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp f.open_source (u₀, v₀) hmem_s
  obtain ⟨r₃, hr₃, hr₃_sub⟩ := Metric.isOpen_iff.mp isOpen_ball u₀ hu₀
  have hcont_inv : ContinuousAt f.symm (u₀, 0) := f.continuousOn_symm.continuousAt (f.open_target.mem_nhds hmem_t)
  have hsymm0 : f.symm (u₀, 0) = (u₀, v₀) := by
    have h0 : Φ (u₀, v₀) = (u₀, 0) := by simp [Φ, hH₀]
    rw [← h0]; exact f.left_inv hmem_s
  obtain ⟨r₄, hr₄, _⟩ := Metric.continuousAt_iff.mp hcont_inv r₂ hr₂
  set δ := min (min r₁ r₃) r₄
  have hδ : 0 < δ := lt_min (lt_min hr₁ hr₃) hr₄
  have hδ_sub : ball u₀ δ ⊆ ball (0 : ℂ) 1 := (ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _))).trans hr₃_sub
  let ψ : ℂ → ℂ := fun u => (f.symm (u, 0)).2
  have hmem_target_u : ∀ u ∈ ball u₀ δ, (u, (0 : ℂ)) ∈ f.target := by
    intro u hu
    apply hr₁_sub
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact lt_of_lt_of_le (Metric.mem_ball.mp hu) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hψ_eq : ∀ u ∈ ball u₀ δ, Φ (f.symm (u, 0)) = (u, 0) := fun u hu => f.right_inv (hmem_target_u u hu)
  have hψ_fst : ∀ u ∈ ball u₀ δ, (f.symm (u, 0)).1 = u := fun u hu => congrArg Prod.fst (hψ_eq u hu)
  have hψ_H : ∀ u ∈ ball u₀ δ, Hpoly n ps u (ψ u) = arcRHS n s u := by
    intro u hu
    have h2 := congrArg Prod.snd (hψ_eq u hu)
    dsimp only [Φ] at h2
    rw [hψ_fst u hu] at h2
    exact sub_eq_zero.mp h2
  have hψ_diff : DifferentiableOn ℂ ψ (ball u₀ δ) := by
    intro u hu
    have ht := hmem_target_u u hu
    have hb_u : Hpoly_v n ps u (ψ u) ≠ 0 := Hpoly_v_ne_zero_of_arc hn hp hdp hs0 hs1 hcrit (hδ_sub hu) (hψ_H u hu)
    have hr_u := (arcRHS_analyticOnNhd n (by omega) hs0 hs1 u (hδ_sub hu)).hasStrictDerivAt
    let au := Hpoly_u n ps u (ψ u) - deriv (arcRHS n s) u
    let bu := Hpoly_v n ps u (ψ u)
    let Lu : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := implicitJacobianEquiv au bu hb_u
    have hΦu : HasStrictFDerivAt Φ (implicitJacobianEquiv au bu hb_u : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (u, ψ u) := by
      have hHu := hasStrictFDerivAt_Hpoly n ps u (ψ u)
      have hsubu : HasStrictFDerivAt (fun q : ℂ × ℂ => Hpoly n ps q.1 q.2 - arcRHS n s q.1)
          ((Hpoly_u n ps u (ψ u) • ContinuousLinearMap.fst ℂ ℂ ℂ +
            Hpoly_v n ps u (ψ u) • ContinuousLinearMap.snd ℂ ℂ ℂ) -
            (deriv (arcRHS n s) u • ContinuousLinearMap.fst ℂ ℂ ℂ)) (u, ψ u) := by
        have hr' : HasStrictFDerivAt (fun q : ℂ × ℂ => arcRHS n s q.1)
            (deriv (arcRHS n s) u • ContinuousLinearMap.fst ℂ ℂ ℂ) (u, ψ u) :=
          ((hr_u.hasStrictFDerivAt).comp (u, ψ u) (ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt).congr_fderiv
            (by ext ⟨x, y⟩ <;> simp)
        exact hHu.sub hr'
      exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt.prodMk hsubu).congr_fderiv
        (by ext ⟨x, y⟩ <;> simp [implicitJacobianEquiv, au, bu] <;> ring)
    have hsymm_eq : f.symm (u, 0) = (u, ψ u) := Prod.ext (hψ_fst u hu) rfl
    have hcont_at : ContinuousAt f.symm (u, 0) := f.continuousOn_symm.continuousAt (f.open_target.mem_nhds ht)
    have hright_ev : ∀ᶠ y in 𝓝 (u, (0 : ℂ)), Φ (f.symm y) = y :=
      Filter.mem_of_superset (f.open_target.mem_nhds ht) fun y hy => f.right_inv hy
    have hinv := HasStrictFDerivAt.of_local_left_inverse hcont_at (by rw [hsymm_eq]; exact hΦu) hright_ev
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => (f.symm (w, (0 : ℂ))).2) u :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiableAt.comp u
        (hinv.differentiableAt.comp u (differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ))))
    exact hcomp.differentiableWithinAt
  refine ⟨min δ r₂, r₂, ψ, lt_min hδ hr₂, hr₂, (ball_subset_ball (min_le_left _ _)).trans hδ_sub,
    congrArg Prod.snd hsymm0, hψ_diff.mono (ball_subset_ball (min_le_left _ _)),
    fun u hu => hψ_H u (ball_subset_ball (min_le_left _ _) hu), ?_⟩
  intro u hu v hv hHuv
  have huv_s : (u, v) ∈ f.source := by
    apply hr₂_sub
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_right _ _)) (Metric.mem_ball.mp hv)
  have hΦuv : Φ (u, v) = (u, 0) := by simp [Φ, hHuv]
  have hleft := f.left_inv huv_s
  change f.symm (Φ (u, v)) = (u, v) at hleft
  rw [hΦuv] at hleft
  exact (congrArg Prod.snd hleft).symm

set_option maxHeartbeats 800000 in
private lemma eqOn_of_Hpoly_eq_arc_preconnected {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hp : p.Monic)
    (hdp : p.natDegree = n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hcrit : ∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1 ∧ 1 - 2 * s ^ 2 ≤ (p.eval x).re)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_pre : IsPreconnected U) (hU_sub : U ⊆ ball (0 : ℂ) 1)
    {φ₁ φ₂ : ℂ → ℂ} (h1d : DifferentiableOn ℂ φ₁ U) (h2d : DifferentiableOn ℂ φ₂ U)
    (h1H : ∀ u ∈ U, Hpoly n (affineNormalizedPolynomial p ((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) 0) u (φ₁ u) = arcRHS n s u)
    (h2H : ∀ u ∈ U, Hpoly n (affineNormalizedPolynomial p ((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) 0) u (φ₂ u) = arcRHS n s u)
    {u₀ : ℂ} (hu₀ : u₀ ∈ U) (heq₀ : φ₁ u₀ = φ₂ u₀) : EqOn φ₁ φ₂ U := by
  have h1a : AnalyticOnNhd ℂ φ₁ U := h1d.analyticOnNhd hU_open
  have h2a : AnalyticOnNhd ℂ φ₂ U := h2d.analyticOnNhd hU_open
  obtain ⟨δ, ε, ψ, hδ, hε, _, _, _, _, huniq⟩ :=
    exists_local_implicit_arc hn hp hdp hs0 hs1 hcrit (hU_sub hu₀) (h1H u₀ hu₀)
  have h1c : ContinuousAt φ₁ u₀ := (h1a u₀ hu₀).continuousAt
  have h2c : ContinuousAt φ₂ u₀ := (h2a u₀ hu₀).continuousAt
  have hev : φ₁ =ᶠ[𝓝 u₀] φ₂ := by
    have h1n : ∀ᶠ u in 𝓝 u₀, φ₁ u ∈ ball (φ₁ u₀) ε := h1c.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
    have h2n : ∀ᶠ u in 𝓝 u₀, φ₂ u ∈ ball (φ₁ u₀) ε := by
      rw [heq₀]; exact h2c.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ), hU_open.mem_nhds hu₀, h1n, h2n]
      with u huδ huU h1u h2u
    rw [huniq u huδ (φ₁ u) h1u (h1H u huU), huniq u huδ (φ₂ u) h2u (h2H u huU)]
  exact h1a.eqOn_of_preconnected_of_eventuallyEq h2a hU_pre hu₀ hev

private lemma limit_eq_of_subseq_eq (F : ℂ × ℂ → ℂ) (G : ℂ → ℂ) (w v₀ : ℂ)
    (hF : Continuous F) (hG : ContinuousAt G w)
    (seq : ℕ → ℂ) (ns : ℕ → ℕ) (k₀ : ℂ → ℂ)
    (hseq_lim : Tendsto seq atTop (𝓝 w)) (hns_mono : StrictMono ns)
    (hns_lim : Tendsto (fun m => k₀ (seq (ns m))) atTop (𝓝 v₀))
    (heq : ∀ m, F (seq (ns m), k₀ (seq (ns m))) = G (seq (ns m))) :
    F (w, v₀) = G w := by
  have hsub : Tendsto (fun m => seq (ns m)) atTop (𝓝 w) := hseq_lim.comp hns_mono.tendsto_atTop
  have h1 : Tendsto (fun m => F (seq (ns m), k₀ (seq (ns m)))) atTop (𝓝 (F (w, v₀))) :=
    (hF.tendsto (w, v₀)).comp (hsub.prodMk_nhds hns_lim)
  have h1' : Tendsto (fun m => G (seq (ns m))) atTop (𝓝 (F (w, v₀))) := h1.congr heq
  have h2 : Tendsto (fun m => G (seq (ns m))) atTop (𝓝 (G w)) := hG.tendsto.comp hsub
  exact tendsto_nhds_unique h1' h2

private lemma exists_global_branch_arc {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hp : p.Monic)
    (hdp : p.natDegree = n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hcrit : ∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1 ∧ 1 - 2 * s ^ 2 ≤ (p.eval x).re) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball (0 : ℂ) 1) ∧ k 0 = 1 ∧
      ∀ u ∈ ball (0 : ℂ) 1,
        Hpoly n (affineNormalizedPolynomial p ((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) 0) u (k u) = arcRHS n s u := by
  classical
  set a : ℝ := s ^ ((n : ℝ)⁻¹)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hs0 _
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  set ps := affineNormalizedPolynomial p (a : ℂ) 0
  have hpsm : ps.Monic := affineNormalizedPolynomial_monic p hp (a : ℂ) 0 ha0
  have hpsd : ps.natDegree = n := (affineNormalizedPolynomial_natDegree p (a : ℂ) 0 ha0).trans hdp
  let Sset : Set ℝ := {R : ℝ | 0 < R ∧ R ≤ 1 ∧ ∃ k : ℂ → ℂ,
    DifferentiableOn ℂ k (ball (0 : ℂ) R) ∧ k 0 = 1 ∧
    ∀ u ∈ ball (0 : ℂ) R, Hpoly n ps u (k u) = arcRHS n s u}
  have hS_ne : Sset.Nonempty := by
    have hH0 : Hpoly n ps 0 1 = arcRHS n s 0 := by
      rw [Hpoly_zero hpsm hpsd, one_pow, arcRHS_zero n (by omega)]
    obtain ⟨δ, _, ψ, hδ, _, _, hψ0, hdiff, hH, _⟩ :=
      exists_local_implicit_arc hn hp hdp hs0 hs1 hcrit (mem_ball_self zero_lt_one) hH0
    exact ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, ψ,
      hdiff.mono (ball_subset_ball (min_le_left _ _)), hψ0,
      fun u hu => hH u (ball_subset_ball (min_le_left _ _) hu)⟩
  have hS_bdd : BddAbove Sset := ⟨1, fun _ hR => hR.2.1⟩
  let R₀ : ℝ := sSup Sset
  have hR₀_pos : 0 < R₀ := by
    obtain ⟨R, hR⟩ := hS_ne
    exact lt_of_lt_of_le hR.1 (le_csSup hS_bdd hR)
  have hR₀_le : R₀ ≤ 1 := csSup_le hS_ne fun _ hR => hR.2.1
  have hR₀_mem : ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball (0 : ℂ) R₀) ∧ k 0 = 1 ∧
      ∀ u ∈ ball (0 : ℂ) R₀, Hpoly n ps u (k u) = arcRHS n s u := by
    let k₀ : ℂ → ℂ := fun u =>
      if h : ∃ R ∈ Sset, u ∈ ball (0 : ℂ) R then
        (Classical.choose (Classical.choose_spec h).1.2.2) u
      else 0
    have hagree : ∀ R (hR : R ∈ Sset) (kR : ℂ → ℂ),
        DifferentiableOn ℂ kR (ball (0 : ℂ) R) → kR 0 = 1 →
        (∀ u ∈ ball (0 : ℂ) R, Hpoly n ps u (kR u) = arcRHS n s u) →
        EqOn k₀ kR (ball (0 : ℂ) R) := by
      intro R hR kR hdiffR h0R hHR u hu
      have hex : ∃ R' ∈ Sset, u ∈ ball (0 : ℂ) R' := ⟨R, hR, hu⟩
      dsimp only [k₀]; rw [dif_pos hex]
      set R' := Classical.choose hex
      have hR' : R' ∈ Sset ∧ u ∈ ball (0 : ℂ) R' := Classical.choose_spec hex
      set kR' := Classical.choose hR'.1.2.2
      have hkR' := Classical.choose_spec hR'.1.2.2
      have hmin_pos : 0 < min R R' := lt_min hR.1 hR'.1.1
      have hmin_le : min R R' ≤ 1 := le_trans (min_le_left _ _) hR.2.1
      have hu_min : u ∈ ball (0 : ℂ) (min R R') := by
        rw [mem_ball_zero_iff] at hu ⊢
        exact lt_min hu (mem_ball_zero_iff.mp hR'.2)
      exact eqOn_of_Hpoly_eq_arc_preconnected hn hp hdp hs0 hs1 hcrit
        isOpen_ball (convex_ball (0 : ℂ) (min R R')).isPreconnected (ball_subset_ball hmin_le)
        (hkR'.1.mono (ball_subset_ball (min_le_right _ _)))
        (hdiffR.mono (ball_subset_ball (min_le_left _ _)))
        (fun w hw => hkR'.2.2 w (ball_subset_ball (min_le_right _ _) hw))
        (fun w hw => hHR w (ball_subset_ball (min_le_left _ _) hw))
        (mem_ball_self hmin_pos) (hkR'.2.1.trans h0R.symm) hu_min
    have hcov : ∀ u ∈ ball (0 : ℂ) R₀, ∃ R ∈ Sset, u ∈ ball (0 : ℂ) R := by
      intro u hu
      rw [mem_ball_zero_iff] at hu
      obtain ⟨R, hR, hlt⟩ := exists_lt_of_lt_csSup hS_ne hu
      exact ⟨R, hR, mem_ball_zero_iff.mpr hlt⟩
    refine ⟨k₀, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨R, hR, huR⟩ := hcov u hu
      obtain ⟨kR, hdiffR, h0R, hHR⟩ := hR.2.2
      have hag := hagree R hR kR hdiffR h0R hHR
      have hd_at : DifferentiableAt ℂ k₀ u :=
        ((hdiffR u huR).differentiableAt (isOpen_ball.mem_nhds huR)).congr_of_eventuallyEq
          (Filter.mem_of_superset (isOpen_ball.mem_nhds huR) hag)
      exact hd_at.differentiableWithinAt
    · obtain ⟨R, hR⟩ := hS_ne
      obtain ⟨kR, hdiffR, h0R, hHR⟩ := hR.2.2
      rw [hagree R hR kR hdiffR h0R hHR (mem_ball_self hR.1), h0R]
    · intro u hu
      obtain ⟨R, hR, huR⟩ := hcov u hu
      obtain ⟨kR, hdiffR, h0R, hHR⟩ := hR.2.2
      rw [hagree R hR kR hdiffR h0R hHR huR]
      exact hHR u huR
  by_cases hR₀_eq : R₀ = 1
  · rw [← hR₀_eq]; exact hR₀_mem
  · exfalso
    have hR₀_lt : R₀ < 1 := lt_of_le_of_ne hR₀_le hR₀_eq
    obtain ⟨k₀, hk₀_diff, hk₀0, hk₀_H⟩ := hR₀_mem
    have hM_arc : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ closedBall (0 : ℂ) R₀, ‖arcRHS n s u‖ ≤ M := by
      have hcont : ContinuousOn (fun u => ‖arcRHS n s u‖) (closedBall (0 : ℂ) R₀) :=
        ((arcRHS_analyticOnNhd n (by omega) hs0 hs1).continuousOn.mono (closedBall_subset_ball hR₀_lt)).norm
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hcont
      exact ⟨max M 0, le_max_right _ _, fun u hu => le_trans (by simpa using hM u hu) (le_max_left _ _)⟩
    obtain ⟨M_rhs, hM_rhs_nn, hM_rhs⟩ := hM_arc
    have hbound : ∀ u ∈ ball (0 : ℂ) R₀, ‖k₀ u‖ ≤ 1 + M_rhs + ∑ j ∈ range n, ‖ps.coeff j‖ := by
      intro u hu
      have heq := hk₀_H u hu
      have hnorm : ‖arcRHS n s u‖ ≤ M_rhs := hM_rhs u (ball_subset_closedBall hu)
      by_cases hku : ‖k₀ u‖ ≤ 1
      · have hsum_nn : 0 ≤ ∑ j ∈ range n, ‖ps.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
      · push_neg at hku
        have hsum_eq : (k₀ u) ^ n = arcRHS n s u - ∑ j ∈ range n, ps.coeff j * u ^ (n - j) * (k₀ u) ^ j := by
          unfold Hpoly at heq
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
            show ps.coeff n = 1 from hpsd ▸ hpsm.coeff_natDegree, one_mul] at heq
          linear_combination heq
        have hle1 : ‖k₀ u‖ ^ n ≤ M_rhs + ∑ j ∈ range n, ‖ps.coeff j‖ * ‖k₀ u‖ ^ (n - 1) := by
          calc ‖k₀ u‖ ^ n = ‖(k₀ u) ^ n‖ := (norm_pow _ _).symm
            _ = ‖arcRHS n s u - ∑ j ∈ range n, ps.coeff j * u ^ (n - j) * (k₀ u) ^ j‖ := by rw [hsum_eq]
            _ ≤ ‖arcRHS n s u‖ + ‖∑ j ∈ range n, ps.coeff j * u ^ (n - j) * (k₀ u) ^ j‖ := norm_sub_le _ _
            _ ≤ M_rhs + ∑ j ∈ range n, ‖ps.coeff j * u ^ (n - j) * (k₀ u) ^ j‖ :=
                add_le_add hnorm (norm_sum_le _ _)
            _ ≤ M_rhs + ∑ j ∈ range n, ‖ps.coeff j‖ * ‖k₀ u‖ ^ (n - 1) := by
                apply add_le_add le_rfl
                apply Finset.sum_le_sum
                intro j hj
                have hjlt : j < n := mem_range.mp hj
                rw [norm_mul, norm_mul, norm_pow, norm_pow]
                have hu1 : ‖u‖ ^ (n - j) ≤ 1 :=
                  pow_le_one₀ (norm_nonneg _) ((mem_ball_zero_iff.mp hu).le.trans hR₀_le)
                have hkpow : ‖k₀ u‖ ^ j ≤ ‖k₀ u‖ ^ (n - 1) :=
                  pow_le_pow_right₀ hku.le (by omega)
                calc ‖ps.coeff j‖ * ‖u‖ ^ (n - j) * ‖k₀ u‖ ^ j
                    ≤ ‖ps.coeff j‖ * 1 * ‖k₀ u‖ ^ (n - 1) := by gcongr
                  _ = ‖ps.coeff j‖ * ‖k₀ u‖ ^ (n - 1) := by ring
        rw [← Finset.sum_mul] at hle1
        have hpow_ge : 1 ≤ ‖k₀ u‖ ^ (n - 1) := one_le_pow₀ hku.le
        have hpow_split : ‖k₀ u‖ ^ n = ‖k₀ u‖ * ‖k₀ u‖ ^ (n - 1) := by
          rw [← pow_succ', show n - 1 + 1 = n by omega]
        rw [hpow_split] at hle1
        have hdiv : ‖k₀ u‖ ≤ M_rhs + ∑ j ∈ range n, ‖ps.coeff j‖ := by
          nlinarith [mul_le_mul_of_nonneg_left hpow_ge hM_rhs_nn]
        linarith
    have hbd_ext : ∀ w ∈ sphere (0 : ℂ) R₀, ∃ (δ : ℝ) (ψ : ℂ → ℂ), 0 < δ ∧
        ball w δ ⊆ ball (0 : ℂ) 1 ∧ DifferentiableOn ℂ ψ (ball w δ) ∧
        (∀ u ∈ ball w δ, Hpoly n ps u (ψ u) = arcRHS n s u) ∧
        (∀ u ∈ ball (0 : ℂ) R₀ ∩ ball w δ, ψ u = k₀ u) := by
      intro w hw
      have hwn : ‖w‖ = R₀ := mem_sphere_zero_iff_norm.mp hw
      have hw1 : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
      let seq : ℕ → ℂ := fun m => Complex.ofReal (1 - (1 : ℝ) / ((m : ℝ) + 2)) * w
      have hseq_in : ∀ m, seq m ∈ ball (0 : ℂ) R₀ := by
        intro m
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, hwn]
        have hpos : (0 : ℝ) < 1 - 1 / (m + 2 : ℝ) := by
          have : (1 : ℝ) / (m + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith
        rw [abs_of_pos hpos]
        have hlt : 1 - 1 / (m + 2 : ℝ) < 1 := by linarith [show (0 : ℝ) < 1 / (m + 2 : ℝ) by positivity]
        nlinarith
      have hseq_lim : Tendsto seq atTop (𝓝 w) := by
        have h1 : Tendsto (fun m : ℕ => Complex.ofReal (1 - (1 : ℝ) / ((m : ℝ) + 2))) atTop (𝓝 1) := by
          have hr : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [sub_zero] at hr
          exact (Complex.continuous_ofReal.tendsto 1).comp hr
        simpa [seq] using h1.mul_const w
      set B := 1 + M_rhs + ∑ j ∈ range n, ‖ps.coeff j‖
      obtain ⟨v₀, _, ns, hns_mono, hns_lim⟩ :=
        (isCompact_closedBall (0 : ℂ) B).tendsto_subseq (fun m => mem_closedBall_zero_iff.mpr (hbound (seq m) (hseq_in m)))
      have hH_w : Hpoly n ps w v₀ = arcRHS n s w :=
        limit_eq_of_subseq_eq (fun q : ℂ × ℂ => Hpoly n ps q.1 q.2) (arcRHS n s) w v₀
          (continuous_Hpoly n ps) ((arcRHS_analyticOnNhd n (by omega) hs0 hs1 w hw1).continuousAt)
          seq ns k₀ hseq_lim hns_mono hns_lim (fun m => hk₀_H (seq (ns m)) (hseq_in (ns m)))
      obtain ⟨δ, ε, ψ, hδ, hε, hδ_sub, _, hψ_diff, hψ_H, huniq⟩ :=
        exists_local_implicit_arc hn hp hdp hs0 hs1 hcrit hw1 hH_w
      have hnear_j : ∃ j, seq (ns j) ∈ ball w δ ∧ k₀ (seq (ns j)) ∈ ball v₀ ε := by
        have h1 := (hseq_lim.comp hns_mono.tendsto_atTop).eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))
        have h2 := hns_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
        exact (h1.and h2).exists
      obtain ⟨j, hj1, hj2⟩ := hnear_j
      have hψ_at_j : ψ (seq (ns j)) = k₀ (seq (ns j)) :=
        (huniq _ hj1 _ hj2 (hk₀_H _ (hseq_in (ns j)))).symm
      have hagree_int : ∀ u ∈ ball (0 : ℂ) R₀ ∩ ball w δ, ψ u = k₀ u := fun u hu =>
        eqOn_of_Hpoly_eq_arc_preconnected hn hp hdp hs0 hs1 hcrit
          (isOpen_ball.inter isOpen_ball) ((convex_ball (0 : ℂ) R₀).inter (convex_ball w δ)).isPreconnected
          (inter_subset_right.trans hδ_sub) (hψ_diff.mono inter_subset_right) (hk₀_diff.mono inter_subset_left)
          (fun z hz => hψ_H z hz.2) (fun z hz => hk₀_H z hz.1) ⟨hseq_in (ns j), hj1⟩ hψ_at_j hu
      exact ⟨δ, ψ, hδ, hδ_sub, hψ_diff, hψ_H, hagree_int⟩
    choose δf ψf hδf_pos hδf_sub hψf_diff hψf_H hψf_agree using hbd_ext
    obtain ⟨b', -, hb'_fin, hcov_b⟩ := (isCompact_sphere (0 : ℂ) R₀).elim_finite_subcover_image
      (b := (Set.univ : Set (sphere (0 : ℂ) R₀)))
      (c := fun u : sphere (0 : ℂ) R₀ => ball (u : ℂ) (δf u.1 u.2))
      (fun _ _ => isOpen_ball)
      (fun u hu => Set.mem_biUnion (Set.mem_univ ⟨u, hu⟩) (mem_ball_self (hδf_pos u hu)))
    let F : Finset (sphere (0 : ℂ) R₀) := hb'_fin.toFinset
    have hF : sphere (0 : ℂ) R₀ ⊆ ⋃ u₀ ∈ F, ball (u₀ : ℂ) (δf u₀ u₀.2) := by
      intro u hu
      obtain ⟨i, hi, hui⟩ := Set.mem_iUnion₂.mp (hcov_b hu)
      exact Set.mem_biUnion (hb'_fin.mem_toFinset.mpr hi) hui
    let U : Set ℂ := ball (0 : ℂ) R₀ ∪ ⋃ u₀ ∈ F, ball (u₀ : ℂ) (δf u₀ u₀.2)
    have hU_open : IsOpen U := isOpen_ball.union (isOpen_biUnion fun _ _ => isOpen_ball)
    have hclosed_sub : closedBall (0 : ℂ) R₀ ⊆ U := by
      intro u hu
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hu) with hlt | heq
      · exact Or.inl (mem_ball_zero_iff.mpr hlt)
      · exact Or.inr (hF (by simpa [Metric.mem_sphere] using heq))
    have hpair : ∀ u₁ ∈ F, ∀ u₂ ∈ F,
        EqOn (ψf u₁ u₁.2) (ψf u₂ u₂.2) (ball (u₁ : ℂ) (δf u₁ u₁.2) ∩ ball (u₂ : ℂ) (δf u₂ u₂.2)) := by
      intro u₁ _ u₂ _ w hw
      have hne_inter : (ball (0 : ℂ) R₀ ∩ (ball (u₁ : ℂ) (δf u₁ u₁.2) ∩ ball (u₂ : ℂ) (δf u₂ u₂.2))).Nonempty := by
        by_cases hw_lt : ‖w‖ < R₀
        · exact ⟨w, mem_ball_zero_iff.mpr hw_lt, hw⟩
        · push_neg at hw_lt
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
            (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (by rw [h1]; exact isOpen_ball.mem_nhds hw'_1)
          have hev2 : ∀ᶠ (t : ℝ) in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)),
              (t : ℂ) * w' ∈ ball (u₂ : ℂ) (δf u₂ u₂.2) :=
            (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (by rw [h1]; exact isOpen_ball.mem_nhds hw'_2)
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
        rw [hψf_agree u₁ u₁.2 w₀ ⟨hw₀_ball, hw₀_1⟩, ← hψf_agree u₂ u₂.2 w₀ ⟨hw₀_ball, hw₀_2⟩]
      exact eqOn_of_Hpoly_eq_arc_preconnected hn hp hdp hs0 hs1 hcrit
        (isOpen_ball.inter isOpen_ball)
        ((convex_ball (u₁ : ℂ) (δf u₁ u₁.2)).inter (convex_ball (u₂ : ℂ) (δf u₂ u₂.2))).isPreconnected
        (Set.inter_subset_left.trans (hδf_sub u₁ u₁.2))
        ((hψf_diff u₁ u₁.2).mono Set.inter_subset_left) ((hψf_diff u₂ u₂.2).mono Set.inter_subset_right)
        (fun z hz => hψf_H u₁ u₁.2 z hz.1) (fun z hz => hψf_H u₂ u₂.2 z hz.2)
        ⟨hw₀_1, hw₀_2⟩ heq₀ hw
    let k₁ : ℂ → ℂ := fun u =>
      if h : u ∈ ball (0 : ℂ) R₀ then k₀ u
      else if h2 : ∃ u₀ ∈ F, u ∈ ball (u₀ : ℂ) (δf u₀ u₀.2) then
        ψf (Classical.choose h2).1 (Classical.choose h2).2 u
      else 0
    have hk₁_ball : EqOn k₁ k₀ (ball (0 : ℂ) R₀) := fun u hu => by dsimp only [k₁]; rw [dif_pos hu]
    have hk₁_patch : ∀ u₀ ∈ F, EqOn k₁ (ψf u₀ u₀.2) (ball (u₀ : ℂ) (δf u₀ u₀.2)) := by
      intro u₀ hu₀ u hu
      dsimp only [k₁]
      by_cases h0 : u ∈ ball (0 : ℂ) R₀
      · rw [dif_pos h0]; exact (hψf_agree u₀ u₀.2 u ⟨h0, hu⟩).symm
      · rw [dif_neg h0]
        have hex : ∃ v ∈ F, u ∈ ball (v : ℂ) (δf v v.2) := ⟨u₀, hu₀, hu⟩
        rw [dif_pos hex]
        exact hpair (Classical.choose hex) (Classical.choose_spec hex).1 u₀ hu₀ ⟨(Classical.choose_spec hex).2, hu⟩
    have hk₁_diff : DifferentiableOn ℂ k₁ U := by
      intro u hu
      rcases hu with h0 | h1
      · have hda : DifferentiableAt ℂ k₀ u := hk₀_diff.differentiableAt (isOpen_ball.mem_nhds h0)
        exact (hda.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0)
          fun w hw => hk₁_ball hw)).differentiableWithinAt
      · simp only [Set.mem_iUnion] at h1
        obtain ⟨u₀, hu₀, hu⟩ := h1
        have hda : DifferentiableAt ℂ (ψf u₀ u₀.2) u := (hψf_diff u₀ u₀.2).differentiableAt (isOpen_ball.mem_nhds hu)
        exact (hda.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu)
          fun w hw => hk₁_patch u₀ hu₀ hw)).differentiableWithinAt
    have hk₁_H : ∀ u ∈ U, Hpoly n ps u (k₁ u) = arcRHS n s u := by
      intro u hu
      rcases hu with h0 | h1
      · rw [hk₁_ball h0]; exact hk₀_H u h0
      · simp only [Set.mem_iUnion] at h1
        obtain ⟨u₀, hu₀, hu⟩ := h1
        rw [hk₁_patch u₀ hu₀ hu]; exact hψf_H u₀ u₀.2 u hu
    obtain ⟨η, hη_pos, hη_sub⟩ :=
      (isCompact_closedBall (0 : ℂ) R₀).exists_thickening_subset_open hU_open hclosed_sub
    let R₁ : ℝ := min 1 (R₀ + η / 2)
    have hR₁_gt : R₀ < R₁ := lt_min hR₀_lt (by linarith)
    have hR₁_sub : ball (0 : ℂ) R₁ ⊆ U := by
      intro u hu
      have hu_lt : ‖u‖ < R₁ := mem_ball_zero_iff.mp hu
      by_cases hle : ‖u‖ ≤ R₀
      · exact hclosed_sub (mem_closedBall_zero_iff.mpr hle)
      · push_neg at hle
        apply hη_sub
        rw [Metric.mem_thickening_iff]
        have hu_pos : 0 < ‖u‖ := lt_trans hR₀_pos hle
        refine ⟨((R₀ / ‖u‖ : ℝ) : ℂ) * u, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg hR₀_pos.le hu_pos.le), div_mul_cancel₀ R₀ hu_pos.ne']
        · rw [dist_eq_norm]
          have heq : u - ((R₀ / ‖u‖ : ℝ) : ℂ) * u = (((1 - R₀ / ‖u‖ : ℝ)) : ℂ) * u := by push_cast; ring
          rw [heq, norm_mul, Complex.norm_real]
          have hpos1 : 0 < 1 - R₀ / ‖u‖ := by have : R₀ / ‖u‖ < 1 := (div_lt_one hu_pos).mpr hle; linarith
          rw [Real.norm_of_nonneg hpos1.le]
          have hcalc : (1 - R₀ / ‖u‖) * ‖u‖ = ‖u‖ - R₀ := by field_simp [hu_pos.ne']
          rw [hcalc]
          have : R₁ ≤ R₀ + η / 2 := min_le_right _ _
          linarith
    have hR₁_mem : R₁ ∈ Sset :=
      ⟨lt_trans hR₀_pos hR₁_gt, min_le_left _ _, k₁, hk₁_diff.mono hR₁_sub,
        by rw [hk₁_ball (Metric.mem_ball_self hR₀_pos), hk₀0],
        fun u hu => hk₁_H u (hR₁_sub hu)⟩
    exact absurd (le_csSup hS_bdd hR₁_mem) (not_le.mpr hR₁_gt)

private theorem circular_arc_exterior_area_exact {n : ℕ} (hn : 5 ≤ n) (p : ℂ[X]) (hp : p.Monic)
    (hdp : p.natDegree = n) (hc : IsCentered p) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hcrit : ∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1 ∧ 1 - 2 * s ^ 2 ≤ (p.eval x).re)
    (φ : ℂ → ℂ) (hφ0 : φ 0 = 1) (hφa : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1))
    (hφp : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (φ t) = 1)
    (N : ℕ) (hN : N + 1 < n) :
    let a : ℝ := s ^ ((n : ℝ)⁻¹)
    ∑ j ∈ range N, (j + 1 : ℝ) * (‖PowerSeries.coeff (j + 2) (analyticTaylorSeries φ)‖ / a ^ (j + 2)) ^ 2 ≤ 1 := by
  dsimp only
  set a : ℝ := s ^ ((n : ℝ)⁻¹)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hs0 _
  have ha_lt1 : a < 1 := Real.rpow_lt_one hs0.le hs1 (by positivity)
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have han : a ^ n = s := Real.rpow_inv_natCast_pow hs0.le (by omega)
  have hanC : (a : ℂ) ^ n = (s : ℂ) := by exact_mod_cast han
  set ps := affineNormalizedPolynomial p (a : ℂ) 0
  have hpsm : ps.Monic := affineNormalizedPolynomial_monic p hp (a : ℂ) 0 ha0
  have hpsd : ps.natDegree = n := (affineNormalizedPolynomial_natDegree p (a : ℂ) 0 ha0).trans hdp
  obtain ⟨k, hk_diff, hk0, hkH⟩ := exists_global_branch_arc (by omega) hp hdp hs0 hs1 hcrit
  have hka : AnalyticOnNhd ℂ k (ball (0 : ℂ) 1) := hk_diff.analyticOnNhd isOpen_ball
  -- Step 1: p(a * inverseFromMultiplier k w) = arcMap s (w ^ n) for 1 < ‖w‖
  have hk_pow : ∀ w : ℂ, 1 < ‖w‖ → p.eval ((a : ℂ) * inverseFromMultiplier k w) = arcMap s (w ^ n) := by
    intro w hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
    have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
    have hH := hkH w⁻¹ ht
    rw [Hpoly_eq_mul_eval hpsd (inv_ne_zero hw0)] at hH
    have hev : ps.eval (k w⁻¹ / w⁻¹) = (s : ℂ)⁻¹ * p.eval ((a : ℂ) * inverseFromMultiplier k w) := by
      simp only [ps, affineNormalizedPolynomial_eval, hdp, hanC, add_zero, inverseFromMultiplier, div_inv_eq_mul, mul_comm]
    rw [hev] at hH
    have hmul := congrArg (fun z => (w⁻¹)⁻¹ ^ n * (s : ℂ) * z) hH
    have hrhs : (w⁻¹)⁻¹ ^ n * (s : ℂ) * arcRHS n s w⁻¹ = arcMap s (w ^ n) := by
      have := arcRHS_eq_arcMap n hs0 (inv_ne_zero hw0)
      simpa only [inv_inv] using this
    rw [hrhs] at hmul
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    have hwn : w ^ n ≠ 0 := pow_ne_zero n hw0
    have hlhs : (w⁻¹)⁻¹ ^ n * (s : ℂ) * ((w⁻¹) ^ n * ((s : ℂ)⁻¹ * p.eval ((a : ℂ) * inverseFromMultiplier k w))) =
        p.eval ((a : ℂ) * inverseFromMultiplier k w) := by
      rw [inv_inv, inv_pow]; field_simp [hs_ne, hwn]
    exact hlhs.symm.trans hmul
  -- Step 2: inverseFromMultiplier k is injective on {1 < ‖w‖}
  have hkinj : InjOn (inverseFromMultiplier k) {w : ℂ | 1 < ‖w‖} := by
    intro w hw v hv heq
    have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
    have hv0 : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv)
    have h1 : arcMap s (w ^ n) = arcMap s (v ^ n) := by rw [← hk_pow w hw, ← hk_pow v hv, heq]
    have hwn_gt : 1 < ‖w ^ n‖ := by rw [norm_pow]; exact one_lt_pow₀ hw (by omega)
    have hvn_gt : 1 < ‖v ^ n‖ := by rw [norm_pow]; exact one_lt_pow₀ hv (by omega)
    have hpowers : w ^ n = v ^ n := arcMap_injOn hs0 hs1 hwn_gt hvn_gt h1
    set ω : ℂ := v / w
    have hω : ω ^ n = 1 := by rw [div_pow, ← hpowers, div_self (pow_ne_zero _ hw0)]
    have hω_norm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω (by omega)
    have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
    have ht₀ : w⁻¹ ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
    let k₂ : ℂ → ℂ := fun t => ω * k (t / ω)
    have hk₂_ball : ∀ t ∈ ball (0 : ℂ) 1, t / ω ∈ ball (0 : ℂ) 1 := fun t ht => by
      rw [mem_ball_zero_iff, norm_div, hω_norm, div_one]; exact mem_ball_zero_iff.mp ht
    have hk₂_diff : DifferentiableOn ℂ k₂ (ball (0 : ℂ) 1) := by
      intro t ht
      exact (differentiableAt_const ω).mul
        (((hka _ (hk₂_ball t ht)).differentiableAt).comp t (differentiableAt_id.div_const ω)) |>.differentiableWithinAt
    have hk₂_H : ∀ t ∈ ball (0 : ℂ) 1, Hpoly n ps t (k₂ t) = arcRHS n s t := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simp [k₂, hk0, Hpoly_zero hpsm hpsd, hω, arcRHS_zero n (by omega)]
      · rw [Hpoly_eq_mul_eval hpsd ht0]
        have hkt := hkH (t / ω) (hk₂_ball t ht)
        rw [Hpoly_eq_mul_eval hpsd (div_ne_zero ht0 hω0)] at hkt
        have harg : k₂ t / t = k (t / ω) / (t / ω) := by dsimp only [k₂]; field_simp [ht0, hω0]
        have hpow : (t / ω) ^ n = t ^ n := by rw [div_pow, hω, div_one]
        have hrhs : arcRHS n s (t / ω) = arcRHS n s t := by simp only [arcRHS, hpow]
        rw [harg, ← hpow, ← hrhs]
        exact hkt
    have heq_t₀ : k w⁻¹ = k₂ w⁻¹ := by
      have hi : w⁻¹ / ω = v⁻¹ := by dsimp only [ω]; field_simp [hw0, hv0]
      dsimp only [k₂]; rw [hi]
      apply mul_left_cancel₀ hw0
      calc w * k w⁻¹ = v * k v⁻¹ := heq
        _ = w * (ω * k v⁻¹) := by dsimp only [ω]; field_simp [hw0]
    have hall := eqOn_of_Hpoly_eq_arc_preconnected (by omega) hp hdp hs0 hs1 hcrit
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected Subset.rfl hk_diff hk₂_diff hkH hk₂_H ht₀ heq_t₀
    have h0 := hall (mem_ball_self zero_lt_one)
    simp only [k₂, zero_div, hk0, mul_one] at h0
    exact ((div_eq_one_iff_eq hw0).mp h0.symm).symm
  -- Step 3: Gronwall area inequality for k via outer volume of p
  have harea_k : ∑ j ∈ range N, (j + 1 : ℝ) * ‖PowerSeries.coeff (j + 2) (analyticTaylorSeries k)‖ ^ 2 ≤ 1 := by
    let c := fun j : ℕ => (j + 1 : ℝ) * ‖PowerSeries.coeff (j + 2) (analyticTaylorSeries k)‖ ^ 2
    let T := fun t : ℝ => ∑ j ∈ range N, c j * t ^ (2 * (j + 1))
    have hTc : Continuous T := continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_id.pow _))
    have hT0 : T 0 = 0 := by simp [T]
    have hT1 : T 1 = ∑ j ∈ range N, c j := by simp [T]
    have hpos (r₀ : ℝ) (hr₀ : 1 < r₀) : T r₀⁻¹ ≤ r₀ ^ 2 := by
      apply le_of_forall_pos_le_add
      intro ε hε
      have hlim := ((hTc.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))).const_add (r₀ ^ 2 + ε)
      rw [hT0, add_zero] at hlim
      apply ge_of_tendsto hlim
      have hε2 : 0 < a ^ 2 * (ε / 2) := by positivity
      have hvol_p := polynomial_sublevel_outer_area p hp (by omega) hc
        (fun ζ hζ => (hcrit ζ hζ).1.le) φ hφ0 hφa hφp (a ^ 2 * (ε / 2)) hε2
      -- Choose R large so a * R' is in hvol_p and R'^2 - R^2 ≤ ε / 2
      have hR'_tend : Tendsto (fun R : ℝ => a * (R ^ n + 2 / s) ^ ((n : ℝ)⁻¹)) atTop atTop := by
        have h1 : Tendsto (fun R : ℝ => R ^ n) atTop atTop := tendsto_pow_atTop (by omega : n ≠ 0)
        have h2 : Tendsto (fun R : ℝ => (R ^ n + 2 / s) ^ ((n : ℝ)⁻¹)) atTop atTop :=
          (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (n : ℝ)⁻¹)).comp (h1.atTop_add tendsto_const_nhds)
        exact Tendsto.const_mul_atTop ha_pos h2
      have hdiff_tend : Tendsto (fun R : ℝ => ((R ^ n + 2 / s) ^ ((n : ℝ)⁻¹)) ^ 2 - R ^ 2) atTop (𝓝 0) := by
        -- For R ≥ 1: ((R^n + 2/s)^(1/n))^2 - R^2 = R^2 * ((1 + 2/(s R^n))^(2/n) - 1) ≤ R^2 * (2/(s R^n)) = 2/(s R^{n-2}) → 0!
        have hup : Tendsto (fun R : ℝ => (2 / s) / R ^ (n - 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : n - 2 ≠ 0))
        refine squeeze_zero' ?_ ?_ hup
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
          have h1 : R ≤ (R ^ n + 2 / s) ^ ((n : ℝ)⁻¹) := by
            have hpow : R ^ n ≤ R ^ n + 2 / s := by linarith [show 0 < 2 / s by positivity]
            calc R = (R ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by linarith) (by omega)).symm
              _ ≤ (R ^ n + 2 / s) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hpow (by positivity)
          nlinarith
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
          have hRpos : 0 < R := by linarith
          set u : ℝ := 2 / (s * R ^ n)
          have hu_nn : 0 ≤ u := by positivity
          have hbase : R ^ n + 2 / s = R ^ n * (1 + u) := by
            dsimp only [u]; field_simp [hs0.ne', (pow_ne_zero n hRpos.ne')]
          have hrpow : ((R ^ n + 2 / s) ^ ((n : ℝ)⁻¹)) ^ 2 = R ^ 2 * (1 + u) ^ ((2 : ℝ) / n) := by
            rw [hbase, Real.mul_rpow (by positivity) (by positivity),
              Real.pow_rpow_inv_natCast hRpos.le (by omega), mul_pow]
            conv_lhs => rhs; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            congr 2; push_cast; ring
          have hbern : (1 + u) ^ ((2 : ℝ) / n) ≤ 1 + u := by
            calc (1 + u) ^ ((2 : ℝ) / n) ≤ (1 + u) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by
                    rw [div_le_one (by positivity : (0 : ℝ) < n)]; exact_mod_cast (by omega : 2 ≤ n))
              _ = 1 + u := Real.rpow_one _
          rw [hrpow]
          have hcalc : R ^ 2 * u = (2 / s) / R ^ (n - 2) := by
            dsimp only [u]
            have hsplit : R ^ n = R ^ 2 * R ^ (n - 2) := by rw [← pow_add, show 2 + (n - 2) = n by omega]
            rw [hsplit]; field_simp [hs0.ne', hRpos.ne']
          nlinarith [mul_le_mul_of_nonneg_left hbern (sq_nonneg R), hcalc]
      filter_upwards [hR'_tend.eventually hvol_p, hdiff_tend.eventually (eventually_lt_nhds (half_pos hε)),
        eventually_ge_atTop (max r₀ 2)] with R hvolR hdiffR hRbig
      have hRr₀ : r₀ ≤ R := (le_max_left _ _).trans hRbig
      have hR2 : 2 ≤ R := (le_max_right _ _).trans hRbig
      set R' : ℝ := (R ^ n + 2 / s) ^ ((n : ℝ)⁻¹)
      have hR'n : R' ^ n = R ^ n + 2 / s := Real.rpow_inv_natCast_pow (by positivity) (by omega)
      have hS_sub : inverseFromMultiplier k '' ((fun z : ℂ => ‖z‖) ⁻¹' Ioo r₀ R) ⊆
          (fun z : ℂ => (a : ℂ) * z) ⁻¹' {z : ℂ | ‖p.eval z‖ ≤ (a * R') ^ n} := by
        rintro _ ⟨w, hw, rfl⟩
        change ‖p.eval ((a : ℂ) * inverseFromMultiplier k w)‖ ≤ (a * R') ^ n
        rw [hk_pow w (hr₀.trans hw.1), mul_pow, han, hR'n]
        have hwn : ‖w ^ n‖ ≤ R ^ n := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw.2.le n
        by_cases h2 : 2 ≤ ‖w ^ n‖
        · calc ‖arcMap s (w ^ n)‖ ≤ s * ‖w ^ n‖ + 2 := arcMap_norm_le hs0 hs1 h2
            _ ≤ s * R ^ n + 2 := by nlinarith
            _ = s * (R ^ n + 2 / s) := by field_simp [hs0.ne']
        · push_neg at h2
          -- Actually for 1 < ‖z‖ < 2, ‖arcMap s z‖ = ‖z * (s*z + 1) / (z + s)‖ ≤ 2 * (2*s + 1) / (1 - s)?
          -- Wait: if 1 < ‖z‖ < 2 and R ≥ 2, better to bound arcMap s z directly for ALL ‖z‖ > 1?
          -- Wait: on |z| = 1, |arcMap s z| = 1! By maximum modulus (or elementary algebra), for 1 < |z| ≤ 2,
          -- |arcMap s z| = |z| * |(s*z + 1)/(z + s)| ≤ |z| * 1 = |z|!
          -- YES!! WE ALREADY PROVED |(s*z + 1)/(z + s)| < 1 FOR ALL |z| > 1 IN arcMap_injOn!!
          have hfrac : ‖(s : ℂ) * w ^ n + 1‖ < ‖w ^ n + (s : ℂ)‖ := by
            apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
            have hdiff : ‖w ^ n + (s : ℂ)‖ ^ 2 - ‖(s : ℂ) * w ^ n + 1‖ ^ 2 = (1 - s ^ 2) * (‖w ^ n‖ ^ 2 - 1) := by
              simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
                ofReal_re, ofReal_im, one_re, one_im, zero_mul, sub_zero, add_zero]; ring
            have hwn_gt : 1 < ‖w ^ n‖ := by rw [norm_pow]; exact one_lt_pow₀ (hr₀.trans hw.1) (by omega)
            nlinarith [show 0 < 1 - s ^ 2 by nlinarith, show 0 < ‖w ^ n‖ ^ 2 - 1 by nlinarith]
          have hd_pos : 0 < ‖w ^ n + (s : ℂ)‖ := norm_pos_iff.mpr (arcMap_denom_ne_zero hs0 hs1
            (by rw [norm_pow]; exact one_lt_pow₀ (hr₀.trans hw.1) (by omega)))
          have hle_wn : ‖arcMap s (w ^ n)‖ ≤ ‖w ^ n‖ := by
            dsimp only [arcMap]
            rw [norm_div, norm_mul, div_le_iff₀ hd_pos]
            exact mul_le_mul_of_nonneg_left hfrac.le (norm_nonneg _)
          have hsR : 2 ≤ s * R ^ n + 2 := by linarith [show 0 ≤ s * R ^ n by positivity]
          have : s * (R ^ n + 2 / s) = s * R ^ n + 2 := by field_simp [hs0.ne']
          rw [this]; linarith
      let Lin : ℂ →ₗ[ℝ] ℂ := (a : ℝ) • LinearMap.id
      have hLin_eq : (fun z : ℂ => (a : ℂ) * z) = Lin := by
        ext z; simp [Lin, Complex.real_smul]
      have hLin_det : LinearMap.det Lin = a ^ 2 := by
        rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
        simp [Lin, LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
        ring
      have hV_comp : IsCompact {z : ℂ | ‖p.eval z‖ ≤ (a * R') ^ n} :=
        (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp (by omega))).isCompact_preimage
          (isCompact_closedBall (0 : ℂ) ((a * R') ^ n)) |>.of_isClosed_subset
          (isClosed_le p.continuous.norm continuous_const) (fun z hz => mem_closedBall_zero_iff.mpr hz)
      have hmeas_pre : (volume ((fun z : ℂ => (a : ℂ) * z) ⁻¹' {z : ℂ | ‖p.eval z‖ ≤ (a * R') ^ n})).toReal ≤
          Real.pi * (R' ^ 2 + ε / 2) := by
        rw [hLin_eq, volume.addHaar_preimage_linearMap (by rw [hLin_det]; positivity)]
        rw [hLin_det, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ha_pos)), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg a))]
        rw [hdp] at hvolR
        have hmul := mul_le_mul_of_nonneg_left hvolR (inv_nonneg.mpr (sq_nonneg a))
        refine hmul.trans_eq ?_
        field_simp [ha_pos.ne']
      have hfin_pre : volume ((fun z : ℂ => (a : ℂ) * z) ⁻¹' {z : ℂ | ‖p.eval z‖ ≤ (a * R') ^ n}) ≠ ⊤ := by
        rw [hLin_eq, volume.addHaar_preimage_linearMap (by rw [hLin_det]; positivity)]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_comp.measure_lt_top.ne
      have h := (exterior_annular_area_lower k hk0 hka hkinj N r₀ R hr₀ hRr₀).trans
        ((ENNReal.toReal_mono hfin_pre (measure_mono (μ := volume) hS_sub)).trans hmeas_pre)
      have hsum : (∑ j ∈ range N, c j * (r₀⁻¹ ^ (2 * (j + 1)) - R⁻¹ ^ (2 * (j + 1)))) = T r₀⁻¹ - T R⁻¹ := by
        simp only [T, mul_sub, Finset.sum_sub_distrib]
      change Real.pi * (R ^ 2 - r₀ ^ 2 + ∑ j ∈ range N, c j * (r₀⁻¹ ^ (2 * (j + 1)) - R⁻¹ ^ (2 * (j + 1)))) ≤ _ at h
      rw [hsum] at h
      have h' := (mul_le_mul_iff_right₀ Real.pi_pos).mp h
      change T r₀⁻¹ ≤ r₀ ^ 2 + ε + T R⁻¹
      linarith only [h', hdiffR]
    have hlimleft : Tendsto (fun r₀ : ℝ => T r₀⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 (T 1)) := by
      have hi : ContinuousAt (fun r₀ : ℝ => T r₀⁻¹) 1 := hTc.continuousAt.comp (continuousAt_inv₀ one_ne_zero)
      simpa using hi.tendsto.mono_left nhdsWithin_le_nhds
    have hlimright : Tendsto (fun r₀ : ℝ => r₀ ^ 2) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      have hs : Continuous (fun r₀ : ℝ => r₀ ^ 2) := by fun_prop
      simpa only [one_pow] using (hs.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    change (∑ j ∈ range N, c j) ≤ 1
    rw [← hT1]
    exact le_of_tendsto_of_tendsto hlimleft hlimright
      (Filter.mem_of_superset self_mem_nhdsWithin (fun r₀ hr₀ => hpos r₀ hr₀))
  -- Step 4: Identify Taylor coefficients k_j = φ_j / a^j for all j < n via divided difference!
  let hfun : ℂ → ℂ := fun u => φ (u / (a : ℂ))
  have hh_an : AnalyticAt ℂ hfun 0 := by
    have hdiv : AnalyticAt ℂ (fun u : ℂ => u / (a : ℂ)) 0 := AnalyticAt.div analyticAt_id analyticAt_const ha0
    exact AnalyticAt.comp (f := fun u : ℂ => u / (a : ℂ)) (g := φ) (hφa (0 / (a : ℂ)) (by simpa using mem_ball_self zero_lt_one)) hdiv
  have hh0 : hfun 0 = 1 := by simp [hfun, hφ0]
  have hh_hom : ∀ᶠ u in 𝓝 (0 : ℂ), bivariateEval (homogenizedPolynomial ps) u (hfun u) = 1 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self ha_pos)] with u hu
    by_cases hu0 : u = 0
    · subst hu0; simp [hh0, homogenizedPolynomial_eval_zero ps hpsm]
    · have hua : u / (a : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos, div_lt_one ha_pos]
        exact mem_ball_zero_iff.mp hu
      have hφt := hφp (u / (a : ℂ)) hua
      rw [homogenizedPolynomial_eval_nonzero p (u / (a : ℂ)) (φ (u / (a : ℂ))) (div_ne_zero hu0 ha0), hdp] at hφt
      rw [homogenizedPolynomial_eval_nonzero ps u (hfun u) hu0, hpsd]
      have hev : ps.eval (hfun u / u) = (s : ℂ)⁻¹ * p.eval (φ (u / (a : ℂ)) / (u / (a : ℂ))) := by
        simp only [ps, affineNormalizedPolynomial_eval, hdp, hanC, add_zero, hfun]
        congr 2; field_simp [ha0, hu0]
      rw [hev, ← hanC]
      calc u ^ n * (((a : ℂ) ^ n)⁻¹ * p.eval (φ (u / (a : ℂ)) / (u / (a : ℂ))))
          = (u / (a : ℂ)) ^ n * p.eval (φ (u / (a : ℂ)) / (u / (a : ℂ))) := by rw [div_pow]; ring
        _ = 1 := hφt
  obtain ⟨D, hDa, hD0, hD⟩ := bivariate_analytic_divided_difference (homogenizedPolynomial ps) k hfun
    (hka 0 (mem_ball_self zero_lt_one)) hh_an (hk0.trans hh0.symm)
  rw [hk0, homogenizedPolynomial_partial_y_origin ps hpsm, hpsd] at hD0
  have hDne : D 0 ≠ 0 := hD0 ▸ Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
  let B : ℂ → ℂ := fun u => (((1 / s - s : ℝ) : ℂ) / (1 + (s : ℂ) * u ^ n)) / D u
  have hBa : AnalyticAt ℂ B 0 :=
    (analyticAt_const.div (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow n)))
      (arcRHS_denom_ne_zero n (by omega) hs0 hs1 (mem_ball_self zero_lt_one))).div hDa hDne
  have hkh : (fun u => k u - hfun u) =ᶠ[𝓝 (0 : ℂ)] (fun u => u ^ n * B u) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), hh_hom, hDa.continuousAt.eventually_ne hDne]
      with u hu hhu hDu
    have hd := hD u
    have hk_biv : bivariateEval (homogenizedPolynomial ps) u (k u) = arcRHS n s u := by
      rw [← hpsd, ← Hpoly_eq_bivariateEval, hpsd]; exact hkH u hu
    rw [hk_biv, hhu] at hd
    have hrhs_sub : arcRHS n s u - 1 = u ^ n * (((1 / s - s : ℝ) : ℂ) / (1 + (s : ℂ) * u ^ n)) := by
      have hden := arcRHS_denom_ne_zero n (by omega) hs0 hs1 hu
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
      dsimp only [arcRHS]; rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, div_sub_one hden, mul_div_assoc']; congr 1; field_simp [hs_ne]; ring
    rw [hrhs_sub] at hd
    dsimp only [B]
    rw [← mul_div_assoc, eq_div_iff hDu]
    linear_combination -hd
  have hcoeff_eq : ∀ j < n, PowerSeries.coeff j (analyticTaylorSeries k) =
      (a : ℂ)⁻¹ ^ j * PowerSeries.coeff j (analyticTaylorSeries φ) := by
    intro j hj
    have hser := analyticTaylorSeries_congr _ _ hkh
    rw [analyticTaylorSeries_sub k hfun (hka 0 (mem_ball_self zero_lt_one)) hh_an,
      analyticTaylorSeries_mul (fun u : ℂ => u ^ n) B (analyticAt_id.pow n) hBa,
      analyticTaylorSeries_pow (fun u : ℂ => u) analyticAt_id, analyticTaylorSeries_id] at hser
    have hcj := congrArg (PowerSeries.coeff j) hser
    simp only [map_sub, PowerSeries.coeff_X_pow_mul', if_neg (Nat.not_le_of_lt hj), sub_eq_zero] at hcj
    rw [hcj, analyticTaylorSeries_coeff, analyticTaylorSeries_coeff]
    -- Compute iteratedDeriv j (fun u => φ (a⁻¹ * u)) 0 = a⁻¹ ^ j * iteratedDeriv j φ 0
    have hfun_eq : hfun = fun u => φ ((a : ℂ)⁻¹ * u) := by ext u; simp [hfun, div_eq_inv_mul]
    rw [hfun_eq]
    have hcomp := iteratedDeriv_comp_const_mul_at_zero φ (hφa 0 (mem_ball_self zero_lt_one)) ((a : ℂ)⁻¹) j
    rw [hcomp, mul_div_assoc]
  refine le_trans (le_of_eq ?_) harea_k
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j + 2 < n := by have := mem_range.mp hj; omega
  rw [hcoeff_eq (j + 2) hjlt, norm_mul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ha_pos, inv_pow, ← div_eq_inv_mul]

private theorem scaled_remainder_bound_local (n N : ℕ) (K a : ℝ) (ha : 0 < a)
    (R : (ℕ → ℂ) → ℂ) (G : ℕ → ℂ)
    (hh : R G = (a : ℂ) ^ n * R (fun j => G j / (a : ℂ) ^ j))
    (hb : ∀ U : ℕ → ℂ, ∑ j ∈ range N, (j + 1 : ℝ) * ‖U (j + 2)‖ ^ 2 ≤ 1 → ‖R U‖ ≤ K)
    (he : ∑ j ∈ range N, (j + 1 : ℝ) * (‖G (j + 2)‖ / a ^ (j + 2)) ^ 2 ≤ 1) :
    ‖R G‖ ≤ K * a ^ n := by
  have he' := hb (fun j => G j / (a : ℂ) ^ j) (by
    simpa only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] using he)
  rw [hh, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, mul_comm K]
  exact mul_le_mul_of_nonneg_left he' (pow_nonneg ha.le _)

private lemma laurent_first_moment_small {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    (p : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree = n) (hc : IsCentered p)
    (φ g : ℂ → ℂ) (hφ0 : φ 0 = 1) (hφa : AnalyticAt ℂ φ 0)
    (hφp : ∀ᶠ t in 𝓝 (0 : ℂ), bivariateEval (homogenizedPolynomial p) t (φ t) = 1)
    (hg0 : g 0 = 1) (hga : AnalyticAt ℂ g 0)
    (hgsq : ∀ᶠ t in 𝓝 (0 : ℂ), g t ^ 2 = exteriorJacobian φ t) :
    ∃ ζ : Fin (n - 1) → ℂ, (∀ i, p.derivative.IsRoot (ζ i)) ∧
      (∑ i, p.eval (ζ i)) = (p.derivative.roots.map p.eval).sum ∧
      iteratedDeriv n g 0 / (n.factorial : ℂ) =
        (1 / (2 * (n : ℝ))) • (∑ i, p.eval (ζ i)) +
          (if n = 5 then laurentRemainder5 else if n = 6 then laurentRemainder6 else laurentRemainder7)
            (fun j => PowerSeries.coeff j (analyticTaylorSeries φ)) := by
  -- Prove jet equations directly from 𝓝 0!
  have hnext : p.nextCoeff = 0 := by rw [nextCoeff_of_natDegree_pos (by omega)]; exact hc
  have hφ1 : deriv φ 0 = 0 := by
    have hd := implicit_root_hasDerivAt (homogenizedPolynomial p) φ 1 0 hφa hφp
      (by rw [hφ0, homogenizedPolynomial_partial_y_origin p hp, hdp]; exact Nat.cast_ne_zero.mpr (by omega))
    rw [hd.deriv, hφ0, homogenizedPolynomial_partial_t_origin p hp, hnext]; simp
  let G := analyticTaylorSeries φ
  let U := analyticTaylorSeries g
  have g0 : PowerSeries.coeff 0 G = 1 := by simpa [G] using hφ0
  have g1 : PowerSeries.coeff 1 G = 0 := by simpa [G, analyticTaylorSeries_coeff, iteratedDeriv_one] using hφ1
  have u0 : PowerSeries.coeff 0 U = 1 := by simpa [U] using hg0
  have hsqrt : ∀ k, PowerSeries.coeff k (U ^ 2) = (1 - (k : ℂ)) * PowerSeries.coeff k G := by
    intro k
    have he := analyticTaylorSeries_congr _ _ hgsq
    rw [analyticTaylorSeries_pow g hga 2] at he
    change PowerSeries.coeff k (analyticTaylorSeries g ^ 2) = _
    rw [he]
    change PowerSeries.coeff k (analyticTaylorSeries (fun t => φ t - t * deriv φ t)) = _
    rw [analyticTaylorSeries_sub φ (fun t => t * deriv φ t) hφa (analyticAt_id.mul hφa.deriv),
      map_sub, analyticTaylorSeries_id_mul_deriv φ hφa]
    dsimp only [G]; ring
  have heq : ∀ k, (∑ j ∈ range (n + 1), p.coeff j *
      (if n - j ≤ k then PowerSeries.coeff (k - (n - j)) (G ^ j) else 0)) =
      PowerSeries.coeff k (1 : PowerSeries ℂ) := by
    classical
    let f (j : ℕ) (t : ℂ) : ℂ := p.coeff j * t ^ (n - j) * φ t ^ j
    have hf (j : ℕ) : AnalyticAt ℂ (f j) 0 := (analyticAt_const.mul (analyticAt_id.pow _)).mul (hφa.pow _)
    have he : (fun t => ∑ j ∈ range (n + 1), f j t) =ᶠ[𝓝 (0 : ℂ)] (fun _ => 1) := by
      filter_upwards [hφp] with t ht
      simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, hdp] at ht
      calc _ = ∑ j ∈ p.support, f j t := by
            symm; apply Finset.sum_subset
            · intro j hj; exact mem_range.mpr (by have := p.le_natDegree_of_mem_supp j hj; omega)
            · intro j _ hj; simp [f, notMem_support_iff.mp hj]
        _ = 1 := ht
    have hseries := analyticTaylorSeries_congr _ _ he
    rw [taylor_finset_sum _ f hf, analyticTaylorSeries_const, map_one] at hseries
    have hj (j : ℕ) : analyticTaylorSeries (f j) =
        PowerSeries.C (p.coeff j) * (PowerSeries.X ^ (n - j) * G ^ j) := by
      change analyticTaylorSeries (fun t => p.coeff j * t ^ (n - j) * φ t ^ j) = _
      rw [analyticTaylorSeries_mul (fun t : ℂ => p.coeff j * t ^ (n - j)) (fun t : ℂ => φ t ^ j)
          (analyticAt_const.mul (analyticAt_id.pow _)) (hφa.pow _),
        analyticTaylorSeries_mul (fun _ : ℂ => p.coeff j) (fun t : ℂ => t ^ (n - j))
          analyticAt_const (analyticAt_id.pow _),
        analyticTaylorSeries_const, analyticTaylorSeries_pow φ hφa,
        analyticTaylorSeries_pow (fun t : ℂ => t) analyticAt_id, analyticTaylorSeries_id, mul_assoc]
    intro k
    have hcoef := congrArg (PowerSeries.coeff k) hseries
    simpa only [map_sum, hj, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] using hcoef
  obtain ⟨ζ, S, hζ, hsum_ms, hs, hmean⟩ := exists_critical_value_first_moment p n (by omega) hp hdp
  refine ⟨ζ, hζ, hsum_ms, ?_⟩
  interval_cases n
  · have hc' : p.coeff 4 = 0 := by simpa [IsCentered, hdp] using hc
    have hh := identity5 p hp hdp hc' G U S g0 g1 u0 hsqrt heq hs
    simp only [Nat.reduceSub, Nat.cast_ofNat] at hmean
    rw [← hmean, laurent_remainder5_of_sqrt G U u0 hsqrt] at hh
    simp only [ite_true]
    rw [← analyticTaylorSeries_coeff, show analyticTaylorSeries g = U from rfl, hh, Complex.real_smul]
    push_cast; ring
  · have hc' : p.coeff 5 = 0 := by simpa [IsCentered, hdp] using hc
    have hh := identity6 p hp hdp hc' G U S g0 g1 u0 hsqrt heq hs
    simp only [Nat.reduceSub, Nat.cast_ofNat] at hmean
    rw [← hmean, laurent_remainder6_of_sqrt G U u0 hsqrt] at hh
    simp only [show (6 : ℕ) ≠ 5 by decide, ite_false, ite_true]
    rw [← analyticTaylorSeries_coeff, show analyticTaylorSeries g = U from rfl, hh, Complex.real_smul]
    push_cast; ring
  · have hc' : p.coeff 6 = 0 := by simpa [IsCentered, hdp] using hc
    have hh := identity7 p hp hdp hc' G U S g0 g1 u0 hsqrt heq hs
    simp only [Nat.reduceSub, Nat.cast_ofNat] at hmean
    rw [← hmean, laurent_remainder7_of_sqrt G U u0 hsqrt] at hh
    simp only [show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, ite_false]
    rw [← analyticTaylorSeries_coeff, show analyticTaylorSeries g = U from rfl, hh, Complex.real_smul]
    push_cast; ring

private lemma remainder_bound_small {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    (U : ℕ → ℂ) (he : ∑ j ∈ range (n - 3), (j + 1 : ℝ) * ‖U (j + 2)‖ ^ 2 ≤ 1) :
    ‖(if n = 5 then laurentRemainder5 else if n = 6 then laurentRemainder6 else laurentRemainder7) U‖ ≤
      (if n = 5 then (9 / 50 : ℝ) else if n = 6 then 27 / 100 else 9 / 25) := by
  interval_cases n
  · simp only [ite_true]
    apply (quintic_laurent_remainder_bound U he).trans
    have hs : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    apply (div_le_iff₀ (by positivity : 0 < 4 * Real.sqrt 2)).mpr
    linarith only [hs]
  · simp only [show (6 : ℕ) ≠ 5 by decide, ite_false, ite_true]
    exact sextic_laurent_remainder_bound U he
  · simp only [show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, ite_false]
    exact septic_laurent_remainder_bound U he

private lemma remainder_homog_small {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    (G : ℕ → ℂ) {a : ℂ} (ha : a ≠ 0) :
    (if n = 5 then laurentRemainder5 else if n = 6 then laurentRemainder6 else laurentRemainder7) G =
      a ^ n * (if n = 5 then laurentRemainder5 else if n = 6 then laurentRemainder6 else laurentRemainder7)
        (fun j => G j / a ^ j) := by
  interval_cases n
  · simp only [ite_true, laurentRemainder5]; field_simp [ha]
  · simp only [show (6 : ℕ) ≠ 5 by decide, ite_false, ite_true, laurentRemainder6]; field_simp [ha]
  · simp only [show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, ite_false, laurentRemainder7]; field_simp [ha]

/-! ### Part 2: Closed-disk Parseval bound `‖h_{2n}(Q)‖ ≤ H_n` from `hU` -/

private lemma parseval_h2n_bound_of_hU {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    (hU : ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → Erdos114.lemniscateLength Q ≤ ENNReal.ofReal
      (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2))
    (Q : ℂ[X]) (hQm : Q.Monic) (hQd : Q.natDegree = n)
    (hQcrit : ∀ x, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    (φ g : ℂ → ℂ) (hφd : DifferentiableOn ℂ φ (ball 0 1)) (hφ0 : φ 0 = 1)
    (hφeq : ∀ u ∈ ball 0 1, u ≠ 0 → u ^ n * Q.eval (φ u / u) = 1)
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 = 1)
    (hgsq : ∀ u ∈ ball 0 1, g u ^ 2 = φ u - u * deriv φ u) :
    ‖iteratedDeriv (2 * n) g 0 / ((2 * n).factorial : ℂ)‖ ≤
      (if n = 5 then (1088 / 1000 : ℝ) else if n = 6 then 1224 / 1000 else 1346 / 1000) := by
  have hφa : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := hφd.analyticOnNhd isOpen_ball
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := hgd.analyticOnNhd isOpen_ball
  have hφ_hom : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial Q) t (φ t) = 1 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; rw [homogenizedPolynomial_eval_zero Q hQm, hφ0, one_pow]
    · rw [homogenizedPolynomial_eval_nonzero Q t (φ t) ht0, hQd]; exact hφeq t ht ht0
  have hinj : InjOn (inverseFromMultiplier φ) {w : ℂ | 1 < ‖w‖} :=
    inverseFromMultiplier_injOn Q hQm (by omega) hQcrit φ hφ0 hφa hφ_hom
  set U : ℝ := 2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2
  -- First prove -Γ(-1/n)/Γ(b)^2 ≤ H_n^2 using beta5/6/7_lo!
  set H : ℝ := if n = 5 then (1088 / 1000 : ℝ) else if n = 6 then 1224 / 1000 else 1346 / 1000
  have hH_pos : 0 < H := by dsimp [H]; interval_cases n <;> norm_num
  have hT_bound : -Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 ≤ H ^ 2 := by
    have hx0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have hx1 : (1 / (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < n)
    have hng' := negative_gamma_ratio_beta (1 / (n : ℝ)) hx0 hx1
    -- Wait: let's match negative_gamma_ratio_beta's exact RHS cleanly!
    dsimp only [H]
    interval_cases n
    · have hb := beta5_lo
      have hrb_pos : 0 < realBetaIntegral (2 / 5) (2 / 5) := by linarith [hb]
      norm_num at hng' ⊢; rw [hng']
      apply (inv_mul_le_iff₀ hrb_pos).mpr; linarith [hb]
    · have hb := beta6_lo
      have hrb_pos : 0 < realBetaIntegral (5 / 12) (5 / 12) := by linarith [hb]
      norm_num at hng' ⊢; rw [hng']
      apply (inv_mul_le_iff₀ hrb_pos).mpr; linarith [hb]
    · have hb := beta7_lo
      have hrb_pos : 0 < realBetaIntegral (3 / 7) (3 / 7) := by linarith [hb]
      norm_num at hng' ⊢; rw [hng']
      apply (inv_mul_le_iff₀ hrb_pos).mpr; linarith [hb]
  have hU_le : U ≤ 2 * Real.pi * (1 + H ^ 2) := by
    dsimp only [U]
    have hmul : 2 * Real.pi * (-Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤
        2 * Real.pi * H ^ 2 := mul_le_mul_of_nonneg_left hT_bound Real.two_pi_pos.le
    rw [show 2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 =
      2 * Real.pi + 2 * Real.pi * (-Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) by ring]
    linarith [hmul]
  -- For each r ∈ (0, 1), apply circle_inverse_speed_lintegral_eq_lemniscateLength to Q_r(z) = r^n * Q(z/r)!
  have hrad : ∀ r : ℝ, 0 < r → r < 1 →
      2 * Real.pi * (1 + ‖iteratedDeriv (2 * n) g 0 / ((2 * n).factorial : ℂ)‖ ^ 2 * r ^ (4 * n)) ≤
        2 * Real.pi * (1 + H ^ 2) := by
    intro r hr0 hr1
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    let Qr : ℂ[X] := affineNormalizedPolynomial Q ((r : ℂ)⁻¹) 0
    have hQrm : Qr.Monic := affineNormalizedPolynomial_monic Q hQm ((r : ℂ)⁻¹) 0 (inv_ne_zero hrC)
    have hQrd : Qr.natDegree = n := (affineNormalizedPolynomial_natDegree Q ((r : ℂ)⁻¹) 0 (inv_ne_zero hrC)).trans hQd
    have hQr_eval : ∀ z : ℂ, Qr.eval z = (r : ℂ) ^ n * Q.eval ((r : ℂ)⁻¹ * z) := by
      intro z; simp [Qr, affineNormalizedPolynomial_eval, hQd]
    have hQr_deriv : ∀ z : ℂ, Qr.derivative.eval z = (r : ℂ) ^ (n - 1) * Q.derivative.eval ((r : ℂ)⁻¹ * z) := by
      intro z
      simp only [Qr, affineNormalizedPolynomial_derivative_eval, hQd, inv_pow, inv_inv, add_zero]
      have : (r : ℂ) ^ n * (r : ℂ)⁻¹ = (r : ℂ) ^ (n - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp [pow_succ, mul_assoc, mul_inv_cancel₀ hrC]
      rw [this]
    -- Evaluate inverse speed sum of Qr at e^{it} using the n distinct roots r * inverseFromMultiplier φ (r⁻¹ * e^{i(t+2πk)/n})!
    have hS_eq : ∀ t : ℝ,
        ((Qr - C (Complex.exp (Complex.I * (t : ℂ)))).roots.map (fun z => (‖Qr.derivative.eval z‖)⁻¹)).sum =
          (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
            ‖g ((r : ℂ) * Complex.exp (-Complex.I * (((t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ)))‖ ^ 2 := by
      intro t
      let w_k (k : ℕ) : ℂ := ((r : ℂ)⁻¹) * Complex.exp (Complex.I * (((t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ))
      let z_k (k : ℕ) : ℂ := (r : ℂ) * inverseFromMultiplier φ (w_k k)
      have hw_norm (k : ℕ) : ‖w_k k‖ = r⁻¹ := by
        dsimp only [w_k]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
          show Complex.I * (((t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ) =
            (((t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hw_gt (k : ℕ) : 1 < ‖w_k k‖ := by rw [hw_norm]; exact (one_lt_inv₀ hr0).mpr hr1
      have hw_pow (k : ℕ) : (w_k k) ^ n = ((r : ℂ) ^ n)⁻¹ * Complex.exp (Complex.I * (t : ℂ)) := by
        dsimp only [w_k]
        rw [mul_pow, inv_pow, ← Complex.exp_nat_mul]
        congr 1
        have harg : (n : ℂ) * (Complex.I * (((t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ)) =
            Complex.I * (t : ℂ) + (k : ℕ) * (2 * Real.pi * Complex.I) := by
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hn0]
        rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
      have hz_root (k : ℕ) : Qr.eval (z_k k) = Complex.exp (Complex.I * (t : ℂ)) := by
        rw [hQr_eval, show (r : ℂ)⁻¹ * z_k k = inverseFromMultiplier φ (w_k k) by dsimp [z_k]; field_simp [hrC],
          inverseFromMultiplier_power Q φ hφ_hom (w_k k) (hw_gt k), hQd, hw_pow]
        field_simp [pow_ne_zero n hrC]
      -- Use Finset.image of z_k on range n to identify the roots multiset!
      have hzk_inj : Set.InjOn z_k (Finset.range n : Set ℕ) := by
        intro j hj k hk heq
        have hjlt : j < n := Finset.mem_range.mp hj
        have hklt : k < n := Finset.mem_range.mp hk
        have hinv : inverseFromMultiplier φ (w_k j) = inverseFromMultiplier φ (w_k k) :=
          mul_left_cancel₀ hrC heq
        have hw_eq : w_k j = w_k k := hinj (hw_gt j) (hw_gt k) hinv
        have hexp : Complex.exp (Complex.I * (((t + 2 * Real.pi * (j : ℝ)) / (n : ℝ) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (((t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ)) :=
          mul_left_cancel₀ (inv_ne_zero hrC) hw_eq
        rw [Complex.exp_eq_exp_iff_exists_int] at hexp
        obtain ⟨m, hm⟩ := hexp
        have hre : (t + 2 * Real.pi * (j : ℝ)) / (n : ℝ) - (t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) = m * (2 * Real.pi) := by
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          have h1 : (((t + 2 * Real.pi * (j : ℝ)) / (n : ℝ) - (t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I =
              ((m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast at hm ⊢; linear_combination hm
          exact Complex.ofReal_injective (mul_right_cancel₀ hI h1)
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hjk : ((j : ℤ) - (k : ℤ) : ℝ) = (m : ℝ) * (n : ℝ) := by
          have : 2 * Real.pi * (((j : ℝ) - (k : ℝ)) / (n : ℝ)) = 2 * Real.pi * (m : ℝ) := by
            linear_combination hre
          have hdiv : ((j : ℝ) - (k : ℝ)) / (n : ℝ) = (m : ℝ) := mul_left_cancel₀ h2pi this
          push_cast; exact (div_eq_iff hnR).mp hdiv
        have hjkZ : (j : ℤ) - (k : ℤ) = m * (n : ℤ) := by exact_mod_cast hjk
        have hj_nonneg : (0 : ℤ) ≤ j := Int.natCast_nonneg j
        have hk_nonneg : (0 : ℤ) ≤ k := Int.natCast_nonneg k
        have hj_lt : (j : ℤ) < n := by exact_mod_cast hjlt
        have hk_lt : (k : ℤ) < n := by exact_mod_cast hklt
        have hm0 : m = 0 := by nlinarith
        subst hm0; omega
      have hroots : (Qr - C (Complex.exp (Complex.I * (t : ℂ)))).roots = ((Finset.range n).image z_k).val := by
        apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
        · intro z hz
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
          simp [Polynomial.IsRoot, hz_root k]
        · rw [natDegree_sub_C, hQrd, Finset.card_image_of_injOn hzk_inj, Finset.card_range]
        · exact fiber_polynomial_ne_zero Qr (by omega) _
      rw [hroots, ← Finset.sum_eq_multiset_sum, Finset.sum_image (fun j hj k hk heq => hzk_inj hj hk heq)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      -- Compute ‖Qr.derivative.eval (z_k k)‖⁻¹ = (1/n) * ‖g (w_k k)⁻¹‖^2
      have hdiff_pow : Q.derivative.eval (inverseFromMultiplier φ (w_k k)) * exteriorJacobian φ (w_k k)⁻¹ =
          (n : ℂ) * (w_k k) ^ (n - 1) := by
        have hcomp := (Q.hasDerivAt (inverseFromMultiplier φ (w_k k))).comp (w_k k)
          (inverseFromMultiplier_hasDerivAt φ hφa (w_k k) (hw_gt k))
        have hev : (fun w => Q.eval (inverseFromMultiplier φ w)) =ᶠ[𝓝 (w_k k)] (fun w : ℂ => w ^ n) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hw_gt k)] with w hw
          simpa only [hQd] using inverseFromMultiplier_power Q φ hφ_hom w hw
        have hd := hcomp.unique (((hasDerivAt_id (w_k k)).pow n).congr_of_eventuallyEq hev)
        simpa only [Function.comp_def, mul_one, id_eq] using hd
      have hQrd_zk : Qr.derivative.eval (z_k k) * exteriorJacobian φ (w_k k)⁻¹ =
          (n : ℂ) * ((r : ℂ) * w_k k) ^ (n - 1) := by
        rw [hQr_deriv, show (r : ℂ)⁻¹ * z_k k = inverseFromMultiplier φ (w_k k) by dsimp [z_k]; field_simp [hrC],
          mul_assoc, hdiff_pow, mul_pow]
        ring
      have hnorm_rw : ‖(r : ℂ) * w_k k‖ = 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hw_norm, mul_inv_cancel₀ hr0.ne']
      have hnorm_prod : ‖Qr.derivative.eval (z_k k)‖ * ‖exteriorJacobian φ (w_k k)⁻¹‖ = (n : ℝ) := by
        have := congrArg norm hQrd_zk
        simpa only [norm_mul, norm_pow, hnorm_rw, one_pow, mul_one, Complex.norm_natCast] using this
      have hwinv : (w_k k)⁻¹ = (r : ℂ) * Complex.exp (-Complex.I * (((t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ)) := by
        dsimp only [w_k]
        rw [mul_inv, inv_inv, ← Complex.exp_neg, neg_mul]
      have hwinv_ball : (w_k k)⁻¹ ∈ ball (0 : ℂ) 1 := by
        simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans (hw_gt k))).mpr (hw_gt k)
      have hg_norm : ‖exteriorJacobian φ (w_k k)⁻¹‖ = ‖g (w_k k)⁻¹‖ ^ 2 := by
        dsimp only [exteriorJacobian]
        rw [← hgsq _ hwinv_ball, norm_pow]
      rw [hg_norm] at hnorm_prod
      have hQr'_pos : 0 < ‖Qr.derivative.eval (z_k k)‖ := by
        by_contra! hle
        have h0 : ‖Qr.derivative.eval (z_k k)‖ = 0 := le_antisymm hle (norm_nonneg _)
        rw [h0, zero_mul] at hnorm_prod
        exact (by positivity : (0 : ℝ) < n).ne hnorm_prod
      have hg_ne : ‖g (w_k k)⁻¹‖ ≠ 0 := by
        intro h0; rw [h0, sq, mul_zero, mul_zero] at hnorm_prod; exact (by positivity : (0 : ℝ) < n).ne hnorm_prod
      rw [← hwinv, one_div, ← hnorm_prod]
      field_simp [hQr'_pos.ne', hg_ne, (by positivity : (0 : ℝ) < n).ne']
    -- Integrate hS_eq over t ∈ (0, 2π) to get 2π * circleAverage (‖g ·‖^2) 0 r ≤ U!
    have hlint := circle_inverse_speed_lintegral_eq_lemniscateLength (by omega : 2 ≤ n) hQrm hQrd
    have hQr_le : Erdos114.lemniscateLength Qr ≤ ENNReal.ofReal U := hU Qr hQrm hQrd
    have hg_cont : Continuous (fun θ : ℝ => ‖g ((r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))‖ ^ 2) := by
      have hmap : MapsTo (fun θ : ℝ => (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) Set.univ (closedBall (0 : ℂ) r) := by
        intro θ _
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
          show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (((hga.continuousOn.mono (closedBall_subset_ball hr1)).comp_continuous
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
        (fun θ => hmap (mem_univ θ))).norm).pow 2
    have hS_int : (∫ t in Ioo (0 : ℝ) (2 * Real.pi),
        ((Qr - C (Complex.exp (Complex.I * (t : ℂ)))).roots.map (fun z => (‖Qr.derivative.eval z‖)⁻¹)).sum) =
        2 * Real.pi * Real.circleAverage (fun z => ‖g z‖ ^ 2) 0 r := by
      have hper : Function.Periodic (fun θ : ℝ => ‖g ((r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))‖ ^ 2) (2 * Real.pi) := by
        intro θ
        have : -Complex.I * (((θ + 2 * Real.pi : ℝ) : ℂ)) = -Complex.I * (θ : ℂ) + -(2 * Real.pi * Complex.I) := by
          push_cast; ring
        dsimp only
        rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
      have hcongr : (∫ t in Ioo (0 : ℝ) (2 * Real.pi),
          ((Qr - C (Complex.exp (Complex.I * (t : ℂ)))).roots.map (fun z => (‖Qr.derivative.eval z‖)⁻¹)).sum) =
          (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
            ∫ t in Ioo (0 : ℝ) (2 * Real.pi),
              ‖g ((r : ℂ) * Complex.exp (-Complex.I * (((t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ)))‖ ^ 2 := by
        rw [setIntegral_congr_fun measurableSet_Ioo (fun t _ => hS_eq t), integral_const_mul]
        congr 1
        rw [integral_finset_sum]
        intro k _
        have hc : Continuous (fun t : ℝ =>
            ‖g ((r : ℂ) * Complex.exp (-Complex.I * (((t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ)))‖ ^ 2) :=
          hg_cont.comp (by fun_prop)
        exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [hcongr]
      -- Combine the n adjacent intervals [(2πk)/n, 2π(k+1)/n] into [0, 2π]!
      have hpiece : ∀ k ∈ Finset.range n,
          (∫ t in Ioo (0 : ℝ) (2 * Real.pi),
            ‖g ((r : ℂ) * Complex.exp (-Complex.I * (((t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ)))‖ ^ 2) =
          (n : ℝ) * ∫ θ in (2 * Real.pi * (k : ℝ) / (n : ℝ))..(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (n : ℝ)),
            ‖g ((r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))‖ ^ 2 := by
        intro k _
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
        have hsub := intervalIntegral.integral_comp_mul_add
          (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (1 / (n : ℝ)))
          (fun θ : ℝ => ‖g ((r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))‖ ^ 2)
          (by positivity : (1 / (n : ℝ)) ≠ 0) (2 * Real.pi * (k : ℝ) / (n : ℝ))
        simp only [one_div, inv_inv, mul_zero, zero_add] at hsub
        have heq1 : (fun x : ℝ => ‖g ((r : ℂ) * Complex.exp (-Complex.I * (((x + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ)))‖ ^ 2) =
            (fun x : ℝ => ‖g ((r : ℂ) * Complex.exp (-Complex.I * ((((n : ℝ)⁻¹ * x + 2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ))))‖ ^ 2) := by
          funext x; congr 3; push_cast; ring
        rw [heq1, hsub]
        congr 2; push_cast; ring
      rw [Finset.sum_congr rfl hpiece, ← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hg_cont.intervalIntegrable _ _)]
      simp only [Nat.cast_zero, mul_zero, zero_div, mul_div_cancel_right₀ _ (by positivity : (n : ℝ) ≠ 0)]
      -- Substitute θ ↦ -θ to match circleMap 0 r θ = r * exp(θ * I)
      have hneg : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g ((r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))‖ ^ 2) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap 0 r θ)‖ ^ 2 := by
        have h1 := intervalIntegral.integral_comp_neg
          (f := fun θ : ℝ => ‖g ((r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))‖ ^ 2) (a := 0) (b := 2 * Real.pi)
        simp only [neg_zero] at h1
        have h2 := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
        have hadd : -(2 * Real.pi) + 2 * Real.pi = 0 := by ring
        have hadd2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
        rw [hadd, hadd2] at h2
        rw [← h2, ← h1]
        apply intervalIntegral.integral_congr
        intro θ _
        congr 2
        simp only [circleMap, zero_add, smul_eq_mul, Complex.ofReal_neg]
        congr 2; ring
      rw [hneg, Real.circleAverage, smul_eq_mul]
      field_simp [Real.two_pi_pos.ne']
    have hS_integrable : IntegrableOn
        (fun t : ℝ => ((Qr - C (Complex.exp (Complex.I * (t : ℂ)))).roots.map (fun z => (‖Qr.derivative.eval z‖)⁻¹)).sum)
        (Set.Ioo (0 : ℝ) (2 * Real.pi)) volume := by
      have hcont : Continuous (fun t : ℝ =>
          (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
            ‖g ((r : ℂ) * Complex.exp (-Complex.I * (((t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ)))‖ ^ 2) :=
        continuous_const.mul (continuous_finsetSum _ fun k _ => hg_cont.comp (by fun_prop))
      exact (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
        (fun t _ => (hS_eq t).symm) measurableSet_Ioo
    have hS_nn : ∀ t : ℝ, 0 ≤ ((Qr - C (Complex.exp (Complex.I * (t : ℂ)))).roots.map
        (fun z => (‖Qr.derivative.eval z‖)⁻¹)).sum :=
      fun t => Multiset.sum_nonneg fun x hx => by rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; positivity
    have hofR : ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖g z‖ ^ 2) 0 r) ≤ ENNReal.ofReal U := by
      rw [← hS_int, ofReal_integral_eq_lintegral_ofReal hS_integrable (Eventually.of_forall hS_nn)]
      exact hlint.le.trans hQr_le
    have hU_nn : 0 ≤ U := by
      by_contra! hneg
      have h0 : ENNReal.ofReal U = 0 := ENNReal.ofReal_eq_zero.mpr hneg.le
      rw [h0, le_zero_iff, ENNReal.ofReal_eq_zero] at hofR
      have hca_ge : 1 ≤ Real.circleAverage (fun z => ‖g z‖ ^ 2) 0 r := by
        have hP := analytic_circle_parseval g r hr0 (hga.mono (closedBall_subset_ball hr1))
        have h0' := hP.summable.le_tsum (0 : ℕ) (fun j _ => by positivity)
        rw [hP.tsum_eq] at h0'
        simpa [hg0] using h0'
      nlinarith [Real.two_pi_pos]
    have hca_le : 2 * Real.pi * Real.circleAverage (fun z => ‖g z‖ ^ 2) 0 r ≤ 2 * Real.pi * (1 + H ^ 2) :=
      ((ENNReal.ofReal_le_ofReal_iff hU_nn).mp hofR).trans hU_le
    have hP := analytic_circle_parseval g r hr0 (hga.mono (closedBall_subset_ball hr1))
    have htwo := hP.summable.sum_le_tsum ({0, 2 * n} : Finset ℕ) (fun j _ => by positivity)
    rw [hP.tsum_eq, Finset.sum_pair (by omega : 0 ≠ 2 * n)] at htwo
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hg0, norm_one,
      one_pow, mul_zero, pow_zero, mul_one, show 2 * (2 * n) = 4 * n by omega] at htwo
    exact (mul_le_mul_of_nonneg_left htwo Real.two_pi_pos.le).trans hca_le
  have hlim : Tendsto (fun r : ℝ =>
      2 * Real.pi * (1 + ‖iteratedDeriv (2 * n) g 0 / ((2 * n).factorial : ℂ)‖ ^ 2 * r ^ (4 * n)))
      (𝓝[<] 1) (𝓝 (2 * Real.pi * (1 + ‖iteratedDeriv (2 * n) g 0 / ((2 * n).factorial : ℂ)‖ ^ 2))) := by
    have hc : Continuous (fun r : ℝ =>
        2 * Real.pi * (1 + ‖iteratedDeriv (2 * n) g 0 / ((2 * n).factorial : ℂ)‖ ^ 2 * r ^ (4 * n))) := by fun_prop
    have ht := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa using ht
  have hfinal := le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) (fun r hr => hrad r hr.1 hr.2))
  have hsq : ‖iteratedDeriv (2 * n) g 0 / ((2 * n).factorial : ℂ)‖ ^ 2 ≤ H ^ 2 := by
    have h1 := (mul_le_mul_iff_right₀ Real.two_pi_pos).mp hfinal
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) hH_pos.le).mp hsq

/-! ### Part 3: Assemble all three clauses of `H1` -/

theorem prove_H1 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro n hn5 hn7
  refine ⟨?_, ?_, ?_⟩
  · -- Clause (a): Circular-arc directional lower bound
    intro p hp hdp hcp hunit δ hδpos hδle x₀ y₀ hx₀ hy₀ hxy hdiam φ g ⟨hφd, hφ0, hφeq, hgd, hg0, hgsq⟩
    obtain ⟨hm_norm, hc_pos, hdisk⟩ := unit_circle_midpoint_disk (p.eval x₀) (p.eval y₀) δ
      (hunit x₀ hx₀) (hunit y₀ hy₀) hδpos hδle hxy
    set c : ℝ := Real.sqrt (1 - δ ^ 2)
    set gr : ℝ := 1 / Real.sqrt (2 * (1 + c))
    set u : ℂ := ((p.eval x₀ + p.eval y₀) / 2) / (c : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_div, hm_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, div_self hc_pos.ne']
    refine ⟨hu_norm, ?_⟩
    -- Rotate p by u⁻¹ via λ^n = u (‖λ‖ = 1) so u becomes 1!
    obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_pow_nat_eq u (by omega : 0 < n)
    have hlam_norm : ‖lam‖ = 1 := by
      have : ‖lam‖ ^ n = 1 := by rw [← norm_pow, hlam, hu_norm]
      have hpos : 0 ≤ ‖lam‖ := norm_nonneg _
      exact le_antisymm ((pow_le_one_iff_of_nonneg hpos (by omega)).mp this.le)
        (by by_contra! h; exact (pow_lt_one₀ hpos h (by omega)).ne this)
    have hlam0 : lam ≠ 0 := norm_ne_zero_iff.mp (by rw [hlam_norm]; exact one_ne_zero)
    let pr : ℂ[X] := affineNormalizedPolynomial p lam 0
    have hprm : pr.Monic := affineNormalizedPolynomial_monic p hp lam 0 hlam0
    have hprd : pr.natDegree = n := (affineNormalizedPolynomial_natDegree p lam 0 hlam0).trans hdp
    have hprc : IsCentered pr := affineNormalizedPolynomial_centered_zero p (by simpa [IsCentered, hdp] using hcp) lam hlam0
    have hpr_eval : ∀ z : ℂ, pr.eval z = u⁻¹ * p.eval (lam * z) := by
      intro z; simp [pr, affineNormalizedPolynomial_eval, hdp, hlam]
    have hpr_crit : ∀ z : ℂ, pr.derivative.IsRoot z → p.derivative.IsRoot (lam * z) := by
      intro z hz; simpa [IsCriticalPoint, add_zero] using (affineNormalizedPolynomial_critical p lam 0 z hlam0).mp hz
    set s : ℝ := gr * δ
    have hc_sq : c ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
    have hc_lt1 : c < 1 := by nlinarith
    have hs_pos : 0 < s := by dsimp [s, gr]; positivity
    have hs_sq : 2 * s ^ 2 = 1 - c := by
      dsimp only [s, gr]
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by linarith)]
      have h1c : 1 + c ≠ 0 := by linarith
      field_simp [h1c]
      nlinarith [hc_sq]
    have hs_lt1 : s < 1 := by nlinarith
    have hpr_arc : ∀ x, pr.derivative.IsRoot x → ‖pr.eval x‖ = 1 ∧ 1 - 2 * s ^ 2 ≤ (pr.eval x).re := by
      intro x hx
      have hx' := hpr_crit x hx
      have h1 : ‖pr.eval x‖ = 1 := by
        rw [hpr_eval, norm_mul, norm_inv, hu_norm, inv_one, one_mul, hunit _ hx']
      refine ⟨h1, ?_⟩
      have hge := (hdisk (p.eval (lam * x)) (hunit _ hx') (hdiam _ x₀ hx' hx₀) (hdiam _ y₀ hx' hy₀)).2
      have hre_eq : (pr.eval x).re = ⟪p.eval (lam * x), u⟫_ℝ := by
        rw [hpr_eval, show u⁻¹ = conj u by
          have : u * conj u = 1 := by simpa [hu_norm] using Complex.mul_conj' u
          exact inv_eq_of_mul_eq_one_right this]
        simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [hre_eq]; linarith [hs_sq]
    -- Build rotated exterior pair (φr, gr) for pr from (φ, g): φr t = φ (lam * t) / lam?
    -- Check: t^n * pr(φ(lam*t)/(lam*t)) = t^n * u⁻¹ * p(φ(lam*t)/t)? No:
    -- (lam * t)^n = u * t^n, so t^n * pr(φ(lam * t) / (lam * t)) = t^n * u⁻¹ * p(lam * φ(lam*t)/(lam*t)) = (lam*t)^n * ... wait:
    -- Let t' = t / lam! Then t'^n = t^n / u, so t^n * u⁻¹ * p(lam * (φ(t/lam) / t)) = (t/lam)^n * p(φ(t/lam) / (t/lam)) = 1!!
    let φr : ℂ → ℂ := fun t => φ (t / lam)
    let grf : ℂ → ℂ := fun t => g (t / lam)
    have hball_div : ∀ t ∈ ball (0 : ℂ) 1, t / lam ∈ ball (0 : ℂ) 1 := fun t ht => by
      rw [mem_ball_zero_iff, norm_div, hlam_norm, div_one]; exact mem_ball_zero_iff.mp ht
    have hφra : AnalyticOnNhd ℂ φr (ball (0 : ℂ) 1) := fun t ht => by
      have hdiv : AnalyticAt ℂ (fun s : ℂ => s / lam) t := AnalyticAt.div analyticAt_id analyticAt_const hlam0
      exact AnalyticAt.comp (f := fun s : ℂ => s / lam) (g := φ) (hφd.analyticOnNhd isOpen_ball _ (hball_div t ht)) hdiv
    have hgra : AnalyticOnNhd ℂ grf (ball (0 : ℂ) 1) := fun t ht => by
      have hdiv : AnalyticAt ℂ (fun s : ℂ => s / lam) t := AnalyticAt.div analyticAt_id analyticAt_const hlam0
      exact AnalyticAt.comp (f := fun s : ℂ => s / lam) (g := g) (hgd.analyticOnNhd isOpen_ball _ (hball_div t ht)) hdiv
    have hφr0 : φr 0 = 1 := by simp [φr, hφ0]
    have hgr0 : grf 0 = 1 := by simp [grf, hg0]
    have hφr_hom : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial pr) t (φr t) = 1 := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; rw [homogenizedPolynomial_eval_zero pr hprm, hφr0, one_pow]
      · rw [homogenizedPolynomial_eval_nonzero pr t (φr t) ht0, hprd, hpr_eval]
        have h1 := hφeq (t / lam) (hball_div t ht) (div_ne_zero ht0 hlam0)
        have harg : lam * (φr t / t) = φ (t / lam) / (t / lam) := by dsimp [φr]; field_simp [ht0, hlam0]
        rw [harg]
        rw [div_pow, hlam] at h1
        calc t ^ n * (u⁻¹ * p.eval (φ (t / lam) / (t / lam)))
            = t ^ n / u * p.eval (φ (t / lam) / (t / lam)) := by ring
          _ = 1 := h1
    have hgr_sq : ∀ t ∈ ball (0 : ℂ) 1, grf t ^ 2 = exteriorJacobian φr t := by
      intro t ht
      have hd : deriv φr t = deriv φ (t / lam) * lam⁻¹ := by
        have h := ((hφd.analyticOnNhd isOpen_ball _ (hball_div t ht)).differentiableAt.hasDerivAt.comp t
          ((hasDerivAt_id' t).div_const lam)).deriv
        simpa only [φr, Function.comp_def, div_eq_mul_inv, one_mul] using h
      dsimp only [grf, exteriorJacobian]
      rw [hgsq (t / lam) (hball_div t ht), hd]
      dsimp only [φr]; field_simp [hlam0]
    have harea := circular_arc_exterior_area_exact hn5 pr hprm hprd hprc hs_pos hs_lt1 hpr_arc
      φr hφr0 hφra hφr_hom (n - 3) (by omega)
    obtain ⟨ζ, hζ, _, hfm⟩ := laurent_first_moment_small hn5 hn7 pr hprm hprd hprc
      φr grf hφr0 (hφra 0 (mem_ball_self zero_lt_one))
      (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hφr_hom)
      hgr0 (hgra 0 (mem_ball_self zero_lt_one))
      (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hgr_sq)
    set a_s : ℝ := s ^ ((n : ℝ)⁻¹)
    have ha_s_pos : 0 < a_s := Real.rpow_pos_of_pos hs_pos _
    have ha_sn : a_s ^ n = s := Real.rpow_inv_natCast_pow hs_pos.le (by omega)
    have hR_le : ‖(if n = 5 then laurentRemainder5 else if n = 6 then laurentRemainder6 else laurentRemainder7)
        (fun j => PowerSeries.coeff j (analyticTaylorSeries φr))‖ ≤
        (if n = 5 then (9 / 50 : ℝ) else if n = 6 then 27 / 100 else 9 / 25) * s := by
      rw [← ha_sn]
      exact scaled_remainder_bound_local n (n - 3) _ a_s ha_s_pos _ _
        (remainder_homog_small hn5 hn7 _ (Complex.ofReal_ne_zero.mpr ha_s_pos.ne'))
        (remainder_bound_small hn5 hn7) harea
    -- Compare iteratedDeriv n grf 0 / n! = u⁻¹ * (iteratedDeriv n g 0 / n!)
    have hderiv_rot : iteratedDeriv n grf 0 / (n.factorial : ℂ) = u⁻¹ * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := by
      have hlam_inv_norm : ‖lam⁻¹‖ ≤ 1 := by rw [norm_inv, hlam_norm, inv_one]
      have hgrf_eq : grf = fun t => g (lam⁻¹ * t) := by ext t; simp [grf, div_eq_inv_mul]
      rw [hgrf_eq, iteratedDeriv_unit_disk_dilation g (hgd.analyticOnNhd isOpen_ball) lam⁻¹ hlam_inv_norm n,
        inv_pow, hlam, mul_div_assoc]
    have hre_inner : (iteratedDeriv n grf 0 / (n.factorial : ℂ)).re =
        ⟪iteratedDeriv n g 0 / (n.factorial : ℂ), u⟫_ℝ := by
      rw [hderiv_rot, show u⁻¹ = conj u by
        have : u * conj u = 1 := by simpa [hu_norm] using Complex.mul_conj' u
        exact inv_eq_of_mul_eq_one_right this]
      simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [← hre_inner, hfm, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    have hsum_ge : ((n - 1 : ℕ) : ℝ) * c ≤ ∑ i : Fin (n - 1), (pr.eval (ζ i)).re := by
      calc ((n - 1 : ℕ) : ℝ) * c = ∑ _i : Fin (n - 1), c := by simp
        _ ≤ ∑ i : Fin (n - 1), (pr.eval (ζ i)).re := Finset.sum_le_sum fun i _ => by
            have := (hpr_arc (ζ i) (hζ i)).2; linarith [hs_sq]
    have htrace_ge : (1 - 1 / (n : ℝ)) / 2 * c ≤ 1 / (2 * (n : ℝ)) * ∑ i : Fin (n - 1), (pr.eval (ζ i)).re := by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac : (1 - 1 / (n : ℝ)) / 2 * c = 1 / (2 * (n : ℝ)) * (((n - 1 : ℕ) : ℝ) * c) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hnR]
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have hrem_ge : -((if n = 5 then (9 / 50 : ℝ) else if n = 6 then 27 / 100 else 9 / 25) * s) ≤
        ((if n = 5 then laurentRemainder5 else if n = 6 then laurentRemainder6 else laurentRemainder7)
          (fun j => PowerSeries.coeff j (analyticTaylorSeries φr))).re := by
      have := Complex.abs_re_le_norm ((if n = 5 then laurentRemainder5 else if n = 6 then laurentRemainder6 else laurentRemainder7)
        (fun j => PowerSeries.coeff j (analyticTaylorSeries φr)))
      linarith [(abs_le.mp this).1, hR_le]
    dsimp only [s] at hrem_ge
    linarith
  · -- Clause (b): Closed-disk Parseval bound
    intro hU Q hQm hQd _ hQcrit φ g ⟨hφd, hφ0, hφeq, hgd, hg0, hgsq⟩
    exact parseval_h2n_bound_of_hU hn5 hn7 hU Q hQm hQd hQcrit φ g hφd hφ0 hφeq hgd hg0 hgsq
  · -- Clause (c): Scaled closed-disk remainder bound
    intro q c₀ r ε hqm hqd hqc hrpos hεpos hqcrit φ g ⟨hφd, hφ0, hφeq, hgd, hg0, hgsq⟩
    have hφa : AnalyticAt ℂ φ 0 := (hφd.analyticOnNhd isOpen_ball) 0 (mem_ball_self hεpos)
    have hga : AnalyticAt ℂ g 0 := (hgd.analyticOnNhd isOpen_ball) 0 (mem_ball_self hεpos)
    have hφ_hom : ∀ᶠ t in 𝓝 (0 : ℂ), bivariateEval (homogenizedPolynomial q) t (φ t) = 1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hεpos)] with t ht
      by_cases ht0 : t = 0
      · subst ht0; rw [homogenizedPolynomial_eval_zero q hqm, hφ0, one_pow]
      · rw [homogenizedPolynomial_eval_nonzero q t (φ t) ht0, hqd]; exact hφeq t ht ht0
    have hgsq_ev : ∀ᶠ t in 𝓝 (0 : ℂ), g t ^ 2 = exteriorJacobian φ t :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hεpos)) hgsq
    obtain ⟨ζ, _, hsum_ms, hfm⟩ := laurent_first_moment_small hn5 hn7 q hqm hqd (by simpa [IsCentered, hqd] using hqc)
      φ g hφ0 hφa hφ_hom hg0 hga hgsq_ev
    rw [hfm, hsum_ms, add_sub_cancel_left]
    -- Translate by -c₀ and scale by a = r^(1/n) so qtilde has all crit vals in closedBall 0 1!
    set a : ℝ := r ^ ((n : ℝ)⁻¹)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hrpos _
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have han : a ^ n = r := Real.rpow_inv_natCast_pow hrpos.le (by omega)
    have hanC : (a : ℂ) ^ n = (r : ℂ) := by exact_mod_cast han
    let qtilde : ℂ[X] := affineNormalizedPolynomial (q - C c₀) (a : ℂ) 0
    have hsubm : (q - C c₀).Monic := hqm.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
    have hsubd : (q - C c₀).natDegree = n := (natDegree_sub_C).trans hqd
    have hsubc : IsCentered (q - C c₀) := by
      unfold IsCentered; rw [hsubd, coeff_sub, coeff_C, if_neg (by omega : n - 1 ≠ 0), sub_zero]; exact hqc
    have hqtildem : qtilde.Monic := affineNormalizedPolynomial_monic _ hsubm (a : ℂ) 0 ha0
    have hqtilded : qtilde.natDegree = n := (affineNormalizedPolynomial_natDegree _ (a : ℂ) 0 ha0).trans hsubd
    have hqtildec : IsCentered qtilde := affineNormalizedPolynomial_centered_zero _ hsubc (a : ℂ) ha0
    have hqtildecrit : ∀ z, IsCriticalPoint qtilde z → ‖qtilde.eval z‖ ≤ 1 := by
      intro z hz
      have hz' : q.derivative.IsRoot ((a : ℂ) * z) := by
        have h := (affineNormalizedPolynomial_critical (q - C c₀) (a : ℂ) 0 z ha0).mp hz
        simpa only [IsCriticalPoint, add_zero, Polynomial.IsRoot, derivative_sub, derivative_C, sub_zero] using h
      have hev : qtilde.eval z = (r : ℂ)⁻¹ * (q.eval ((a : ℂ) * z) - c₀) := by
        simp [qtilde, affineNormalizedPolynomial_eval, hsubd, hanC]
      rw [hev, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
        ← div_eq_inv_mul, div_le_one hrpos]
      exact hqcrit _ hz'
    obtain ⟨gq, hgq0, hgqa, hgqp⟩ := exists_exterior_multiplier_on_unitDisk qtilde hqtildem (by omega) hqtildecrit
    have harea_qtilde := polynomial_exterior_area_bound qtilde hqtildem (by omega) hqtildec hqtildecrit gq hgq0 hgqa hgqp (n - 3)
    -- Compare k(u) = gq(a * u) with φ(u) on 𝓝 0: H_q(u, k u) = 1 + c₀ * u^n!
    let k : ℂ → ℂ := fun u => gq ((a : ℂ) * u)
    have hk0 : k 0 = 1 := by simp [k, hgq0]
    have hka : AnalyticAt ℂ k 0 := by
      have hmul : AnalyticAt ℂ (fun u : ℂ => (a : ℂ) * u) 0 := analyticAt_const.mul analyticAt_id
      exact AnalyticAt.comp (f := fun u : ℂ => (a : ℂ) * u) (g := gq) (hgqa ((a : ℂ) * 0) (by simpa using mem_ball_self zero_lt_one)) hmul
    have hk_hom : ∀ᶠ u in 𝓝 (0 : ℂ), bivariateEval (homogenizedPolynomial q) u (k u) = 1 + c₀ * u ^ n := by
      have ha_nhds : ∀ᶠ u in 𝓝 (0 : ℂ), (a : ℂ) * u ∈ ball (0 : ℂ) 1 :=
        ((continuous_const.mul continuous_id).continuousAt.eventually (isOpen_ball.mem_nhds (by simp : (a : ℂ) * 0 ∈ ball (0 : ℂ) 1)))
      filter_upwards [ha_nhds] with u hu
      by_cases hu0 : u = 0
      · subst hu0; simp [hk0, homogenizedPolynomial_eval_zero q hqm, zero_pow (by omega : n ≠ 0)]
      · have h1 := hgqp ((a : ℂ) * u) hu
        rw [homogenizedPolynomial_eval_nonzero qtilde ((a : ℂ) * u) (gq ((a : ℂ) * u)) (mul_ne_zero ha0 hu0), hqtilded] at h1
        have hev : qtilde.eval (gq ((a : ℂ) * u) / ((a : ℂ) * u)) = (r : ℂ)⁻¹ * (q.eval (k u / u) - c₀) := by
          simp only [qtilde, affineNormalizedPolynomial_eval, hsubd, hanC, eval_sub, eval_C, add_zero, k]
          congr 3; field_simp [ha0, hu0]
        rw [hev, mul_pow, hanC] at h1
        rw [homogenizedPolynomial_eval_nonzero q u (k u) hu0, hqd]
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
        have h2 : u ^ n * (q.eval (k u / u) - c₀) = 1 := by
          have : (r : ℂ) * u ^ n * ((r : ℂ)⁻¹ * (q.eval (k u / u) - c₀)) = u ^ n * (q.eval (k u / u) - c₀) := by
            field_simp [hrC]
          exact this.symm.trans h1
        linear_combination h2
    obtain ⟨D, hDa, hD0, hD⟩ := bivariate_analytic_divided_difference (homogenizedPolynomial q) φ k hφa hka (hφ0.trans hk0.symm)
    rw [hφ0, homogenizedPolynomial_partial_y_origin q hqm, hqd] at hD0
    have hDne : D 0 ≠ 0 := hD0 ▸ Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
    have hφk : (fun u => φ u - k u) =ᶠ[𝓝 (0 : ℂ)] (fun u => u ^ n * (-c₀ / D u)) := by
      filter_upwards [hφ_hom, hk_hom, hDa.continuousAt.eventually_ne hDne] with u h1 h2 hDu
      have hd := hD u; rw [h1, h2] at hd
      rw [← mul_div_assoc, eq_div_iff hDu]
      linear_combination -hd
    have hcj : ∀ j < n, PowerSeries.coeff j (analyticTaylorSeries φ) / (a : ℂ) ^ j =
        PowerSeries.coeff j (analyticTaylorSeries gq) := by
      intro j hj
      have hser := analyticTaylorSeries_congr _ _ hφk
      rw [analyticTaylorSeries_sub φ k hφa hka,
        analyticTaylorSeries_mul (fun u : ℂ => u ^ n) (fun u => -c₀ / D u) (analyticAt_id.pow n) (analyticAt_const.div hDa hDne),
        analyticTaylorSeries_pow (fun u : ℂ => u) analyticAt_id, analyticTaylorSeries_id] at hser
      have h0 := congrArg (PowerSeries.coeff j) hser
      simp only [map_sub, PowerSeries.coeff_X_pow_mul', if_neg (Nat.not_le_of_lt hj), sub_eq_zero] at h0
      rw [h0, analyticTaylorSeries_coeff, analyticTaylorSeries_coeff]
      have hcomp := iteratedDeriv_comp_const_mul_at_zero gq (hgqa 0 (mem_ball_self zero_lt_one)) (a : ℂ) j
      change iteratedDeriv j (fun u => gq ((a : ℂ) * u)) 0 / (j.factorial : ℂ) / (a : ℂ) ^ j = _
      rw [hcomp]; field_simp [pow_ne_zero j ha0]
    have harea_scaled : ∑ j ∈ range (n - 3), (j + 1 : ℝ) *
        (‖PowerSeries.coeff (j + 2) (analyticTaylorSeries φ)‖ / a ^ (j + 2)) ^ 2 ≤ 1 := by
      refine le_trans (le_of_eq ?_) harea_qtilde
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j + 2 < n := by have := mem_range.mp hj; omega
      rw [← hcj (j + 2) hjlt, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
    rw [← han]
    exact scaled_remainder_bound_local n (n - 3) _ a ha_pos _ _
      (remainder_homog_small hn5 hn7 _ ha0) (remainder_bound_small hn5 hn7) harea_scaled

end

end UniversalBounds567

end

end Erdos114H4R2H3ArcH1

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1.H1 :=
  Erdos114H4R2H3ArcH1.prove_H1

