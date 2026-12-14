import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib
noncomputable section
theorem Multiset.esymm_of_card_lt {R : Type*} [CommSemiring R] {s : Multiset R} {n : ℕ}
    (h : Multiset.card s < n) : s.esymm n = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty n h]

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
end EHP
end
section
open Polynomial
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
end EHP
end
section
open Polynomial
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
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
open Polynomial Filter
open scoped Topology
namespace EHP
theorem reverse_eval_zero (p : ℂ[X]) (hp : p.Monic) : p.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hp.leadingCoeff]
theorem reverse_eval_inverse (p : ℂ[X]) (t : ℂ) (ht : t ≠ 0) :
    p.reverse.eval t * t⁻¹ ^ p.natDegree = p.eval t⁻¹ := by
  let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  simpa using p.eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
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
theorem fiber_polynomial_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    p - C w ≠ 0 := by
  apply ne_zero_of_natDegree_gt (n := 0)
  simpa only [natDegree_sub_C] using hn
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
open scoped Topology BigOperators
namespace EHP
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
open Polynomial Complex Set Filter Metric MeasureTheory
open scoped Topology ComplexConjugate ENNReal
namespace EHP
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
theorem sublevel_linear_norm_le (p : ℂ[X]) (hn : 0 < p.natDegree) (T B : ℝ) (hB : 0 ≤ B)
    (G : ℂ →ₗ[ℝ] ℂ) (hboundary : ∀ z, ‖p.eval z‖=T → ‖G z‖ ≤ B)
    (z : ℂ) (hz : ‖p.eval z‖ ≤ T) : ‖G z‖ ≤ B := by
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
    (show T∈Icc _ _ from ⟨by simpa using hz,ht2⟩)
  have hb := hboundary _ he
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])] at hb
  exact (le_mul_of_one_le_left (norm_nonneg _) hs.1).trans hb
theorem centered_exterior_boundary_remainder (g : ℂ → ℂ) (hga : AnalyticAt ℂ g 0)
    (hg0 : g 0=1) (hg1 : deriv g 0=0) :
    ∃ (a : ℂ) (B : ℝ), 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop, ∀ w : ℂ, ‖w‖=R →
      ‖inverseFromMultiplier g w-w-a/w‖ ≤ B/R^2 := by
  obtain ⟨A,hA,hTaylor⟩ := hga.exists_eventuallyEq_sum_add_pow_mul 3
  let a := iteratedDeriv 2 g 0/2
  let B := ‖A 0‖+1
  have hrep : ∀ᶠ t in 𝓝 (0:ℂ), g t=1+a*t^2+t^3*A t ∧ ‖A t‖ ≤ B := by
    filter_upwards [hTaylor,hA.continuousAt.norm.eventually_le_const
      (show ‖A 0‖<B by dsimp [B]; linarith)] with t ht hb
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
theorem corrected_exterior_boundary_norm (a v w : ℂ) (R B : ℝ) (hR : 1 ≤ R)
    (hB : 0 ≤ B) (hw : ‖w‖=R) (he : ‖v-w-a/w‖ ≤ B/R^2) :
    ‖exteriorAreaCorrection (a/(R:ℂ)^2) v‖ ≤ R+(B+‖a‖*(‖a‖+B))/R^2 := by
  have hpos : 0 < R := by linarith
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
theorem polynomial_sublevel_outer_area (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hc : IsCentered p) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, (volume {z : ℂ | ‖p.eval z‖ ≤ R^p.natDegree}).toReal ≤
      Real.pi*(R^2+ε) := by
  have hnext : p.nextCoeff=0 := by rw [nextCoeff_of_natDegree_pos hn]; exact hc
  have hg1 : deriv g 0=0 := by
    rw [(exterior_multiplier_derivative_zero p hp hn g hg0 hga hg).deriv,hnext]; simp
  obtain ⟨a,B,hB,hrest⟩ := centered_exterior_boundary_remainder g
    (hga _ (mem_ball_self zero_lt_one)) hg0 hg1
  let K := B+‖a‖*(‖a‖+B)
  have hK : 0 ≤ K := by dsimp [K]; positivity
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
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdet : LinearMap.det (exteriorAreaCorrection k)=1-U*(R⁻¹)^4 := by
    rw [exteriorAreaCorrection_det]
    simp only [k,U,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0]
    ring
  have hdetpos : 0 < 1-U*(R⁻¹)^4 := by linarith
  have hbd (z : ℂ) (hz : ‖p.eval z‖=R^p.natDegree) : ‖exteriorAreaCorrection k z‖ ≤ C := by
    have hz' : z∈{z : ℂ | ‖p.eval z‖=R^p.natDegree} := hz
    rw [exterior_inverse_level_image p hn _ (inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg)
      (inverseFromMultiplier_power p g hg) R hR] at hz'
    obtain ⟨w,hw,rfl⟩ := hz'
    have hw' : ‖w‖=R := by simpa only [mem_sphere,dist_zero_right] using hw
    exact corrected_exterior_boundary_norm a _ w R B hR.le hB hw' (hre w hw')
  have hsub : {z : ℂ | ‖p.eval z‖ ≤ R^p.natDegree} ⊆ exteriorAreaCorrection k ⁻¹' closedBall 0 C :=
    fun z hz => mem_closedBall_zero_iff.mpr (sublevel_linear_norm_le p hn _ C hC _ hbd z hz)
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
theorem exteriorJacobian_hasDerivAt_zero (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) : HasDerivAt (exteriorJacobian g) 0 0 := by
  convert! hg.differentiableAt.hasDerivAt.sub
    ((hasDerivAt_id (0 : ℂ)).mul hg.deriv.differentiableAt.hasDerivAt) using 1
  simp
end EHP
end
section
open Polynomial
namespace EHP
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
end EHP
end
section
open Finset Polynomial
namespace EHP
def descendingCoeff (P : ℂ[X]) (m j : ℕ) : ℂ :=
  if j ≤ m then P.coeff (m-j) else 0
private theorem descendingCoeff_eq_esymm (P : ℂ[X]) (hp : P.Monic)
    (m : ℕ) (hd : P.natDegree=m) (j : ℕ) :
    descendingCoeff P m j = (-1:ℂ)^j * P.roots.esymm j := by
  by_cases hj : j ≤ m
  · subst m
    rw [descendingCoeff,if_pos hj,
      Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P) (Nat.sub_le _ _),
      Nat.sub_sub_self hj,hp.leadingCoeff,one_mul]
  · have hcard := (IsAlgClosed.splits P).natDegree_eq_card_roots
    rw [descendingCoeff,if_neg hj,Multiset.esymm_of_card_lt (by omega : P.roots.card < j),mul_zero]
theorem signed_root_power_sum (P : ℂ[X]) (hp : P.Monic) (m : ℕ) (hd : P.natDegree=m)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots) (k : ℕ) (hk : 0 < k) :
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
  simp only [lt_irrefl,false_and,ite_false,add_zero,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  apply sum_congr rfl
  intro j hj
  have hpos : 0 < j+1 := by omega
  have hlt : j+1 < k := by have := mem_range.mp hj; omega
  simp only [hpos,hlt,and_self,ite_true,descendingCoeff_eq_esymm P hp m hd]
def criticalNewtonCoeff (p : ℂ[X]) (n k : ℕ) : ℂ :=
  ((n-k:ℕ):ℂ)/(n:ℂ)*p.coeff (n-k)
theorem descendingCoeff_monic_derivative (p : ℂ[X]) (n : ℕ) (hn : 0 < n)
    (hd : p.natDegree=n) (k : ℕ) :
    descendingCoeff (monicIteratedDerivative p 1) (n-1) k = criticalNewtonCoeff p n k := by
  by_cases hk : k ≤ n-1
  · simp only [descendingCoeff,if_pos hk,criticalNewtonCoeff,monicIteratedDerivative,hd,
      Nat.descFactorial_one,Function.iterate_one,coeff_C_mul,coeff_derivative,
      ←Nat.cast_succ,show (n-1-k).succ=n-k by omega,show n-1-k+1=n-k by omega,div_eq_mul_inv]
    ring
  · simp [descendingCoeff,hk,criticalNewtonCoeff,Nat.sub_eq_zero_of_le (by omega : n ≤ k)]
end EHP
end
section
open Finset Complex
namespace EHP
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
end EHP
end
section
open Polynomial Complex Finset Metric Set
namespace EHP
theorem eval_sub_constant_at_critical_point (F : ℂ[X]) (n : ℕ) (hn : 0 < n)
    (hdeg : F.natDegree ≤ n) (z : ℂ) (hz : F.derivative.eval z=0) :
    F.eval z-F.coeff 0 =
      ∑ j∈range (n-1), (1-((j+1:ℕ):ℂ)/(n:ℂ))*F.coeff (j+1)*z^(j+1) := by
  let P := F-C (F.coeff 0)-C (n:ℂ)⁻¹*X*F.derivative
  have hPn : P.natDegree ≤ n := by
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
end EHP
end
section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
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
end EHP
end
section
open Finset Polynomial Complex Metric
namespace EHP
def reducedCriticalCoeff (F : ℂ[X]) (n j : ℕ) : ℂ :=
  (1-(j:ℂ)/(n:ℂ))*F.coeff j
theorem critical_value_as_reduced_sum (F : ℂ[X]) {n : ℕ} (hn : 0 < n) (hd : F.natDegree=n)
    (ζ : ℂ) (hζ : IsCriticalPoint F ζ) :
    F.eval ζ-F.coeff 0 = ∑ j∈Ico 1 n, reducedCriticalCoeff F n j * ζ^j := by
  rw [sum_Ico_eq_sum_range]
  simpa only [reducedCriticalCoeff,Nat.add_comm 1] using
    eval_sub_constant_at_critical_point F n hn hd.le ζ hζ
end EHP
end
section
open Polynomial Complex Filter Metric Set Finset
open scoped Topology BigOperators
namespace EHP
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
theorem exterior_inverse_jet_equations (p : ℂ[X]) (n : ℕ) (hp : p.Monic)
    (hd : p.natDegree=n) (hn : 0 < n) (hc : IsCentered p)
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
theorem exists_critical_value_first_moment (p : ℂ[X]) (n : ℕ) (hn : 2 ≤ n)
    (hp : p.Monic) (hd : p.natDegree=n) :
    ∃ (ζ : Fin (n-1) → ℂ) (S : ℕ → ℂ), (∀ i, IsCriticalPoint p (ζ i)) ∧
      (∀ k, 0 < k → S k= -(k:ℂ)*criticalNewtonCoeff p n k -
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
  refine ⟨ζ,S,hcrit,?_,?_⟩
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
end EHP
end
section
open Polynomial Finset
namespace EHP.Certificates.ExteriorTrace
def remainder8 (h : ℕ → ℂ) : ℂ :=
  (h 2)*(h 6) + (h 3)*(h 5) + (h 4)^2/2 - (h 2)^2*(h 4) - (h 2)*(h 3)^2 + (h 2)^4/4
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem identity8 (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : p.coeff 7=0) (G U : PowerSeries ℂ) (S : ℕ → ℂ)
    (g0 : PowerSeries.coeff 0 G=1) (g1 : PowerSeries.coeff 1 G=0)
    (u0 : PowerSeries.coeff 0 U=1)
    (hsqrt : ∀ k, PowerSeries.coeff k (U^2)=(1-(k:ℂ))*PowerSeries.coeff k G)
    (he : ∀ k, (∑ j∈range (8+1), p.coeff j *
      (if 8-j ≤ k then PowerSeries.coeff (k-(8-j)) (G^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ))
    (hs : ∀ k, 0 < k → S k= -(k:ℂ)*criticalNewtonCoeff p 8 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 8 (j+1)*S (k-(j+1))) :
    PowerSeries.coeff 8 U =
      (7*p.coeff 0 + ∑ j∈Ico 1 8, reducedCriticalCoeff p 8 j*S j)/16 +
        remainder8 (fun j => PowerSeries.coeff j U) := by
  let g (j : ℕ) := PowerSeries.coeff j G
  let h (j : ℕ) := PowerSeries.coeff j U
  have htop : p.coeff 8=1 := hd ▸ hp.coeff_natDegree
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
  have q2_8 : PowerSeries.coeff 8 (G^2) = 2*(g 8) + 2*(g 2)*(g 6) + 2*(g 3)*(g 5) + (g 4)^2 := by
    rw [pw 1 8]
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
  have q3_8 : PowerSeries.coeff 8 (G^3) = 3*(g 8) + 6*(g 2)*(g 6) + 6*(g 3)*(g 5) + 3*(g 4)^2 + 3*(g 2)^2*(g 4) + 3*(g 2)*(g 3)^2 := by
    rw [pw 2 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5,q2_6,q2_7,q2_8]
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
  have q4_8 : PowerSeries.coeff 8 (G^4) = 4*(g 8) + 12*(g 2)*(g 6) + 12*(g 3)*(g 5) + 6*(g 4)^2 + 12*(g 2)^2*(g 4) + 12*(g 2)*(g 3)^2 + (g 2)^4 := by
    rw [pw 3 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5,q3_6,q3_7,q3_8]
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
  have q5_8 : PowerSeries.coeff 8 (G^5) = 5*(g 8) + 20*(g 2)*(g 6) + 20*(g 3)*(g 5) + 10*(g 4)^2 + 30*(g 2)^2*(g 4) + 30*(g 2)*(g 3)^2 + 5*(g 2)^4 := by
    rw [pw 4 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5,q4_6,q4_7,q4_8]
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
  have q6_8 : PowerSeries.coeff 8 (G^6) = 6*(g 8) + 30*(g 2)*(g 6) + 30*(g 3)*(g 5) + 15*(g 4)^2 + 60*(g 2)^2*(g 4) + 60*(g 2)*(g 3)^2 + 15*(g 2)^4 := by
    rw [pw 5 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5,q5_6,q5_7,q5_8]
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
  have q7_8 : PowerSeries.coeff 8 (G^7) = 7*(g 8) + 42*(g 2)*(g 6) + 42*(g 3)*(g 5) + 21*(g 4)^2 + 105*(g 2)^2*(g 4) + 105*(g 2)*(g 3)^2 + 35*(g 2)^4 := by
    rw [pw 6 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4,q6_5,q6_6,q6_7,q6_8]
    <;> dsimp only [g]
    <;> ring
  have q8_0 : PowerSeries.coeff 0 (G^8) = 1 := by
    rw [pw 7 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0]
    <;> dsimp only [g]
    <;> ring
  have q8_1 : PowerSeries.coeff 1 (G^8) = 0 := by
    rw [pw 7 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1]
    <;> dsimp only [g]
    <;> ring
  have q8_2 : PowerSeries.coeff 2 (G^8) = 8*(g 2) := by
    rw [pw 7 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2]
    <;> dsimp only [g]
    <;> ring
  have q8_3 : PowerSeries.coeff 3 (G^8) = 8*(g 3) := by
    rw [pw 7 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3]
    <;> dsimp only [g]
    <;> ring
  have q8_4 : PowerSeries.coeff 4 (G^8) = 8*(g 4) + 28*(g 2)^2 := by
    rw [pw 7 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4]
    <;> dsimp only [g]
    <;> ring
  have q8_5 : PowerSeries.coeff 5 (G^8) = 8*(g 5) + 56*(g 2)*(g 3) := by
    rw [pw 7 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4,q7_5]
    <;> dsimp only [g]
    <;> ring
  have q8_6 : PowerSeries.coeff 6 (G^8) = 8*(g 6) + 56*(g 2)*(g 4) + 28*(g 3)^2 + 56*(g 2)^3 := by
    rw [pw 7 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4,q7_5,q7_6]
    <;> dsimp only [g]
    <;> ring
  have q8_7 : PowerSeries.coeff 7 (G^8) = 8*(g 7) + 56*(g 2)*(g 5) + 56*(g 3)*(g 4) + 168*(g 2)^2*(g 3) := by
    rw [pw 7 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4,q7_5,q7_6,q7_7]
    <;> dsimp only [g]
    <;> ring
  have q8_8 : PowerSeries.coeff 8 (G^8) = 8*(g 8) + 56*(g 2)*(g 6) + 56*(g 3)*(g 5) + 28*(g 4)^2 + 168*(g 2)^2*(g 4) + 168*(g 2)*(g 3)^2 + 70*(g 2)^4 := by
    rw [pw 7 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4,q7_5,q7_6,q7_7,q7_8]
    <;> dsimp only [g]
    <;> ring
  have p2 : p.coeff 6 = -8*(g 2) := by
    have eqn := he 2
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_2,q6_0] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p3 : p.coeff 5 = -8*(g 3) := by
    have eqn := he 3
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_3,q6_1,q5_0,p2] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p4 : p.coeff 4 = -8*(g 4) + 20*(g 2)^2 := by
    have eqn := he 4
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_4,q6_2,q5_1,q4_0,p2,p3] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p5 : p.coeff 3 = -8*(g 5) + 32*(g 2)*(g 3) := by
    have eqn := he 5
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_5,q6_3,q5_2,q4_1,q3_0,p2,p3,p4] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p6 : p.coeff 2 = -8*(g 6) + 24*(g 2)*(g 4) + 12*(g 3)^2 - 16*(g 2)^3 := by
    have eqn := he 6
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_6,q6_4,q5_3,q4_2,q3_1,q2_0,p2,p3,p4,p5] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p7 : p.coeff 1 = -8*(g 7) + 16*(g 2)*(g 5) + 16*(g 3)*(g 4) - 24*(g 2)^2*(g 3) := by
    have eqn := he 7
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_7,q6_5,q5_4,q4_3,q3_2,q2_1,p2,p3,p4,p5,p6] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p8 : p.coeff 0 = -8*(g 8) + 8*(g 2)*(g 6) + 8*(g 3)*(g 5) + 4*(g 4)^2 - 8*(g 2)^2*(g 4) - 8*(g 2)*(g 3)^2 + 2*(g 2)^4 := by
    have eqn := he 8
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_8,q6_6,q5_5,q4_4,q3_3,q2_2,p2,p3,p4,p5,p6,p7] at eqn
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
  have gh8 : g 8 = -2*(h 8)/7 - 2*(h 2)*(h 6)/7 - 2*(h 3)*(h 5)/7 - (h 4)^2/7 := by
    have eqn := hsqrt 8
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/7
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  have s5 := hs 5 (by decide)
  have s6 := hs 6 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6
  norm_num [reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,hc,remainder8]
  simp only [s6,s5,s4,s3,s2,s1]
  simp only [p2,p3,p4,p5,p6,p7,p8]
  simp only [gh2,gh3,gh4,gh5,gh6,gh7,gh8]
  dsimp only [h]
  ring
def laurentRemainder8 (g : ℕ → ℂ) : ℂ :=
  5*(g 2)*(g 6)/4 + 2*(g 3)*(g 5) + 9*(g 4)^2/8 + 15*(g 2)^2*(g 4)/16 + 5*(g 2)*(g 3)^2/4 + 11*(g 2)^4/128
theorem laurent_remainder8_of_sqrt (G U : PowerSeries ℂ)
    (u0 : PowerSeries.coeff 0 U=1)
    (hsqrt : ∀ k, PowerSeries.coeff k (U^2)=(1-(k:ℂ))*PowerSeries.coeff k G) :
    remainder8 (fun j => PowerSeries.coeff j U) =
      laurentRemainder8 (fun j => PowerSeries.coeff j G) := by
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
  have h6 : PowerSeries.coeff 6 U=-5*(g 6)/2 - 3*(g 2)*(g 4)/4 - (g 3)^2/2 - (g 2)^3/16 := by
    have eqn := hsqrt 6
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1,h2,h3,h4,h5] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  simp only [remainder8,laurentRemainder8,h2,h3,h4,h5,h6]
  dsimp only [g]
  ring
end EHP.Certificates.ExteriorTrace
end
section
open Complex Real MeasureTheory Set Filter
namespace EHP
theorem polar_symm_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r,θ)=circleMap 0 r θ := by
  apply Complex.ext <;> simp [Complex.polarCoord_symm_apply,circleMap_zero_re,circleMap_zero_im,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
theorem integrable_polar_transform (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f) :
    IntegrableOn (fun x : ℝ × ℝ => x.1*f (Complex.polarCoord.symm x))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hpolar : Measurable (fun x : ℝ × ℝ => Complex.polarCoord.symm x) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  refine ⟨(measurable_fst.mul (hm.comp hpolar)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he := Complex.lintegral_comp_polarCoord_symm (fun z => ENNReal.ofReal ‖f z‖)
  have hnorm :
      (∫⁻ x : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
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
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using ht
  have hprod := setIntegral_prod _ ht'
  simp only [← Measure.volume_eq_prod] at hprod
  rw [hprod]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change (∫ θ in Ioo (-Real.pi) Real.pi, r*f (Complex.polarCoord.symm (r,θ))) = _
  rw [integral_const_mul,integral_polar_angle_eq_circleAverage]
  ring
end EHP
end
section
open Complex Real MeasureTheory Set Filter Metric
namespace EHP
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
open MeasureTheory Set
open scoped Topology ENNReal
namespace EHP
theorem complex_real_derivative_det (d : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det = ‖d‖^2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]
end EHP
end
section
open Complex Real Metric Set Finset Filter MeasureTheory
open scoped Topology BigOperators
namespace EHP
theorem circleAverage_reciprocal (f : ℂ → ℝ) (r : ℝ) :
    circleAverage (fun z : ℂ => f z⁻¹) 0 r = circleAverage f 0 r⁻¹ := by
  conv_lhs => rw [circleAverage_eq_circleAverage_zero_one]
  conv_rhs => rw [circleAverage_eq_circleAverage_zero_one]
  simp only [add_zero,mul_inv_rev,Complex.ofReal_inv]
  simpa only [mul_comm] using
    (circleAverage_zero_one_congr_inv (f:=fun z : ℂ => f ((r:ℂ)⁻¹*z)))
theorem exteriorJacobian_taylor_coeff (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    PowerSeries.coeff k (analyticTaylorSeries (exteriorJacobian g)) =
      (1-(k:ℂ))*PowerSeries.coeff k (analyticTaylorSeries g) := by
  change PowerSeries.coeff k (analyticTaylorSeries (fun t => g t-t*deriv g t))=_
  rw [analyticTaylorSeries_sub g (fun t => t*deriv g t) hg (analyticAt_id.mul hg.deriv),
    map_sub,analyticTaylorSeries_id_mul_deriv g hg]
  ring
theorem exterior_area_circle_lower (g : ℂ → ℂ) (hg0 : g 0=1)
    (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1)) (r : ℝ) (hr : 1 < r) (N : ℕ) :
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
theorem integral_exterior_area_mode (j : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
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
end EHP
end
section
open Complex Real Metric Set Finset Filter MeasureTheory
open scoped Topology BigOperators
namespace EHP
private theorem integral_exterior_modes_sum (c : ℕ → ℝ) (N : ℕ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) :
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
theorem exterior_annular_area_lower (g : ℂ → ℂ) (hg0 : g 0=1)
    (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hinj : InjOn (inverseFromMultiplier g) {w : ℂ | 1<‖w‖})
    (N : ℕ) (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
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
  have hx' : 1 < x := ha.trans_le hx.1
  have hav' : circleAverage F 0 x=circleAverage f 0 x := by
    apply circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z‖=x := by simpa only [mem_sphere,dist_zero_right,abs_of_pos (zero_lt_one.trans hx')] using hz
    exact hFeq (by change ‖z‖∈Icc a b; rwa [hz'])
  rw [hav']
  have hmode := exterior_area_circle_lower g hg0 hg x hx' N
  change 1+∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2)) ≤ circleAverage f 0 x at hmode
  have hmul := mul_le_mul_of_nonneg_left hmode
    (show 0 ≤ 2*Real.pi*x by positivity)
  linarith only [hmul]
end EHP
end
section
open Complex Polynomial Real Metric Set Finset Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace EHP
theorem polynomial_exterior_area_bound (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hc : IsCentered p) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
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
  have hpos (a : ℝ) (ha : 1 < a) : T a⁻¹ ≤ a^2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hlim := ((hTc.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))).const_add (a^2+ε)
    rw [hT0,add_zero] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [polynomial_sublevel_outer_area p hp hn hc hcv g hg0 hg hgp ε hε,
      eventually_ge_atTop a] with R hvol haR
    let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a R
    let V := {z : ℂ | ‖p.eval z‖ ≤ R^p.natDegree}
    have hcompact : IsCompact V := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
      (isCompact_closedBall (0:ℂ) (R^p.natDegree)) |>.of_isClosed_subset
      (isClosed_le p.continuous.norm continuous_const)
      (fun z hz => mem_closedBall_zero_iff.mpr hz)
    have hsub : inverseFromMultiplier g '' S ⊆ V := by
      rintro _ ⟨z,hz,rfl⟩
      change ‖p.eval (inverseFromMultiplier g z)‖ ≤ R^p.natDegree
      rw [inverseFromMultiplier_power p g hgp z (ha.trans hz.1),norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hz.2.le _
    have h := (exterior_annular_area_lower g hg0 hg hinj N a R ha haR).trans
      ((ENNReal.toReal_mono hcompact.measure_lt_top.ne (measure_mono (μ:=volume) hsub)).trans hvol)
    have hsum : (∑ j∈range N, c j*(a⁻¹^(2*(j+1))-R⁻¹^(2*(j+1)))) = T a⁻¹-T R⁻¹ := by
      simp only [T,mul_sub,Finset.sum_sub_distrib]
    change Real.pi*(R^2-a^2+∑ j∈range N, c j*(a⁻¹^(2*(j+1))-R⁻¹^(2*(j+1)))) ≤ _ at h
    rw [hsum] at h
    have h' := (mul_le_mul_iff_right₀ Real.pi_pos).mp h
    change T a⁻¹ ≤ a^2+ε+T R⁻¹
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
end EHP
end
section
open Complex Polynomial Metric Set Finset
open scoped Topology InnerProductSpace BigOperators
namespace EHP
open Certificates.ExteriorTrace
private theorem octic_remainder_majorant (t y z u v : ℝ) (ht : 0 ≤ t)
    (he : t^2+2*y^2+3*z^2+4*u^2+5*v^2 ≤ 1) :
    5*t*v/4+2*y*u+9*z^2/8+15*t^2*z/16+5*t*y^2/4+11*t^4/128 ≤ 53/100 := by
  have ht1 : t ≤ 1 := by
    nlinarith only [he,sq_nonneg y,sq_nonneg z,sq_nonneg u,sq_nonneg v,sq_nonneg (t-1)]
  let m : ℝ := 3/8+5*t/12
  let k : ℝ := 8/3-80*t/57
  have hm : 0 < m := by dsimp [m]; linarith only [ht]
  have hp := mul_nonneg ht (sub_nonneg.mpr ht1)
  have hd : 0 ≤ 8*m^2-5*m*t-1 := by dsimp [m]; nlinarith only [hp,ht1]
  have hk : 0 ≤ m*k-1 := by dsimp [m,k]; nlinarith only [hp]
  have hyu : 2*y*u+5*t*y^2/4 ≤ 2*m*y^2+4*m*u^2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 4*m by positivity)).mp
    nlinarith only [sq_nonneg (4*m*u-y),mul_nonneg hd (sq_nonneg y)]
  have htv : 5*t*v/4 ≤ 5*m*v^2+5*t^2*k/64 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 64*m by positivity)).mp
    nlinarith only [sq_nonneg (8*m*v-t),mul_nonneg (sq_nonneg t) hk]
  have hz : 9*z^2/8+15*t^2*z/16 ≤ 3*m*z^2+45*t^3/256 := by
    dsimp only [m]
    nlinarith only [mul_nonneg ht (sq_nonneg (z-3*t/8))]
  have hsum := mul_le_mul_of_nonneg_left he hm.le
  have hmajor : 5*t*v/4+2*y*u+9*z^2/8+15*t^2*z/16+5*t*y^2/4+11*t^4/128 ≤
      m*(1-t^2)+5*t^2*k/64+45*t^3/256+11*t^4/128 := by
    linarith only [hyu,htv,hz,hsum]
  have hquart := mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht1)
  have hpoly : m*(1-t^2)+5*t^2*k/64+45*t^3/256+11*t^4/128 ≤
      3/8+5*t/12-t^2/6-t^3/4 := by
    dsimp only [m,k]
    nlinarith only [hquart,pow_nonneg ht 3]
  have hmax := mul_nonneg (sq_nonneg (t-5/9)) (show 0 ≤ t/4+4/9 by positivity)
  exact hmajor.trans (hpoly.trans (by nlinarith only [hmax]))
theorem octic_laurent_remainder_bound (g : ℕ → ℂ)
    (he : ∑ j∈range 5, (j+1:ℝ)*‖g (j+2)‖^2 ≤ 1) :
    ‖laurentRemainder8 g‖ ≤ 53/100 := by
  have hadd {a b : ℂ} {A : ℝ} (ha : ‖a‖ ≤ A) : ‖a+b‖ ≤ A+‖b‖ :=
    (norm_add_le _ _).trans (add_le_add ha le_rfl)
  have h : ‖laurentRemainder8 g‖ ≤ ‖5*g 2*g 6/4‖+‖2*g 3*g 5‖+‖9*(g 4)^2/8‖+
      ‖15*(g 2)^2*g 4/16‖+‖5*g 2*(g 3)^2/4‖+‖11*(g 2)^4/128‖ :=
    hadd (hadd (hadd (hadd (norm_add_le _ _))))
  have e : ‖g 2‖^2+2*‖g 3‖^2+3*‖g 4‖^2+4*‖g 5‖^2+5*‖g 6‖^2 ≤ 1 := by
    norm_num [sum_range_succ] at he
    linarith only [he]
  apply h.trans
  simpa [norm_mul,norm_div,norm_pow] using
    octic_remainder_majorant ‖g 2‖ ‖g 3‖ ‖g 4‖ ‖g 5‖ ‖g 6‖ (norm_nonneg _) e
theorem octic_normalized_exterior_projection (q : ℂ[X]) (hq : q.Monic)
    (hd : q.natDegree=8) (hc : IsCentered q) (u : ℂ) (hu : ‖u‖=1)
    (hcv : ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖ ≤ 1)
    (hproj : ∀ ζ, IsCriticalPoint q ζ → 0≤⟪q.eval ζ,u⟫_ℝ)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial q) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    -(53/100) ≤ ⟪iteratedDeriv 8 H 0/((8:ℕ).factorial:ℂ),u⟫_ℝ := by
  obtain ⟨g0,g1,u0,hsqrt,he⟩ := exterior_inverse_jet_equations q 8 hq hd (by decide)
    hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨ζ,S,hζ,hs,hmean⟩ := exists_critical_value_first_moment q 8 (by decide) hq hd
  have hc7 : q.coeff 7=0 := by simpa [IsCentered,hd] using hc
  have hh := identity8 q hq hd hc7 _ _ S g0 g1 u0 hsqrt he hs
  simp only [Nat.reduceSub,Nat.cast_ofNat] at hmean
  rw [←hmean,laurent_remainder8_of_sqrt _ _ u0 hsqrt] at hh
  let r := laurentRemainder8 (fun j => PowerSeries.coeff j (analyticTaylorSeries g))
  have hr : ‖r‖ ≤ 53/100 := octic_laurent_remainder_bound _
    (polynomial_exterior_area_bound q hq (by omega) hc hcv g hg0 hga hg 5)
  have hcoef : iteratedDeriv 8 H 0/((8:ℕ).factorial:ℂ) =
       (1/16:ℝ) • (∑ i, q.eval (ζ i)) + r := by
    rw [←analyticTaylorSeries_coeff,hh,Complex.real_smul]
    dsimp only [r]; push_cast; ring
  have hm : 0 ≤ ∑ i, ⟪q.eval (ζ i),u⟫_ℝ := sum_nonneg (fun i _ => hproj (ζ i) (hζ i))
  have hn := abs_real_inner_le_norm r u
  rw [hu,mul_one] at hn
  rw [hcoef,inner_add_left,real_inner_smul_left,sum_inner]
  linarith only [hr,(abs_le.mp hn).1,hm]
end EHP
end

open Polynomial Metric Set Filter MeasureTheory in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro q hq hd hc u hu hcv hp g H hg0 hga hg hH0 hHa hH
  have hg' (t : ℂ) (ht : t ∈ ball 0 1) : EHP.bivariateEval (EHP.homogenizedPolynomial q) t (g t) = 1 := by
    rw [EHP.homogenizedPolynomial_eval]; exact hg t ht
  exact EHP.octic_normalized_exterior_projection q hq hd (by simpa [EHP.IsCentered,hd] using hc)
    u hu hcv hp g H hg0 hga hg' hH0 hHa hH
