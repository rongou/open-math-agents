import OMAStatements.S_mo_501693
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic.FinCases
open Filter Set
open scoped Topology

namespace CovarianceAnswer

/-- Upper half of the finite-grid proof of uniform convergence of distribution functions. -/
private theorem upper_grid (F : ℝ → ℝ) (G : ℕ → ℝ → ℝ)
    (hm : Monotone F) (hG : ∀ n, Monotone (G n))
    (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ n t, G n t ≤ 1)
    (hr : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ t, F t = y)
    (hc : ∀ t, Tendsto (fun n => G n t) atTop (𝓝 (F t)))
    {e : ℝ} (he : 0 < e) : ∀ᶠ n in atTop, ∀ t, G n t - F t < e := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / e)
  have hK0 : 0 < (K : ℝ) := lt_trans (by positivity : 0 < 2 / e) hK
  have hmesh : 1 / (K : ℝ) < e / 2 := by
    have h := (div_lt_iff₀ he).mp hK
    apply (div_lt_iff₀ hK0).2
    linarith
  have hcuts (i : Fin K) (hi : 0 < (i : ℕ)) : ∃ t, F t = (i : ℕ) / (K : ℝ) := by
    apply hr
    exact ⟨div_pos (by exact_mod_cast hi) hK0, (div_lt_one hK0).mpr (by exact_mod_cast i.isLt)⟩
  let cut (i : Fin K) : ℝ := if hi : 0 < (i : ℕ) then (hcuts i hi).choose else 0
  have hall : ∀ᶠ n in atTop, ∀ i : Fin K, G n (cut i) < F (cut i) + e / 2 := by
    rw [Filter.eventually_all]
    intro i
    exact (hc _).eventually_lt_const (by linarith)
  filter_upwards [hall] with n hn
  intro t
  let j := ⌊F t * K⌋₊ + 1
  have hjpos : 0 < j := Nat.succ_pos _
  have hlow : F t * K < (j : ℝ) := by simpa [j] using Nat.lt_floor_add_one (F t * K)
  have hhigh : (j : ℝ) ≤ F t * K + 1 := by
    dsimp [j]
    push_cast
    linarith [Nat.floor_le (mul_nonneg (h0 t) hK0.le)]
  have hlo' := (lt_div_iff₀ hK0).2 hlow
  have hhi' : (j : ℝ) / K ≤ F t + 1 / K := by
    apply (div_le_iff₀ hK0).2
    rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt hK0)]
  by_cases hj : j < K
  · let i : Fin K := ⟨j, hj⟩
    have hci : F (cut i) = (j : ℝ) / K := by
      simpa [cut, i, hjpos] using (hcuts i hjpos).choose_spec
    have ht : t < cut i := hm.reflect_lt (hci ▸ hlo')
    have h := hn i
    rw [hci] at h
    linarith [(hG n) ht.le]
  · have h' : (K : ℝ) ≤ j := by exact_mod_cast (Nat.le_of_not_gt hj)
    have onele : (1 : ℝ) ≤ (j : ℝ) / K := (one_le_div hK0).2 h'
    linarith [h1 n t]

theorem uniform_grid (F : ℝ → ℝ) (G : ℕ → ℝ → ℝ)
    (hm : Monotone F) (hg : ∀ n, Monotone (G n))
    (hF : ∀ t, F t ∈ Icc (0 : ℝ) 1) (hG : ∀ n t, G n t ∈ Icc (0 : ℝ) 1)
    (hr : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ t, F t = y)
    (hc : ∀ t, Tendsto (fun n => G n t) atTop (𝓝 (F t))) :
    ∀ e > 0, ∀ᶠ n in atTop, ∀ t, |G n t - F t| < e := by
  intro e he
  have hu := upper_grid F G hm hg (fun t => (hF t).1) (fun n t => (hG n t).2) hr hc he
  have hl := upper_grid (fun t => 1 - F (-t)) (fun n t => 1 - G n (-t))
    (fun _ _ h => sub_le_sub_left (hm (neg_le_neg h)) _)
    (fun n _ _ h => sub_le_sub_left (hg n (neg_le_neg h)) _)
    (fun t => sub_nonneg.mpr (hF _).2)
    (fun n t => sub_le_self _ (hG n _).1)
    (by
      intro y hy
      obtain ⟨t, ht⟩ := hr (1 - y) ⟨sub_pos.mpr hy.2, sub_lt_self _ hy.1⟩
      exact ⟨-t, by simp [ht]⟩)
    (fun t => tendsto_const_nhds.sub (hc (-t))) he
  filter_upwards [hu, hl] with n hn hn'
  intro t
  have h := hn' (-t)
  simp only [neg_neg] at h
  exact abs_lt.mpr ⟨by linarith, hn t⟩

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

private theorem atomless_uniform {μ : ProbabilityMeasure ℝ} (ν : ℕ → ProbabilityMeasure ℝ)
    (hw : Tendsto ν atTop (𝓝 μ)) (ha : ∀ t : ℝ, (μ : Measure ℝ) {t} = 0) :
    ∀ e > 0, ∀ᶠ n in atTop, ∀ t, |cdf (ν n) t - cdf μ t| < e := by
  have hcont : Continuous (cdf (μ : Measure ℝ)) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [(monotone_cdf _).continuousAt_iff_leftLim_eq_rightLim, (cdf _).rightLim_eq]
    have hs := (cdf (μ : Measure ℝ)).measure_singleton x
    rw [measure_cdf, ha x, eq_comm, ENNReal.ofReal_eq_zero] at hs
    exact le_antisymm ((monotone_cdf _).leftLim_le le_rfl) (by linarith)
  apply uniform_grid _ _ (monotone_cdf _) (fun n => monotone_cdf _)
    (fun t => ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    (fun n t => ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
  · intro y hy
    obtain ⟨a, ha'⟩ := ((tendsto_cdf_atBot (μ : Measure ℝ)).eventually_lt_const hy.1).exists
    obtain ⟨b, hb'⟩ := ((tendsto_cdf_atTop (μ : Measure ℝ)).eventually_const_lt hy.2).exists
    exact intermediate_value_univ a b hcont ⟨ha'.le, hb'.le⟩
  · intro t
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw
      (E := Iic t) (by simpa [frontier_Iic] using ha t)
    simpa only [Function.comp_def, cdf_eq_real, measureReal_def] using
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

variable {d : ℕ} [NeZero d]
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Cov (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

noncomputable def maxAbs (x : Vec d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |x i|

private theorem continuous_maxAbs : Continuous (maxAbs (d := d)) :=
  Continuous.finset_sup'_apply _ fun i _ => (by fun_prop : Continuous (fun x : Vec d => |x i|))

noncomputable def gaussian (S : Cov d) : ProbabilityMeasure (Vec d) :=
  ⟨multivariateGaussian 0 S, inferInstance⟩

noncomputable def maxLaw (S : Cov d) : ProbabilityMeasure ℝ :=
  (gaussian S).map continuous_maxAbs.measurable.aemeasurable

private theorem max_no_atom {S : Cov d} (hs : S.PosSemidef)
    (hd : ∀ i, S i i = 1) (t : ℝ) : ((maxLaw S) : Measure ℝ) {t} = 0 := by
  rw [maxLaw, ProbabilityMeasure.map_apply' _ _ (measurableSet_singleton _)]
  change multivariateGaussian 0 S (maxAbs ⁻¹' {t}) = 0
  let A (i : Fin d) (u : ℝ) := (fun x : Vec d => x i) ⁻¹' {u}
  have hA (i : Fin d) (u : ℝ) : multivariateGaussian 0 S (A i u) = 0 := by
    have h := measurePreserving_eval_multivariateGaussian (μ := (0 : Vec d)) (i := i) hs
    rw [hd] at h
    have := nullSingletonClass_gaussianReal (μ := ((0 : Vec d) i)) (v := (1 : ℝ).toNNReal)
      (by simp)
    exact (h.measure_preimage (measurableSet_singleton u).nullMeasurableSet).trans (measure_singleton _)
  apply measure_mono_null (t := ⋃ i, A i t ∪ A i (-t))
  · intro x hx
    change maxAbs x = t at hx
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |x i|)
    have he : |x i| = t := hi.symm.trans hx
    exact mem_iUnion.mpr ⟨i, (abs_eq (he ▸ abs_nonneg _)).mp he⟩
  · exact measure_iUnion_null fun i => measure_union_null (hA i t) (hA i (-t))

/-- Fixed dimension: entrywise convergence to a correlation matrix implies uniform
convergence of the Gaussian absolute-maximum distribution functions. -/
theorem gaussian_max_fixed {S : Cov d} (T : ℕ → Cov d)
    (hs : S.PosSemidef) (hd : ∀ i, S i i = 1) (ht : ∀ n, (T n).PosSemidef)
    (hc : ∀ i j, Tendsto (fun n => T n i j) atTop (𝓝 (S i j))) :
    ∀ e > 0, ∀ᶠ n in atTop, ∀ t, |cdf (maxLaw (T n)) t - cdf (maxLaw S) t| < e := by
  have hcov : Tendsto T atTop (𝓝 S) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hc i)
  have hw : Tendsto (fun n => gaussian (T n)) atTop (𝓝 (gaussian S)) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro u
    change Tendsto (fun n => charFun (multivariateGaussian (0 : Vec d) (T n)) u) atTop
      (𝓝 (charFun (multivariateGaussian (0 : Vec d) S) u))
    simp only [charFun_multivariateGaussian hs, charFun_multivariateGaussian (ht _)]
    apply ContinuousAt.tendsto (f := fun B : Cov d =>
      Complex.exp (↑(inner ℝ u (0 : Vec d)) * Complex.I - ↑(u ⬝ᵥ B *ᵥ u) / 2)) _ |>.comp hcov
    apply Continuous.continuousAt
    apply Complex.continuous_exp.comp
    apply Continuous.sub continuous_const
    apply Continuous.div_const
    apply Complex.continuous_ofReal.comp
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
    exact (continuous_apply j).comp (continuous_apply i)
  apply atomless_uniform _ _ (max_no_atom hs hd)
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hw continuous_maxAbs

open scoped Matrix.Norms.L2Operator

noncomputable def plusCov : Cov 2 := !![1, 1/2; 1/2, 1]
noncomputable def minusCov : Cov 2 := !![1, -1/2; -1/2, 1]
def sign2 : Fin 2 → ℝ := ![1, -1]

private theorem plus_psd : plusCov.PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [plusCov, Matrix.conjTranspose_apply]
  · intro v
    simp [plusCov, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]

noncomputable def reflect2 : Vec 2 →L[ℝ] Vec 2 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal sign2)

private theorem reflect2_eval (x : Vec 2) (i : Fin 2) :
    reflect2 x i = sign2 i * x i := by
  change (WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal sign2) x)) i = _
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-- The two centered Gaussian observations have the indicated covariances.
Their sums of squares agree pointwise on this coupling. -/
theorem square_counterexample :
    let μ := multivariateGaussian (0 : Vec 2) plusCov
    IsGaussian (μ.map reflect2) ∧
    (∫ x, reflect2 x ∂μ) = 0 ∧
    (∀ i j, cov[fun x : Vec 2 => x i, fun x => x j; μ] = plusCov i j ∧
      cov[fun x : Vec 2 => reflect2 x i, fun x => reflect2 x j; μ] = minusCov i j) ∧
    ‖plusCov - minusCov‖ = 1 ∧
    ∀ x : Vec 2, ∑ i, (reflect2 x i)^2 = ∑ i, (x i)^2 := by
  dsimp only
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [reflect2.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian]
    exact reflect2.map_zero
  · intro i j
    refine ⟨covariance_eval_multivariateGaussian plus_psd _ _, ?_⟩
    simp_rw [reflect2_eval, covariance_const_mul_left, covariance_const_mul_right,
      covariance_eval_multivariateGaussian plus_psd]
    fin_cases i <;> fin_cases j <;> norm_num [sign2, plusCov, minusCov]
  · apply CStarRing.norm_of_mem_unitary
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [plusCov, minusCov, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · intro x
    simp [Fin.sum_univ_two, reflect2_eval, sign2]

/-- Eight equally likely atoms, with repetitions representing their weights. -/
def U (i : Fin 8) : ℤ := if i.val < 4 then -1 else 1
def V (i : Fin 8) : ℤ := if i.val = 0 then -2 else if i.val = 1 then 2 else 0

theorem nonGaussian_counterexample :
    (∑ i, U i) = 0 ∧ (∑ i, V i) = 0 ∧
    (∑ i, U i ^ 2) = 8 ∧ (∑ i, V i ^ 2) = 8 ∧
    (Finset.univ.filter (fun i => |U i| = 0)).card = 0 ∧
    (Finset.univ.filter (fun i => |V i| = 0)).card = 6 ∧
    (Finset.univ.filter (fun i => U i ^ 2 = 0)).card = 0 ∧
    (Finset.univ.filter (fun i => V i ^ 2 = 0)).card = 6 := by decide

namespace Growing

abbrev Signs (m : ℕ) := Fin m → Bool
def signValue (b : Bool) : ℝ := if b then 1 else -1

private theorem abs_sign (b : Bool) : |signValue b| = 1 := by cases b <;> norm_num [signValue]
private theorem sign_sq (b : Bool) : signValue b * signValue b = 1 := by
  cases b <;> norm_num [signValue]

/-- Maximum over all sign choices, including the case of a zero common summand. -/
theorem max_over_signs {m : ℕ} (b : ℝ) (z : Fin m → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun s : Signs m => |b + ∑ j, signValue (s j) * z j|)
      = |b| + ∑ j, |z j| := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro s _
    calc
      _ ≤ |b| + |∑ j, signValue (s j) * z j| := abs_add_le _ _
      _ ≤ |b| + ∑ j, |signValue (s j) * z j| := add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _)
      _ = _ := by simp [abs_mul, abs_sign]
  · let s : Signs m := fun j => decide (0 ≤ z j)
    have hp (j : Fin m) : signValue (s j) * z j = |z j| := by
      by_cases h : 0 ≤ z j <;> simp [s, signValue, abs_of_nonneg, abs_of_neg, lt_of_not_ge, *]
    by_cases hb : 0 ≤ b
    · have h := Finset.le_sup' (s := Finset.univ)
        (f := fun a : Signs m => |b + ∑ j, signValue (a j) * z j|) (Finset.mem_univ s)
      simpa only [hp, abs_of_nonneg hb, abs_of_nonneg (add_nonneg hb (Finset.sum_nonneg fun i _ => abs_nonneg (z i)))] using h
    · let r : Signs m := fun j => !(s j)
      have hn (j : Fin m) : signValue (r j) * z j = -|z j| := by
        rw [← hp j]
        cases h : s j <;> simp [r, h, signValue]
      have h := Finset.le_sup' (s := Finset.univ)
        (f := fun a : Signs m => |b + ∑ j, signValue (a j) * z j|) (Finset.mem_univ r)
      simp only [hn, Finset.sum_neg_distrib] at h
      have hsum : 0 ≤ ∑ j, |z j| := Finset.sum_nonneg fun i _ => abs_nonneg _
      rw [abs_of_nonpos (by linarith : b + -(∑ j, |z j|) ≤ 0)] at h
      rw [abs_of_neg (lt_of_not_ge hb)]
      linarith

abbrev Ω := ℕ → ℝ
noncomputable def P : Measure Ω := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
instance : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
def Z (i : ℕ) (ω : Ω) : ℝ := ω i

private theorem zLaw (i : ℕ) : HasLaw (Z i) (gaussianReal 0 1) P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).hasLaw

private theorem zIndep : iIndepFun Z P :=
  iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)

private theorem zcov (i j : ℕ) : cov[Z i, Z j; P] = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, covariance_self (zLaw i).aemeasurable, (zLaw i).variance_eq]
    simp [variance_id_gaussianReal]
  · rw [if_neg h]
    exact (zIndep.indepFun h).covariance_eq_zero (zLaw i).hasGaussianLaw.memLp_two
      (zLaw j).hasGaussianLaw.memLp_two

/-- Weights on the first m+1 independent Gaussian factors. -/
noncomputable def weights {m : ℕ} (s : Signs m) : Fin (m+1) → ℝ :=
  Fin.cases (Real.sqrt (1 - 1 / (m : ℝ))) (fun j => signValue (s j) / m)
noncomputable def Y {m : ℕ} (s : Signs m) (ω : Ω) : ℝ :=
  ∑ i, weights s i * Z i.val ω
noncomputable def M (m : ℕ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s : Signs m => |Y s ω|)

theorem Y_joint (m : ℕ) : HasGaussianLaw (fun ω s => Y (m := m) s ω) P := by
  let L : (Fin (m+1) → ℝ) →L[ℝ] (Signs m → ℝ) :=
    ContinuousLinearMap.pi fun s => ∑ i, weights s i • ContinuousLinearMap.proj i
  have hi := zIndep.precomp (Fin.val_injective (n := m+1))
  have hj := hi.hasGaussianLaw (fun (i : Fin (m+1)) => (zLaw i.val).hasGaussianLaw)
  have he : (fun ω s => Y (m := m) s ω) = (fun ω => L (fun i : Fin (m+1) => Z i.val ω)) := by
    funext ω s
    simp [L, Y, smul_eq_mul]
  rw [he]
  exact hj.map_fun L

theorem Y_centered {m : ℕ} (s : Signs m) : ∫ ω, Y s ω ∂P = 0 := by
  unfold Y
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, (zLaw _).integral_eq, integral_id_gaussianReal, mul_zero, Finset.sum_const_zero]
  · intro i _
    exact (zLaw i.val).hasGaussianLaw.integrable.const_mul _

private theorem Ycov {m : ℕ} (s t : Signs m) :
    cov[Y s, Y t; P] = ∑ i, weights s i * weights t i := by
  unfold Y
  rw [covariance_fun_sum_fun_sum]
  · simp_rw [covariance_const_mul_left, covariance_const_mul_right, zcov]
    simp [Fin.val_inj, mul_ite]
  · exact fun i => (zLaw i.val).hasGaussianLaw.memLp_two.const_mul _
  · exact fun i => (zLaw i.val).hasGaussianLaw.memLp_two.const_mul _

theorem cov_formula {m : ℕ} (hm : 0 < m) (s t : Signs m) :
    cov[Y s, Y t; P] =
      1 - 1 / (m : ℝ) + (∑ j, signValue (s j) * signValue (t j)) / (m : ℝ)^2 := by
  rw [Ycov, Fin.sum_univ_succ]
  simp only [weights, Fin.cases_zero, Fin.cases_succ]
  rw [Real.mul_self_sqrt (sub_nonneg.mpr ((div_le_one (by exact_mod_cast hm)).2 (by exact_mod_cast hm)))]
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Y_variance {m : ℕ} (hm : 0 < m) (s : Signs m) : cov[Y s, Y s; P] = 1 := by
  rw [cov_formula hm]
  simp only [sign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [show (m : ℝ) ≠ 0 by positivity]; ring

theorem cov_error {m : ℕ} (hm : 0 < m) (s t : Signs m) :
    |cov[Y s, Y t; P] - cov[Z 0, Z 0; P]| ≤ 2 / m := by
  rw [cov_formula hm, zcov, if_pos rfl]
  have hsum : |∑ j, signValue (s j) * signValue (t j)| ≤ (m : ℝ) := by
    simpa [abs_mul, abs_sign] using
      Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := fun j => signValue (s j) * signValue (t j))
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  apply abs_le.mpr
  constructor <;> field_simp [hmp.ne'] <;> nlinarith [abs_le.mp hsum]

theorem M_exact (m : ℕ) (ω : Ω) :
    M m ω = Real.sqrt (1 - 1 / (m : ℝ)) * |Z 0 ω| +
      (∑ i ∈ Finset.range m, |Z (i+1) ω|) / m := by
  have hyd (s : Signs m) : Y s ω = Real.sqrt (1 - 1 / (m : ℝ)) * Z 0 ω +
      ∑ j : Fin m, signValue (s j) * (Z (j.val+1) ω / m) := by
    rw [Y, Fin.sum_univ_succ]
    simp only [weights, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [M, hyd, max_over_signs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_div, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m), ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i => |Z (i+1) ω|)]

noncomputable def c : ℝ := ∫ ω, |Z 1 ω| ∂P

private theorem zNonzero (i : ℕ) : ∀ᵐ ω ∂P, Z i ω ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact ((zLaw i).ae_iff (p := fun x => x ≠ 0) (by fun_prop)).2 ((gaussianReal 0 1).ae_ne 0)

theorem c_pos : 0 < c := by
  apply (integral_pos_iff_support_of_nonneg (fun ω => abs_nonneg (Z 1 ω))
    (zLaw 1).hasGaussianLaw.integrable.abs).2
  have he : Function.support (fun ω => |Z 1 ω|) =ᵐ[P] (Set.univ : Set Ω) := by
    filter_upwards [zNonzero 1] with ω hω
    apply propext
    change (|Z 1 ω| ≠ 0) ↔ True
    simp [hω]
  rw [measure_congr he]
  simp

theorem M_limit : ∀ᵐ ω ∂P,
    Tendsto (fun m => M m ω) atTop (𝓝 (|Z 0 ω| + c)) := by
  have hl := strong_law_ae_real (μ := P) (fun i ω => |Z (i+1) ω|)
    (zLaw 1).hasGaussianLaw.integrable.abs
    (fun i j hij => (zIndep.indepFun (Nat.succ_ne_succ_iff.mpr hij)).comp measurable_abs measurable_abs)
    (fun i => ((zLaw (i+1)).identDistrib (zLaw 1)).comp measurable_abs)
  have hr : Tendsto (fun m : ℕ => Real.sqrt (1 - 1 / (m : ℝ))) atTop (𝓝 1) := by
    have hi : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x := (1 : ℝ))).sub hi)
  filter_upwards [hl] with ω hω
  simpa only [M_exact, c, one_mul, Nat.zero_add] using (hr.mul_const |Z 0 ω|).add hω

private theorem measurable_M (m : ℕ) : Measurable (M m) := by
  simp_rw [funext (M_exact m)]
  unfold Z
  fun_prop

theorem target_positive : 0 < P.real {ω | |Z 0 ω| ≤ c} := by
  have he : {ω | |Z 0 ω| ≤ c} = (Z 0) ⁻¹' Icc (-c) c := by
    ext ω
    change |Z 0 ω| ≤ c ↔ -c ≤ Z 0 ω ∧ Z 0 ω ≤ c
    exact abs_le
  have hmeas : P ((Z 0) ⁻¹' Icc (-c) c) = (gaussianReal 0 1) (Icc (-c) c) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) 0).measure_preimage
      measurableSet_Icc.nullMeasurableSet
  rw [he, measureReal_def, hmeas]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have hv := gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) one_ne_zero h
  have hc : c ≤ 0 := by simpa [Real.volume_Icc, ENNReal.ofReal_eq_zero] using hv
  exact (not_le.mpr c_pos) hc

/-- At the same strictly positive threshold the fitted probability tends to zero. -/
theorem fitted_probability_zero :
    Tendsto (fun m => P.real {ω | M m ω ≤ c}) atTop (𝓝 0) := by
  have he : Tendsto (fun m => P {ω | M m ω ≤ c}) atTop (𝓝 (P ∅)) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun m => measurableSet_le (measurable_M m) measurable_const)
    filter_upwards [M_limit, zNonzero 0] with ω hw hz
    have hp : c < |Z 0 ω| + c := by linarith [abs_pos.mpr hz]
    filter_upwards [hw.eventually_const_lt hp] with m hm
    simp [not_le.mpr hm]
  simpa only [measureReal_def, Function.comp_def, measure_empty, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal (measure_ne_top P ∅)).comp he
end Growing

end CovarianceAnswer


open OMA.S_mo_501693
open MeasureTheory ProbabilityTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_mo_501693.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let μ := multivariateGaussian (0 : CovarianceAnswer.Vec 2) CovarianceAnswer.plusCov
    obtain ⟨hLaw, hMean, hCov, hNorm, hSum⟩ := CovarianceAnswer.square_counterexample
    refine ⟨μ, CovarianceAnswer.reflect2, inferInstanceAs (IsProbabilityMeasure μ),
      inferInstanceAs (IsGaussian μ), hLaw, integral_id_multivariateGaussian, hMean,
      CovarianceAnswer.plusCov, CovarianceAnswer.minusCov, ?_, hCov, hNorm, ?_⟩
    · intro i
      fin_cases i <;> norm_num [CovarianceAnswer.plusCov, CovarianceAnswer.minusCov]
    · exact congrArg (fun f : CovarianceAnswer.Vec 2 → ℝ => μ.map f) (funext hSum)
  · intro d _ S T hs hd ht hc
    exact CovarianceAnswer.gaussian_max_fixed T hs hd ht hc
  · let X (m : ℕ) (ω : CovarianceAnswer.Growing.Ω) (_ : Fin m → Bool) := CovarianceAnswer.Growing.Z 0 ω
    let Y (m : ℕ) (ω : CovarianceAnswer.Growing.Ω) (s : Fin m → Bool) := CovarianceAnswer.Growing.Y s ω
    let μ := CovarianceAnswer.Growing.P
    let t := CovarianceAnswer.Growing.c
    refine ⟨μ, X, Y, (fun m => 2 / (m : ℝ)), t, μ.real {ω | |CovarianceAnswer.Growing.Z 0 ω| ≤ t},
      inferInstanceAs (IsProbabilityMeasure CovarianceAnswer.Growing.P),
      CovarianceAnswer.Growing.target_positive, ?_, ?_, ?_, CovarianceAnswer.Growing.fitted_probability_zero⟩
    · simpa [div_eq_mul_inv, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 : ℝ)
    · intro m hm
      refine ⟨?_, CovarianceAnswer.Growing.Y_joint m, ?_, CovarianceAnswer.Growing.cov_error hm⟩
      · let L : ℝ →L[ℝ] ((Fin m → Bool) → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
        exact (CovarianceAnswer.Growing.zLaw 0).hasGaussianLaw.map_fun L
      · intro s
        refine ⟨?_, CovarianceAnswer.Growing.Y_centered s, ?_, CovarianceAnswer.Growing.Y_variance hm s⟩
        · exact (CovarianceAnswer.Growing.zLaw 0).integral_eq.trans integral_id_gaussianReal
        · simpa using CovarianceAnswer.Growing.zcov 0 0
    · intro m
      simp [X, absoluteMaximum]
  · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := CovarianceAnswer.nonGaussian_counterexample
    exact ⟨CovarianceAnswer.U, CovarianceAnswer.V, h1, h2, h3, h4, by omega, by omega⟩

