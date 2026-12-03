import OMAStatements.S_mo_203964
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix Filter Set
open scoped BigOperators Topology

namespace OMA.S_mo_203964

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem continuous_energy : Continuous (@energy ι _) := by
  unfold energy
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)

theorem continuous_mulVec (A : Matrix ι ι ℝ) : Continuous A.mulVec := by
  apply continuous_pi
  intro i
  change Continuous (fun v : ι → ℝ => ∑ j, A i j * v j)
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))

theorem energy_nonneg (v : ι → ℝ) : 0 ≤ energy v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

theorem energy_pos {v : ι → ℝ} (hv : v ≠ 0) : 0 < energy v := by
  by_contra! h
  have hz := le_antisymm h (energy_nonneg v)
  apply hv
  funext i
  have hi : (v i) ^ 2 ≤ energy v := Finset.single_le_sum
    (f := fun j => (v j) ^ 2) (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  rw [hz] at hi
  change v i = 0
  nlinarith [sq_nonneg (v i)]

theorem energy_smul (t : ℝ) (v : ι → ℝ) : energy (t • v) = t ^ 2 * energy v := by
  simp only [energy, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem tanh_deriv (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have he : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext fun x => Real.tanh_eq_sinh_div_cosh x
  rw [he]
  apply h.congr_deriv
  have hc : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    simpa only [pow_two] using Real.cosh_sq_sub_sinh_sq x
  rw [hc]

theorem abs_tanh_le_abs (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have hdiff : Differentiable ℝ Real.tanh := fun y => (tanh_deriv y).differentiableAt
  have hLip : LipschitzWith 1 Real.tanh := by
    apply lipschitzWith_of_nnnorm_deriv_le hdiff
    intro y
    change ‖deriv Real.tanh y‖ ≤ (1 : ℝ)
    rw [(tanh_deriv y).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hcosh : 1 ≤ Real.cosh y ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq y, sq_nonneg (Real.sinh y)]
    exact (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos y))).2 (by simpa using hcosh)
  simpa [Real.dist_eq, Real.tanh_zero] using hLip.dist_le_mul x 0

omit [Fintype ι] in
theorem activated_tangent (v : ι → ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ • activated (t • v)) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have hs : HasDerivAt (fun s : ℝ => s * v i) (v i) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).congr_deriv (one_mul _)
  have hh : HasDerivAt (fun s : ℝ => Real.tanh (s * v i)) (v i) 0 := by
    have h := (tanh_deriv (0 * v i)).comp (0 : ℝ) hs
    exact h.congr_deriv (by simp)
  simpa only [activated, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add, Real.tanh_zero, sub_zero] using
    hh.tendsto_slope_zero

/-- Every uniform nonlinear gain bound also bounds the linearization at zero. -/
theorem gain_implies_linear (J K : Matrix ι ι ℝ) (r : ℝ) (h : GainBound J K r) :
    LinearGainBound J K r := by
  refine ⟨h.1, fun v => ?_⟩
  let w := fun t : ℝ => t⁻¹ • activated (t • v)
  have hlim : Tendsto (fun t => energy (K *ᵥ (J *ᵥ w t))) (𝓝[≠] (0 : ℝ))
      (𝓝 (energy (K *ᵥ (J *ᵥ v)))) := by
    exact (continuous_energy.continuousAt.tendsto.comp ((continuous_mulVec K).continuousAt.tendsto.comp
      ((continuous_mulVec J).continuousAt.tendsto.comp (activated_tangent v))))
  refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have hn : t⁻¹ • (K *ᵥ (t • v)) = K *ᵥ v := by
    rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ ht', one_smul]
  calc
    energy (K *ᵥ (J *ᵥ w t)) = (t⁻¹) ^ 2 * energy (K *ᵥ (J *ᵥ activated (t • v))) := by
      simp only [w, Matrix.mulVec_smul, energy_smul]
    _ ≤ (t⁻¹) ^ 2 * (r ^ 2 * energy (K *ᵥ (t • v))) :=
      mul_le_mul_of_nonneg_left (h.2 (t • v)) (sq_nonneg _)
    _ = r ^ 2 * energy (K *ᵥ v) := by
      rw [mul_left_comm, ← energy_smul, hn]

theorem activated_energy (v : ι → ℝ) : energy (activated v) ≤ energy v := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs (activated v i), ← sq_abs (v i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le_abs _) 2

theorem upper_bound_identity [DecidableEq ι] (J : Matrix ι ι ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hJ : ∀ v, energy (J *ᵥ v) ≤ r ^ 2 * energy v) : GainBound J 1 r := by
  refine ⟨hr, fun v => ?_⟩
  simp only [Matrix.one_mulVec]
  exact (hJ (activated v)).trans (mul_le_mul_of_nonneg_left (activated_energy v) (sq_nonneg r))

/-- Real coordinates of a (possibly non-real) eigenvector and eigenvalue. -/
def EigenMode (J : Matrix ι ι ℝ) (a b : ℝ) (v w : ι → ℝ) : Prop :=
  (v ≠ 0 ∨ w ≠ 0) ∧ J *ᵥ v = a • v - b • w ∧ J *ᵥ w = b • v + a • w

theorem energy_eigen_combination (a b : ℝ) (v w : ι → ℝ) :
    energy (a • v - b • w) + energy (b • v + a • w) =
      (a ^ 2 + b ^ 2) * (energy v + energy w) := by
  unfold energy
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem eigenmode_lower_bound (J K : Matrix ι ι ℝ) (r a b : ℝ) (v w : ι → ℝ)
    (hK : Function.Injective K.mulVec) (h : GainBound J K r) (hmode : EigenMode J a b v w) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ r := by
  obtain ⟨hne, hv, hw⟩ := hmode
  have hl := gain_implies_linear J K r h
  have hsum := add_le_add (hl.2 v) (hl.2 w)
  rw [hv, hw, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, energy_eigen_combination, ← mul_add] at hsum
  have hpositive : 0 < energy (K *ᵥ v) + energy (K *ᵥ w) := by
    rcases hne with hn | hn
    · exact add_pos_of_pos_of_nonneg (energy_pos (fun hKz => hn (hK (by simpa using hKz)))) (energy_nonneg _)
    · exact add_pos_of_nonneg_of_pos (energy_nonneg _) (energy_pos (fun hKz => hn (hK (by simpa using hKz))))
  have hs := le_of_mul_le_mul_right hsum hpositive
  exact (Real.sqrt_le_left h.1).2 hs

end

end OMA.S_mo_203964

namespace OMA.S_mo_203964

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem gainBound_iff_ratio (J K : Matrix ι ι ℝ) (r : ℝ) (hK : Function.Injective K.mulVec) :
    GainBound J K r ↔ 0 ≤ r ∧ ∀ v ≠ 0, gainRatio J K v ≤ r := by
  have equiv (hr : 0 ≤ r) (v : ι → ℝ) (hv : v ≠ 0) :
      gainRatio J K v ≤ r ↔ energy (K *ᵥ (J *ᵥ activated v)) ≤ r ^ 2 * energy (K *ᵥ v) := by
    have hvK : K *ᵥ v ≠ 0 := fun h => hv (hK (by simpa using h))
    have hden : 0 < energy (K *ᵥ v) := energy_pos hvK
    have hnum : 0 ≤ energy (K *ᵥ (J *ᵥ activated v)) := energy_nonneg _
    unfold gainRatio
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hden), ← sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hr (Real.sqrt_nonneg _)),
      mul_pow, Real.sq_sqrt hnum, Real.sq_sqrt hden.le]
  constructor
  · intro h
    exact ⟨h.1, fun v hv => (equiv h.1 v hv).2 (h.2 v)⟩
  · rintro ⟨hr, h⟩
    refine ⟨hr, fun v => ?_⟩
    by_cases hv : v = 0
    · subst v
      have hz : activated (0 : ι → ℝ) = 0 := by funext i; simp [activated, Real.tanh_zero]
      simp [hz, Matrix.mulVec_zero, energy]
    · exact (equiv hr v hv).1 (h v hv)

omit [DecidableEq ι] in
theorem norm_squared_frobenius_bound (J : Matrix ι ι ℝ) (v : ι → ℝ) :
    energy (J *ᵥ v) ≤ (∑ i, ∑ j, (J i j) ^ 2) * energy v := by
  unfold energy
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (J i) v

theorem feasible_nonempty (J : Matrix ι ι ℝ) : (feasibleGains J).Nonempty := by
  let e : ℝ := ∑ i, ∑ j, (J i j) ^ 2
  have hn : 0 ≤ e := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨Real.sqrt e, 1, ?_, upper_bound_identity J _ (Real.sqrt_nonneg _) ?_⟩
  · intro v w h
    simpa only [Matrix.one_mulVec] using h
  · intro v
    rw [Real.sq_sqrt hn]
    exact norm_squared_frobenius_bound J v

omit [DecidableEq ι] in
theorem feasible_bddBelow (J : Matrix ι ι ℝ) : BddBelow (feasibleGains J) := by
  refine ⟨0, ?_⟩
  rintro r ⟨K, hK, hr⟩
  exact hr.1

theorem optimum_le_linear_bound (J : Matrix ι ι ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hJ : ∀ v, energy (J *ᵥ v) ≤ r ^ 2 * energy v) : optimumGain J ≤ r := by
  apply csInf_le (feasible_bddBelow J)
  refine ⟨1, ?_, upper_bound_identity J r hr hJ⟩
  intro v w h
  simpa only [Matrix.one_mulVec] using h

theorem eigenmode_le_optimum (J : Matrix ι ι ℝ) (a b : ℝ) (v w : ι → ℝ)
    (he : EigenMode J a b v w) : Real.sqrt (a ^ 2 + b ^ 2) ≤ optimumGain J := by
  apply le_csInf (feasible_nonempty J)
  rintro r ⟨K, hK, hr⟩
  exact eigenmode_lower_bound J K r a b v w hK hr he

omit [DecidableEq ι] in
theorem gainBound_scale (J K : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    GainBound (c • J) K (c * r) ↔ GainBound J K r := by
  have hcSq : 0 < c ^ 2 := sq_pos_of_pos hc
  constructor
  · intro h
    refine ⟨(mul_nonneg_iff_of_pos_left hc).mp h.1, fun v => ?_⟩
    have he := h.2 v
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, energy_smul, mul_pow, mul_assoc] at he
    exact le_of_mul_le_mul_left he hcSq
  · rintro ⟨hn, he⟩
    refine ⟨mul_nonneg hc.le hn, fun v => ?_⟩
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, energy_smul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (he v) hcSq.le

/-- Scaling every entry of the matrix scales its optimized gain by the same factor. -/
theorem optimumGain_scale (J : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    optimumGain (c • J) = c * optimumGain J := by
  apply le_antisymm
  · have h : optimumGain (c • J) / c ≤ optimumGain J := by
      apply le_csInf (feasible_nonempty J)
      rintro r ⟨K, hK, hr⟩
      have hf : c * r ∈ feasibleGains (c • J) := ⟨K, hK, (gainBound_scale J K hc r).2 hr⟩
      apply (div_le_iff₀ hc).2
      exact (csInf_le (feasible_bddBelow (c • J)) hf).trans_eq (mul_comm c r)
    exact ((div_le_iff₀ hc).1 h).trans_eq (mul_comm _ _)
  · apply le_csInf (feasible_nonempty (c • J))
    rintro s ⟨K, hK, hs⟩
    have he : c * (s / c) = s := by field_simp
    have h' : GainBound (c • J) K (c * (s / c)) := by rwa [he]
    have hf : s / c ∈ feasibleGains J := ⟨K, hK, (gainBound_scale J K hc (s / c)).1 h'⟩
    exact (mul_le_mul_of_nonneg_left (csInf_le (feasible_bddBelow J) hf) hc.le).trans_eq he

/-- The modulus of every complex eigenvalue is a lower bound for the optimized gain. -/
theorem complex_eigenvalue_le_optimum (J : Matrix ι ι ℝ) (lam : ℂ) (u : ι → ℂ) (hu : u ≠ 0)
    (he : (J.map Complex.ofReal) *ᵥ u = lam • u) : ‖lam‖ ≤ optimumGain J := by
  let v : ι → ℝ := fun i => (u i).re
  let w : ι → ℝ := fun i => (u i).im
  have hnon : v ≠ 0 ∨ w ≠ 0 := by
    by_contra! h
    apply hu
    funext i
    apply Complex.ext
    · exact congrFun h.1 i
    · exact congrFun h.2 i
  have hreal : J *ᵥ v = lam.re • v - lam.im • w := by
    funext i
    have hi := congrArg (fun f : ι → ℂ => Complex.reCLM (f i)) he
    change Complex.reCLM (∑ j, (J i j : ℂ) * u j) = Complex.reCLM (lam * u i) at hi
    rw [map_sum] at hi
    simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v, w] using hi
  have himag : J *ᵥ w = lam.im • v + lam.re • w := by
    funext i
    have hi := congrArg (fun f : ι → ℂ => Complex.imCLM (f i)) he
    change Complex.imCLM (∑ j, (J i j : ℂ) * u j) = Complex.imCLM (lam * u i) at hi
    rw [map_sum] at hi
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hi
    simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_comm (lam.im * (u i).re), v, w] using hi
  have h := eigenmode_le_optimum J lam.re lam.im v w ⟨hnon, hreal, himag⟩
  simpa only [Complex.norm_def, Complex.normSq_apply, pow_two] using h

@[simp] theorem nilpotent_square : nilpotentExample * nilpotentExample = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [nilpotentExample, Matrix.mul_apply, Fin.sum_univ_two]

theorem tanh_log_two : Real.tanh (Real.log 2) = 3 / 5 := by
  have h := Real.exp_log (by norm_num : (0 : ℝ) < 2)
  rw [Real.tanh_eq, Real.exp_neg, h]
  norm_num

theorem tanh_twice_log_two : Real.tanh (2 * Real.log 2) = 15 / 17 := by
  have h := Real.exp_log (by norm_num : (0 : ℝ) < 2)
  have hh : Real.exp (2 * Real.log 2) = 4 := by
    rw [show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add, h]
    norm_num
  rw [Real.tanh_eq, Real.exp_neg, hh]
  norm_num

theorem activated_nilpotent_example :
    nilpotentExample *ᵥ activated (Real.log 2 • lineVector) = (27 / 85 : ℝ) • lineVector := by
  have hv : activated (Real.log 2 • lineVector) = ![(3 / 5 : ℝ), (15 / 17 : ℝ)] := by
    funext i
    fin_cases i
    · simpa [activated, lineVector, Pi.smul_apply, smul_eq_mul] using tanh_log_two
    · simpa [activated, lineVector, Pi.smul_apply, smul_eq_mul, mul_comm] using tanh_twice_log_two
  rw [hv]
  funext i
  fin_cases i <;> norm_num [nilpotentExample, lineVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul]

theorem nilpotent_gain_lower_bound : nilpotentGainLower ≤ optimumGain nilpotentExample := by
  apply le_csInf (feasible_nonempty nilpotentExample)
  rintro r ⟨K, hK, hr⟩
  have hline : lineVector ≠ 0 := by
    intro h
    have h0 := congrFun h (0 : Fin 2)
    norm_num [lineVector] at h0
  have hpositive : 0 < energy (K *ᵥ lineVector) :=
    energy_pos (fun hz => hline (hK (by simpa using hz)))
  have he := hr.2 (Real.log 2 • lineVector)
  simp only [activated_nilpotent_example, Matrix.mulVec_smul, energy_smul] at he
  rw [← mul_assoc] at he
  have hs := le_of_mul_le_mul_right he hpositive
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : nilpotentGainLower ^ 2 ≤ r ^ 2 := by
    unfold nilpotentGainLower
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hlog)).2
    exact hs
  exact (sq_le_sq₀ (div_nonneg (by norm_num) hlog.le) hr.1).1 hbound

theorem nilpotent_lower_pos : 0 < nilpotentGainLower :=
  div_pos (by norm_num) (Real.log_pos (by norm_num))

end

end OMA.S_mo_203964

open OMA.S_mo_203964 in
theorem OMA.solution : type_of% @OMA.S_mo_203964.main := by
  refine ⟨?_, nilpotent_square, nilpotent_lower_pos, nilpotent_gain_lower_bound⟩
  intro ι _ _ J
  exact ⟨feasible_nonempty J, gainBound_iff_ratio J, complex_eigenvalue_le_optimum J,
    optimum_le_linear_bound J, fun c hc => optimumGain_scale J (c := c) hc⟩
