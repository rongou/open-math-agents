import OMAStatements.S_mo_146193
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace OMA.S_mo_146193

private theorem q0 {n : ℕ} (q : Orthogonal n) (i j : Fin n) :
    |q.val i j| ≤ 1 := by
  have hc := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A j j) q.property.1
  have hsum : ∑ a, (q.val a j) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, pow_two] using hc
  have hle : (q.val i j) ^ 2 ≤ ∑ a, (q.val a j) ^ 2 :=
    Finset.single_le_sum (fun a _ => sq_nonneg (q.val a j)) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (by simpa only [hsum, one_pow] using hle) zero_le_one

private noncomputable def q1 {n : ℕ} (x y : Entry n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |x (j, i) - y (j, i)|

private theorem q2 {n : ℕ} (q : Orthogonal n) (x y : Entry n → ℝ) :
    tracePairing q x - tracePairing q y ≤ q1 x y := by
  simp only [tracePairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.star_apply, star_trivial, asMatrix, Matrix.of_apply, ← Finset.sum_sub_distrib, ← mul_sub,
    q1]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (q0 q j i)

private theorem q3 {n : ℕ} (x : Entry n → ℝ) :
    BddAbove (range (fun q : Orthogonal n => tracePairing q x)) := by
  refine ⟨q1 x 0, ?_⟩
  rintro _ ⟨q, rfl⟩
  have hzero : asMatrix (0 : Entry n → ℝ) = 0 := by
    ext i j
    rfl
  have hz : tracePairing q 0 = 0 := by simp [tracePairing, hzero]
  simpa only [hz, sub_zero] using q2 q x 0

private theorem q4 {n : ℕ} (x y : Entry n → ℝ) :
    singularSum x - singularSum y ≤ q1 x y := by
  rw [sub_le_iff_le_add]
  apply ciSup_le
  intro q
  have hq : tracePairing q y ≤ singularSum y := le_ciSup (q3 y) q
  exact ((sub_le_iff_le_add).mp (q2 q x y)).trans (add_le_add_right hq _)

private theorem q5 {n : ℕ} (x y : Entry n → ℝ) :
    |singularSum x - singularSum y| ≤ q1 x y := by
  apply abs_le.2
  refine ⟨?_, q4 x y⟩
  have h := q4 y x
  have hd : q1 y x = q1 x y := by
    simp only [q1, abs_sub_comm]
  rw [hd] at h
  linarith

private theorem q6 (n : ℕ) : Continuous (singularSum (n := n)) := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun y => q1 y x) ?_ ?_
  · intro y
    rw [Real.dist_eq]
    exact q5 y x
  · have hc : Continuous (fun y => q1 y x) := by
      unfold q1
      fun_prop
    have hx : q1 x x = 0 := by simp [q1]
    exact hx ▸ hc.continuousAt

private theorem q7 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private noncomputable def q8 {n : ℕ} (k : ℕ) (x : Entry n → ℝ) : Entry n → ℤ :=
  fun i => ⌊((k : ℝ) + 1) * x i⌋

private noncomputable def q9 {n : ℕ} (k : ℕ) (z : Entry n → ℤ) : Set (Entry n → ℝ) :=
  Set.pi univ fun i => interval k (z i)

private theorem q10 {n : ℕ} (k : ℕ) (z : Entry n → ℤ) :
    MeasurableSet (q9 k z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem q11 {n k : ℕ} {z : Entry n → ℤ} {x : Entry n → ℝ} :
    x ∈ q9 k z ↔ q8 k x = z := by
  have hd : 0 < (k : ℝ) + 1 := by positivity
  rw [funext_iff]
  simp only [q9, Set.mem_pi, mem_univ, forall_true_left, interval, mem_Ico, q8]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, div_le_iff₀ hd, lt_div_iff₀ hd, mul_comm (x i)]

private theorem q12 {n : ℕ} (x : Entry n → ℝ) :
    ∀ᶠ k : ℕ in atTop, q8 k x ∈ grid n k := by
  have he : ∀ᶠ k : ℕ in atTop, ∀ i : Entry n, |x i| ≤ (k : ℝ) + 1 :=
    eventually_all.2 fun i => q7.eventually (eventually_ge_atTop |x i|)
  filter_upwards [he] with k hk
  have hd : 0 ≤ (k : ℝ) + 1 := by positivity
  rw [grid, Fintype.mem_piFinset]
  intro i
  have hi := abs_le.mp (hk i)
  have h₁ : -((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) * x i := by
    calc
      -((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) * (-((k : ℝ) + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi.1 hd
  have h₂ : ((k : ℝ) + 1) * x i ≤ ((k : ℝ) + 1) ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hi.2 hd
  rw [Finset.mem_Icc]
  constructor
  · apply Int.le_floor.mpr
    push_cast
    exact h₁
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    exact (Int.floor_le _).trans h₂

private theorem q13 {n : ℕ} (k : ℕ) (x : Entry n → ℝ) (i : Entry n) :
    |corner k (q8 k x) i - x i| ≤ ((k : ℝ) + 1)⁻¹ := by
  have hd : 0 < (k : ℝ) + 1 := by positivity
  have hlow : corner k (q8 k x) i ≤ x i := by
    apply (div_le_iff₀ hd).2
    rw [mul_comm (x i)]
    exact Int.floor_le _
  rw [abs_of_nonpos (sub_nonpos.mpr hlow), neg_sub]
  have hf := Int.lt_floor_add_one (((k : ℝ) + 1) * x i)
  change x i - (↑⌊((k : ℝ) + 1) * x i⌋ : ℝ) / ((k : ℝ) + 1) ≤ _
  rw [← one_div, sub_div' (ne_of_gt hd), div_le_div_iff_of_pos_right hd]
  linarith only [hf, mul_comm (x i) ((k : ℝ) + 1)]

private theorem q14 {n : ℕ} (k : ℕ) (x : Entry n → ℝ) :
    |singularSum (corner k (q8 k x)) - singularSum x| ≤ slack n k := by
  apply (q5 _ _).trans
  calc
    q1 (corner k (q8 k x)) x ≤
        ∑ _ : Fin n, ∑ _ : Fin n, ((k : ℝ) + 1)⁻¹ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => q13 k x (j, i)
    _ = slack n k := by simp [slack, div_eq_mul_inv, pow_two, mul_assoc]

private noncomputable def q15 {n : ℕ} (t : ℝ) (k : ℕ) (z : Entry n → ℤ) :
    (Entry n → ℝ) → ℝ≥0∞ :=
  (q9 k z).indicator (fun _ => gridWeight t k z)

private theorem q16 {n : ℕ} (t : ℝ) (k : ℕ) (z : Entry n → ℤ) :
    Measurable (q15 t k z) :=
  measurable_const.indicator (q10 k z)

private noncomputable def q17 (n : ℕ) (t : ℝ) (k : ℕ) (x : Entry n → ℝ) :
    ℝ≥0∞ :=
  ∑ z ∈ grid n k, q15 t k z x

private theorem q18 {n : ℕ} (t : ℝ) (k : ℕ) (x : Entry n → ℝ) :
    q17 n t k x = if q8 k x ∈ grid n k
      then gridWeight t k (q8 k x) else 0 := by
  classical
  unfold q17
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (q8 k x) h]
    · simp [q15, q11]
    · intro z _ hz
      simp [q15, q11, Ne.symm hz]
  · refine Finset.sum_eq_zero fun z hz => ?_
    have hne : q8 k x ≠ z := fun he => h (he ▸ hz)
    simp [q15, q11, hne]

private instance {μ : ℝ} {v : ℝ≥0} : IsProbabilityMeasure (gaussianLaw μ v) where
  measure_univ := by
    by_cases hv : v = 0
    · simp [gaussianLaw, hv]
    rw [gaussianLaw, if_neg hv, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ENNReal.toReal_eq_one_iff]
    have hfm : AEStronglyMeasurable (gaussianDensity μ v) volume := by
      unfold gaussianDensity
      fun_prop
    have hf : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ gaussianDensity μ v x := ae_of_all _ fun x => by
      unfold gaussianDensity
      positivity
    rw [← integral_eq_lintegral_of_nonneg_ae hf hfm]
    simp only [gaussianDensity, integral_const_mul]
    rw [integral_sub_right_eq_self (μ := volume) (fun a => Real.exp (-a ^ 2 / ((2 : ℝ) * v))) μ]
    simp only [div_eq_inv_mul, mul_inv_rev, mul_neg]
    simp_rw [← neg_mul]
    rw [neg_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul]
    · simp [field]
    · positivity

private theorem q19 (n : ℕ) (μ : ℝ) (v : ℝ≥0) (t : ℝ) (k : ℕ) :
    gridSum n μ v t k = ∫⁻ x, q17 n t k x ∂entryLaw n μ v := by
  unfold q17 gridSum
  rw [lintegral_finsetSum _ fun z _ => q16 t k z]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [q15, lintegral_indicator_const (q10 k z), entryLaw, q9, Measure.pi_pi]

private instance {n : ℕ} {μ : ℝ} {v : ℝ≥0} : IsProbabilityMeasure (entryLaw n μ v) := by
  unfold entryLaw
  infer_instance

private theorem q20 {n : ℕ} (t : ℝ) (x : Entry n → ℝ) :
    ∀ᶠ k : ℕ in atTop, q17 n t k x =
      (singularSum ⁻¹' Iic t).indicator (1 : (Entry n → ℝ) → ℝ≥0∞) x := by
  by_cases hx : singularSum x ≤ t
  · filter_upwards [q12 x] with k hk
    have he := (abs_le.mp (q14 k x)).2
    have hw : singularSum (corner k (q8 k x)) ≤ t + slack n k := by linarith
    simp [q18, hk, gridWeight, hw, hx]
  · have hslack : Tendsto (fun k => 2 * slack n k) atTop (𝓝 (0 : ℝ)) := by
      simpa only [slack, div_eq_mul_inv, ← mul_assoc, mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp q7).const_mul (2 * (n : ℝ) ^ 2)
    have hsmall : ∀ᶠ k : ℕ in atTop, 2 * slack n k < singularSum x - t :=
      hslack.eventually (gt_mem_nhds (sub_pos.mpr (lt_of_not_ge hx)))
    filter_upwards [q12 x, hsmall] with k hk hsmall
    have he := (abs_le.mp (q14 k x)).1
    have hw : ¬singularSum (corner k (q8 k x)) ≤ t + slack n k := by linarith
    simp [q18, hk, gridWeight, hw, hx]

private theorem q21 (n : ℕ) (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    Tendsto (gridSum n μ v t) atTop
      (𝓝 (entryLaw n μ v (singularSum ⁻¹' Iic t))) := by
  have hm := (q6 n).measurable
  rw [← lintegral_indicator_one (hm measurableSet_Iic)]
  rw [show gridSum n μ v t = _ from funext (q19 n μ v t)]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun k => Finset.measurable_fun_sum _ fun z _ => q16 t k z)
    (fun k => ae_of_all _ fun x => ?_) (by simp) (ae_of_all _ fun x => ?_)
  · rw [q18]
    by_cases hk : q8 k x ∈ grid n k
    · rw [if_pos hk, gridWeight]
      split_ifs <;> simp
    · simp [hk]
  · apply tendsto_const_nhds.congr'
    exact Filter.Eventually.mono (q20 t x) fun _ h => h.symm

end OMA.S_mo_146193

open OMA.S_mo_146193 in
theorem OMA.solution : type_of% @OMA.S_mo_146193.main := by
  intro n μ v t
  have hm := (q6 n).measurable
  rw [(q21 n μ v t).liminf_eq, measureReal_def, Measure.map_apply hm measurableSet_Iic]
