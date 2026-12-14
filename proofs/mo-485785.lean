import OMAStatements.S_mo_485785

/-
Crux (Gaussian comparison): for every finite nonempty index type ι, every two
centered Gaussian probability measures μ and ν on ι → ℝ, if for every i j : ι
the μ-expectation of (x i - x j)^2 is at most its ν-expectation, then the
μ-expectation of max_{i : ι} x i is at most its ν-expectation.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace OMA
namespace Sudakov

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private def maximum (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

private lemma le_maximum (x : ι → ℝ) (i : ι) : x i ≤ maximum x :=
  Finset.le_sup' x (Finset.mem_univ i)

private lemma maximum_attained (x : ι → ℝ) : ∃ i, maximum x = x i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨i, hi⟩

private lemma continuous_maximum : Continuous (maximum : (ι → ℝ) → ℝ) := by
  unfold maximum
  fun_prop

private lemma integrable_maximum {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {x : S → ι → ℝ} (hx : ∀ i, Integrable (fun s => x s i) μ) :
    Integrable (fun s => maximum (x s)) μ := by
  refine (integrable_finset_sum Finset.univ (fun i _ => (hx i).abs)).mono' ?_ ?_
  · exact continuous_maximum.measurable.comp_aemeasurable
      (aemeasurable_pi_lambda _ (fun i => (hx i).aemeasurable)) |>.aestronglyMeasurable
  · filter_upwards with s
    obtain ⟨i, hi⟩ := maximum_attained (x s)
    rw [Real.norm_eq_abs, hi]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (x s j)) (Finset.mem_univ i)

private def partition (β : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, Real.exp (β * x i)

private lemma partition_pos (β : ℝ) (x : ι → ℝ) : 0 < partition β x :=
  Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

private def weight (β : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (β * x i) / partition β x

private lemma weight_nonneg (β : ℝ) (x : ι → ℝ) (i : ι) : 0 ≤ weight β x i :=
  div_nonneg (Real.exp_pos _).le (partition_pos β x).le

private lemma sum_weight (β : ℝ) (x : ι → ℝ) : ∑ i, weight β x i = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self (partition_pos β x).ne'

private lemma weight_le_one (β : ℝ) (x : ι → ℝ) (i : ι) : weight β x i ≤ 1 := by
  rw [← sum_weight β x]
  exact Finset.single_le_sum (fun j _ => weight_nonneg β x j) (Finset.mem_univ i)

private lemma continuous_partition (β : ℝ) : Continuous (partition β : (ι → ℝ) → ℝ) := by
  unfold partition
  fun_prop

private lemma continuous_weight (β : ℝ) (i : ι) :
    Continuous (fun x : ι → ℝ => weight β x i) :=
  (by fun_prop : Continuous (fun x : ι → ℝ => Real.exp (β * x i))).div
    (continuous_partition β) (fun x => (partition_pos β x).ne')

private def softMax (β : ℝ) (x : ι → ℝ) : ℝ :=
  Real.log (partition β x) / β

private lemma continuous_softMax (β : ℝ) : Continuous (softMax β : (ι → ℝ) → ℝ) :=
  ((continuous_partition β).log (fun x => (partition_pos β x).ne')).div_const β

private lemma softMax_bounds {β : ℝ} (hβ : 0 < β) (x : ι → ℝ) :
    maximum x ≤ softMax β x ∧
      softMax β x ≤ maximum x + Real.log (Fintype.card ι : ℝ) / β := by
  have hp := partition_pos β x
  obtain ⟨i, hi⟩ := maximum_attained x
  have hlo : Real.exp (β * maximum x) ≤ partition β x := by
    rw [hi]
    exact Finset.single_le_sum (fun j _ => (Real.exp_pos (β * x j)).le) (Finset.mem_univ i)
  have hhi : partition β x ≤ (Fintype.card ι : ℝ) * Real.exp (β * maximum x) := by
    calc
      partition β x ≤ ∑ _j : ι, Real.exp (β * maximum x) :=
        Finset.sum_le_sum (fun j _ => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (le_maximum x j) hβ.le))
      _ = _ := by simp [nsmul_eq_mul]
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · apply (le_div_iff₀ hβ).2
    simpa [mul_comm] using Real.log_le_log (Real.exp_pos _) hlo
  · apply (div_le_iff₀ hβ).2
    have hb := Real.log_le_log hp hhi
    rw [Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp] at hb
    linarith only [hb, div_mul_cancel₀ (Real.log (Fintype.card ι : ℝ)) hβ.ne']

private lemma integrable_softMax {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] {x : S → ι → ℝ}
    (hx : ∀ i, Integrable (fun s => x s i) μ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun s => softMax β (x s)) μ := by
  refine ((integrable_maximum hx).abs.add
    (integrable_const |Real.log (Fintype.card ι : ℝ) / β|)).mono' ?_ ?_
  · exact (continuous_softMax β).measurable.comp_aemeasurable
      (aemeasurable_pi_lambda _ (fun i => (hx i).aemeasurable)) |>.aestronglyMeasurable
  · filter_upwards with s
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    have h := softMax_bounds hβ (x s)
    have h₁ := le_abs_self (maximum (x s))
    have h₂ := neg_abs_le (maximum (x s))
    have h₃ := abs_nonneg (Real.log (Fintype.card ι : ℝ) / β)
    have h₄ := le_abs_self (Real.log (Fintype.card ι : ℝ) / β)
    constructor <;> dsimp <;> linarith [h.1, h.2]

private lemma weighted_bound (β : ℝ) (x v : ι → ℝ) {R : ℝ}
    (h : ∀ i, |v i| ≤ R) : |∑ i, weight β x i * v i| ≤ R := by
  calc
    |∑ i, weight β x i * v i| ≤ ∑ i, |weight β x i * v i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, weight β x i * R := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (weight_nonneg β x i)]
      exact mul_le_mul_of_nonneg_left (h i) (weight_nonneg β x i)
    _ = R := by rw [← Finset.sum_mul, sum_weight, one_mul]

private lemma deriv_partition {x : ℝ → ι → ℝ} {v : ι → ℝ} {t β : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => partition β (x s))
      (∑ i, Real.exp (β * x t i) * (β * v i)) t := by
  unfold partition
  exact HasDerivAt.fun_sum (fun i _ => ((hx i).const_mul β).exp)

private lemma deriv_weight {x : ℝ → ι → ℝ} {v : ι → ℝ} {t β : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) (i : ι) :
    HasDerivAt (fun s => weight β (x s) i)
      (β * (weight β (x t) i * (v i - ∑ j, weight β (x t) j * v j))) t := by
  have hp := partition_pos β (x t)
  have h := ((hx i).const_mul β).exp.div (deriv_partition (β := β) hx) hp.ne'
  convert h using 1 <;> try rfl
  simp only [weight]
  have he : (∑ j, Real.exp (β * x t j) * (β * v j)) =
      β * (partition β (x t) * ∑ j, Real.exp (β * x t j) / partition β (x t) * v j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
    <;> ring
  rw [he]
  field_simp
  <;> ring

private lemma deriv_softMax {x : ℝ → ι → ℝ} {v : ι → ℝ} {t β : ℝ} (hβ : β ≠ 0)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => softMax β (x s)) (∑ i, weight β (x t) i * v i) t := by
  have hp := partition_pos β (x t)
  have h := ((deriv_partition (β := β) hx).log hp.ne').div_const β
  convert h using 1 <;> try rfl
  simp only [weight, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  <;> ring

private lemma deriv_expectation {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] {μ : Measure S} {F D : ℝ → S → ℝ} {B : S → ℝ}
    (hF : ∀ t, Continuous (F t)) (hD : ∀ t, Continuous (D t))
    (hB : Integrable B μ) (hFd : ∀ t s, HasDerivAt (fun r => F r s) (D t s) t)
    (hbound : ∀ t s, ‖D t s‖ ≤ B s) {t : ℝ} (hint : Integrable (F t) μ) :
    HasDerivAt (fun r => ∫ s, F r s ∂μ) (∫ s, D t s ∂μ) t := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall (fun r => (hF r).aestronglyMeasurable))
    hint (hD t).aestronglyMeasurable
    (Eventually.of_forall (fun s r _ => hbound r s))
    hB (Eventually.of_forall (fun s r _ => hFd r s))).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]

private def turn (t x y : ℝ) : ℝ := Real.cos t * x + Real.sin t * y

private def speed (t x y : ℝ) : ℝ := -Real.sin t * x + Real.cos t * y

private lemma deriv_turn (t x y : ℝ) :
    HasDerivAt (fun s => turn s x y) (speed t x y) t :=
  ((Real.hasDerivAt_cos t).mul_const x).add ((Real.hasDerivAt_sin t).mul_const y)

private lemma deriv_speed (t x y : ℝ) :
    HasDerivAt (fun s => speed s x y) (-turn t x y) t := by
  convert ((Real.hasDerivAt_sin t).neg.mul_const x).add
    ((Real.hasDerivAt_cos t).mul_const y) using 1 <;> try rfl
  unfold turn
  ring

private lemma abs_turn (t x y : ℝ) : |turn t x y| ≤ |x| + |y| := by
  unfold turn
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (abs_nonneg x),
    mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (abs_nonneg y)]

private lemma abs_speed (t x y : ℝ) : |speed t x y| ≤ |x| + |y| := by
  unfold speed
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg]
  nlinarith [mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (abs_nonneg x),
    mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (abs_nonneg y)]

private lemma memLp_dual_two (μ : Measure E) [IsGaussian μ] (A : E →L[ℝ] ℝ) :
    MemLp A 2 μ :=
  IsGaussian.memLp_dual μ A 2 (by simp)

private lemma integral_dual_zero (μ : Measure E) [IsGaussian μ]
    (hm : ∫ x, x ∂μ = 0) (A : E →L[ℝ] ℝ) : ∫ x, A x ∂μ = 0 := by
  rw [show (∫ x, A x ∂μ) = A (∫ x, x ∂μ) from
    A.integral_comp_comm (φ := id) IsGaussian.integrable_id, hm, map_zero]

private lemma bounded_weight_mul {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ)
    {Z : E → ι → ℝ} (hZ : Continuous Z) (β : ℝ) (i : ι) :
    Integrable (fun x => f x * weight β (Z x) i) μ := by
  refine hf.mul_bdd (c := 1) ((continuous_weight β i).comp hZ).aestronglyMeasurable ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg β (Z x) i)] using
    weight_le_one β (Z x) i

-- Rotating two independent copies gives a constant expectation whose derivative is zero.
private lemma gaussian_stein (μ : Measure E) [IsGaussian μ]
    (hm : ∫ x, x ∂μ = 0) (Z : E →L[ℝ] (ι → ℝ)) (A : E →L[ℝ] ℝ)
    (β : ℝ) (i : ι) :
    (∫ x, A x * weight β (Z x) i ∂μ) =
    ∫ x, β * weight β (Z x) i *
      ((∫ y, A y * Z y i ∂μ) - ∑ j, weight β (Z x) j * (∫ y, A y * Z y j ∂μ)) ∂μ := by
  let L (j : ι) := (ContinuousLinearMap.proj j).comp Z
  let x (t : ℝ) (z : E × E) (j : ι) := turn t (L j z.1) (L j z.2)
  let v (t : ℝ) (z : E × E) (j : ι) := speed t (L j z.1) (L j z.2)
  let F (t : ℝ) (z : E × E) := speed t (A z.1) (A z.2) * weight β (x t z) i
  let D (t : ℝ) (z : E × E) :=
    -turn t (A z.1) (A z.2) * weight β (x t z) i +
      speed t (A z.1) (A z.2) *
        (β * (weight β (x t z) i * (v t z i - ∑ j, weight β (x t z) j * v t z j)))
  let M (z : E × E) := |A z.1| + |A z.2|
  let R (z : E × E) := ∑ j, (|L j z.1| + |L j z.2|)
  let B (z : E × E) := M z + 2 * |β| * (M z * R z)
  have hX (t : ℝ) : Continuous (x t) := by unfold x turn; fun_prop
  have hV (t : ℝ) (j : ι) : Continuous (fun z => v t z j) := by unfold v speed; fun_prop
  have hW (t : ℝ) (j : ι) : Continuous (fun z => weight β (x t z) j) :=
    (continuous_weight β j).comp (hX t)
  have hF (t : ℝ) : Continuous (F t) := by
    unfold F speed
    exact (by fun_prop : Continuous (fun z : E × E =>
      -Real.sin t * A z.1 + Real.cos t * A z.2)).mul (hW t i)
  have hD (t : ℝ) : Continuous (D t) := by
    unfold D turn speed
    fun_prop
  have hM : MemLp M 2 (μ.prod μ) :=
    ((memLp_dual_two (μ.prod μ) (A.comp (ContinuousLinearMap.fst ℝ E E))).norm).add
    ((memLp_dual_two (μ.prod μ) (A.comp (ContinuousLinearMap.snd ℝ E E))).norm)
  have hR : MemLp R 2 (μ.prod μ) := by
    apply memLp_finset_sum
    intro j _
    exact ((memLp_dual_two (μ.prod μ) ((L j).comp (ContinuousLinearMap.fst ℝ E E))).norm).add
      ((memLp_dual_two (μ.prod μ) ((L j).comp (ContinuousLinearMap.snd ℝ E E))).norm)
  have hB : Integrable B (μ.prod μ) :=
    (hM.integrable (by norm_num)).add ((hM.integrable_mul hR).const_mul _)
  have hFd (t : ℝ) (z : E × E) : HasDerivAt (fun s => F s z) (D t z) t :=
    (deriv_speed t (A z.1) (A z.2)).mul
      (deriv_weight (fun j => deriv_turn t (L j z.1) (L j z.2)) i)
  have hbound (t : ℝ) (z : E × E) : ‖D t z‖ ≤ B z := by
    have hw : |weight β (x t z) i| ≤ 1 := by
      rw [abs_of_nonneg (weight_nonneg β (x t z) i)]
      exact weight_le_one β (x t z) i
    have hvel (j : ι) : |v t z j| ≤ R z := by
      refine (abs_speed t _ _).trans ?_
      exact Finset.single_le_sum (f := fun k => |L k z.1| + |L k z.2|)
        (fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
    have hdiff : |v t z i - ∑ j, weight β (x t z) j * v t z j| ≤ 2 * R z := by
      exact (abs_sub _ _).trans (by linarith [hvel i, weighted_bound β (x t z) (v t z) hvel])
    rw [Real.norm_eq_abs]
    unfold D B
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_neg]
    calc
      _ ≤ M z * 1 + M z * (|β| * (1 * (2 * R z))) := by
        gcongr
        · exact abs_turn t _ _
        · exact abs_speed t _ _
      _ = _ := by ring
  have hint : Integrable (F 0) (μ.prod μ) := by
    refine (hM.integrable (by norm_num)).mono' (hF 0).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    unfold F
    rw [abs_mul, abs_of_nonneg (weight_nonneg β (x 0 z) i)]
    exact (mul_le_mul_of_nonneg_left (weight_le_one β (x 0 z) i)
      (abs_nonneg _)).trans (by simpa using abs_speed 0 (A z.1) (A z.2))
  have invariant (t : ℝ) : (∫ z, F t z ∂μ.prod μ) = ∫ z, F 0 z ∂μ.prod μ := by
    calc
      _ = ∫ z, F 0 (ContinuousLinearMap.rotation t z) ∂μ.prod μ := by
        apply integral_congr_ae
        filter_upwards with z
        simp [F, x, L, turn, speed, ContinuousLinearMap.rotation_apply, Pi.smul_apply, smul_eq_mul]
      _ = ∫ z, F 0 z ∂(Measure.map (ContinuousLinearMap.rotation t) (μ.prod μ)) :=
        (integral_map (ContinuousLinearMap.rotation t).continuous.measurable.aemeasurable
          (hF 0).aestronglyMeasurable).symm
      _ = _ := by rw [IsGaussian.map_rotation_eq_self hm t]
  have hzero : (∫ z, D 0 z ∂μ.prod μ) = 0 := by
    have hd := deriv_expectation hF hD hB hFd hbound hint
    have he : (fun t => ∫ z, F t z ∂μ.prod μ) =
        fun _ : ℝ => ∫ z, F 0 z ∂μ.prod μ := funext invariant
    rw [he] at hd
    exact hd.unique (hasDerivAt_const _ _)
  have hdint : Integrable (D 0) (μ.prod μ) :=
    hB.mono' (hD 0).aestronglyMeasurable (Eventually.of_forall (hbound 0))
  have hinner (x₀ : E) : (∫ y, D 0 (x₀, y) ∂μ) =
      -(A x₀ * weight β (Z x₀) i) + β * weight β (Z x₀) i *
        ((∫ y, A y * Z y i ∂μ) -
          ∑ j, weight β (Z x₀) j * (∫ y, A y * Z y j ∂μ)) := by
    have hmom (j : ι) : Integrable (fun y => A y * Z y j) μ :=
      (memLp_dual_two μ A).integrable_mul (memLp_dual_two μ (L j))
    have hs (j : ι) : Integrable (fun y => weight β (Z x₀) j * (A y * Z y j)) μ :=
      (hmom j).const_mul _
    have hsum : Integrable (fun y => ∑ j, weight β (Z x₀) j * (A y * Z y j)) μ :=
      integrable_finset_sum _ (fun j _ => hs j)
    have he (y : E) : D 0 (x₀, y) =
        -(A x₀ * weight β (Z x₀) i) + (β * weight β (Z x₀) i) *
          (A y * Z y i - ∑ j, weight β (Z x₀) j * (A y * Z y j)) := by
      have hs' : A y * (∑ j, weight β (Z x₀) j * Z y j) =
          ∑ j, weight β (Z x₀) j * (A y * Z y j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp only [D, x, v, L, speed, turn, Real.sin_zero, Real.cos_zero,
        neg_zero, zero_mul, one_mul, zero_add, add_zero, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply]
      rw [← hs']
      ring
    simp_rw [he]
    have hdif : Integrable (fun y => A y * Z y i -
        ∑ j, weight β (Z x₀) j * (A y * Z y j)) μ := (hmom i).sub hsum
    rw [integral_add (integrable_const _) (hdif.const_mul _),
      integral_const_mul, integral_sub (hmom i) hsum,
      integral_finsetSum _ (fun j _ => hs j)]
    simp [integral_const_mul]
  rw [integral_prod _ hdint] at hzero
  simp_rw [hinner] at hzero
  have hleft := bounded_weight_mul (IsGaussian.integrable_dual μ A) Z.continuous β i
  have hright : Integrable (fun x₀ => β * weight β (Z x₀) i *
      ((∫ y, A y * Z y i ∂μ) -
        ∑ j, weight β (Z x₀) j * (∫ y, A y * Z y j ∂μ))) μ := by
    have hb (j : ι) := bounded_weight_mul (μ := μ) (integrable_const (∫ y, A y * Z y j ∂μ))
      Z.continuous β j
    have hsum : Integrable (fun x₀ => ∑ j, weight β (Z x₀) j * (∫ y, A y * Z y j ∂μ)) μ := by
      apply integrable_finset_sum
      intro j _
      simpa only [mul_comm] using hb j
    have h := bounded_weight_mul ((integrable_const (∫ y, A y * Z y i ∂μ)).sub hsum)
      Z.continuous β i
    simpa only [Pi.sub_apply, mul_left_comm, mul_comm, mul_assoc] using h.const_mul β
  have hneg : Integrable (fun x => -(A x * weight β (Z x) i)) μ := hleft.neg
  rw [integral_add hneg hright, integral_neg] at hzero
  linarith

private lemma integral_preserving {S T G : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure S} {ν : Measure T} {f : S → T}
    (hf : MeasurePreserving f μ ν) {g : T → G} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

private lemma centered_prod (μ ν : Measure E) [IsGaussian μ] [IsGaussian ν]
    (hμ : ∫ x, x ∂μ = 0) (hν : ∫ x, x ∂ν = 0) :
    ∫ x, x ∂μ.prod ν = 0 := by
  apply Prod.ext
  · change (ContinuousLinearMap.fst ℝ E E) (∫ x, id x ∂μ.prod ν) = 0
    rw [← (ContinuousLinearMap.fst ℝ E E).integral_comp_comm (φ := id)
      IsGaussian.integrable_id (μ := μ.prod ν)]
    exact (integral_preserving measurePreserving_fst
      IsGaussian.integrable_id.aestronglyMeasurable).trans hμ
  · change (ContinuousLinearMap.snd ℝ E E) (∫ x, id x ∂μ.prod ν) = 0
    rw [← (ContinuousLinearMap.snd ℝ E E).integral_comp_comm (φ := id)
      IsGaussian.integrable_id (μ := μ.prod ν)]
    exact (integral_preserving measurePreserving_snd
      IsGaussian.integrable_id.aestronglyMeasurable).trans hν

private lemma spin_moment (μ ν : Measure E) [IsGaussian μ] [IsGaussian ν]
    (hμ : ∫ x, x ∂μ = 0) (hν : ∫ x, x ∂ν = 0) (L : E →L[ℝ] ℝ) (t : ℝ) :
    (∫ z : E × E, speed t (L z.1) (L z.2) * turn t (L z.1) (L z.2) ∂μ.prod ν) =
      (Real.sin t * Real.cos t) * ((∫ x, (L x) ^ 2 ∂ν) - ∫ x, (L x) ^ 2 ∂μ) := by
  have hfst := memLp_dual_two (μ.prod ν) (L.comp (ContinuousLinearMap.fst ℝ E E))
  have hsnd := memLp_dual_two (μ.prod ν) (L.comp (ContinuousLinearMap.snd ℝ E E))
  have h₁ : Integrable (fun z : E × E => (L z.1) ^ 2) (μ.prod ν) := hfst.integrable_sq
  have h₂ : Integrable (fun z : E × E => (L z.2) ^ 2) (μ.prod ν) := hsnd.integrable_sq
  have h₃ : Integrable (fun z : E × E => L z.1 * L z.2) (μ.prod ν) :=
    hfst.integrable_mul hsnd
  have hd : Integrable (fun z : E × E => (L z.2) ^ 2 - (L z.1) ^ 2) (μ.prod ν) := h₂.sub h₁
  have he (z : E × E) : speed t (L z.1) (L z.2) * turn t (L z.1) (L z.2) =
      (Real.sin t * Real.cos t) * ((L z.2) ^ 2 - (L z.1) ^ 2) +
        (Real.cos t ^ 2 - Real.sin t ^ 2) * (L z.1 * L z.2) := by
    unfold speed turn
    ring
  have hcross : (∫ z : E × E, L z.1 * L z.2 ∂μ.prod ν) = 0 := by
    rw [integral_prod_mul, integral_dual_zero μ hμ L, zero_mul]
  simp_rw [he]
  rw [integral_add (hd.const_mul _) (h₃.const_mul _), integral_const_mul, integral_const_mul,
    integral_sub h₂ h₁, hcross, mul_zero, add_zero]
  rw [integral_preserving measurePreserving_snd (memLp_dual_two ν L).integrable_sq.aestronglyMeasurable,
    integral_preserving measurePreserving_fst (memLp_dual_two μ L).integrable_sq.aestronglyMeasurable]

-- Symmetrization expresses the derivative using only squared increments.
private lemma weighted_matrix_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (K : ι → ι → ℝ) (hK : ∀ i j, 0 ≤ K i i + K j j - K i j - K j i) :
    0 ≤ ∑ i, p i * (K i i - ∑ j, p j * K i j) := by
  have hswap : (∑ i, ∑ j, p i * p j * K j i) = ∑ i, ∑ j, p i * p j * K i j := by
    rw [Finset.sum_comm]
    simp only [mul_comm (p _) (p _)]
  have ha : (∑ i, ∑ j, p i * p j * K i i) = ∑ i, p i * K i i := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ j, p j * (p i * K i i) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  have hb : (∑ i, ∑ j, p i * p j * K j j) = ∑ i, p i * K i i := by
    rw [Finset.sum_comm]
    simpa only [mul_comm (p _) (p _)] using ha
  have hd : (∑ i, p i * (K i i - ∑ j, p j * K i j)) =
      (∑ i, p i * K i i) - ∑ i, ∑ j, p i * p j * K i j := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have hpos : 0 ≤ ∑ i, ∑ j, p i * p j * (K i i + K j j - K i j - K j i) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hp i) (hp j)) (hK i j)))
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hpos
  rw [ha, hb, hswap] at hpos
  rw [hd]
  linarith

private lemma soft_comparison (μ ν : Measure (ι → ℝ)) [IsGaussian μ] [IsGaussian ν]
    (hμ : ∫ x, x ∂μ = 0) (hν : ∫ x, x ∂ν = 0)
    (hc : ∀ i j, (∫ x, (x i - x j) ^ 2 ∂μ) ≤ ∫ x, (x i - x j) ^ 2 ∂ν)
    {β : ℝ} (hβ : 0 < β) : (∫ x, softMax β x ∂μ) ≤ ∫ x, softMax β x ∂ν := by
  let S := (ι → ℝ) × (ι → ℝ)
  let ρ := μ.prod ν
  let L (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let U (i : ι) := (L i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))
  let V (i : ι) := (L i).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))
  let Z (t : ℝ) : S →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi (fun i => Real.cos t • U i + Real.sin t • V i)
  let A (t : ℝ) (i : ι) : S →L[ℝ] ℝ := -Real.sin t • U i + Real.cos t • V i
  have hZ (t : ℝ) (z : S) (i : ι) : Z t z i = turn t (z.1 i) (z.2 i) := rfl
  have hA (t : ℝ) (z : S) (i : ι) : A t i z = speed t (z.1 i) (z.2 i) := rfl
  let F (t : ℝ) (z : S) := softMax β (Z t z)
  let D (t : ℝ) (z : S) := ∑ i, weight β (Z t z) i * A t i z
  let R (z : S) := ∑ i, (|z.1 i| + |z.2 i|)
  have hR : Integrable R ρ := by
    apply integrable_finset_sum
    intro i _
    exact (IsGaussian.integrable_dual ρ (U i)).abs.add
      (IsGaussian.integrable_dual ρ (V i)).abs
  have hD (t : ℝ) : Continuous (D t) := by
    unfold D
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_weight β i).comp (Z t).continuous).mul (A t i).continuous)
  have hint (t : ℝ) : Integrable (F t) ρ :=
    integrable_softMax (fun i => IsGaussian.integrable_dual ρ
      ((L i).comp (Z t))) hβ
  have hdiff (t : ℝ) : HasDerivAt (fun r => ∫ z, F r z ∂ρ) (∫ z, D t z ∂ρ) t := by
    refine deriv_expectation (fun r => (continuous_softMax β).comp (Z r).continuous)
      hD hR ?_ ?_ (hint t)
    · intro r z
      exact deriv_softMax (x := fun s => Z s z) (v := fun i => A r i z) hβ.ne'
        (fun i => by simpa only [hZ, hA] using deriv_turn r (z.1 i) (z.2 i))
    · intro r z
      rw [Real.norm_eq_abs]
      apply weighted_bound
      intro i
      rw [hA]
      exact (abs_speed r _ _).trans
        (Finset.single_le_sum (f := fun j => |z.1 j| + |z.2 j|)
          (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
  have hcenter : ∫ z : S, z ∂ρ = 0 := centered_prod μ ν hμ hν
  have hnonneg (t : ℝ) (ht : t ∈ Icc 0 (Real.pi / 2)) :
      0 ≤ ∫ z, D t z ∂ρ := by
    let K (i j : ι) := ∫ z, A t i z * Z t z j ∂ρ
    have hK (i j : ι) : 0 ≤ K i i + K j j - K i j - K j i := by
      have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc
        ⟨ht.1, ht.2.trans (by linarith [Real.pi_pos])⟩
      have hc₀ : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
        ⟨(by linarith [ht.1, Real.pi_pos]), ht.2⟩
      have hprod (i j : ι) : Integrable (fun z => A t i z * Z t z j) ρ :=
        (memLp_dual_two ρ (A t i)).integrable_mul (memLp_dual_two ρ ((L j).comp (Z t)))
      have he : (∫ z, speed t ((L i - L j) z.1) ((L i - L j) z.2) *
          turn t ((L i - L j) z.1) ((L i - L j) z.2) ∂ρ) =
          K i i + K j j - K i j - K j i := by
        have hp (z : S) : speed t ((L i - L j) z.1) ((L i - L j) z.2) *
            turn t ((L i - L j) z.1) ((L i - L j) z.2) =
            A t i z * Z t z i + A t j z * Z t z j -
              A t i z * Z t z j - A t j z * Z t z i := by
          simp only [hA, hZ, speed, turn, ContinuousLinearMap.sub_apply]
          unfold L
          simp only [ContinuousLinearMap.proj_apply]
          ring
        simp_rw [hp]
        have hh₁ : Integrable (fun z => A t i z * Z t z i + A t j z * Z t z j) ρ :=
          (hprod i i).add (hprod j j)
        have hh₂ : Integrable (fun z => A t i z * Z t z i + A t j z * Z t z j -
          A t i z * Z t z j) ρ := hh₁.sub (hprod i j)
        rw [integral_sub hh₂ (hprod j i), integral_sub hh₁ (hprod i j),
          integral_add (hprod i i) (hprod j j)]
      rw [← he, spin_moment μ ν hμ hν (L i - L j) t]
      exact mul_nonneg (mul_nonneg hs hc₀) (sub_nonneg.mpr (hc i j))
    have hi (i : ι) : Integrable (fun z => weight β (Z t z) i * A t i z) ρ := by
      simpa only [mul_comm] using bounded_weight_mul (IsGaussian.integrable_dual ρ (A t i))
        (Z t).continuous β i
    unfold D
    rw [integral_finsetSum _ (fun i _ => hi i)]
    have hs (i : ι) : (∫ z, weight β (Z t z) i * A t i z ∂ρ) =
        ∫ z, β * weight β (Z t z) i *
          (K i i - ∑ j, weight β (Z t z) j * K i j) ∂ρ := by
      calc
        _ = ∫ z, A t i z * weight β (Z t z) i ∂ρ := by
          apply integral_congr_ae
          filter_upwards with z
          exact mul_comm _ _
        _ = _ := gaussian_stein ρ hcenter (Z t) (A t i) β i
    have hsum : (∑ i, ∫ z, weight β (Z t z) i * A t i z ∂ρ) =
        ∑ i, ∫ z, β * weight β (Z t z) i *
          (K i i - ∑ j, weight β (Z t z) j * K i j) ∂ρ :=
      Finset.sum_congr rfl (fun i _ => hs i)
    change 0 ≤ ∑ i, ∫ z, weight β (Z t z) i * A t i z ∂ρ
    rw [hsum]
    have hterm (i : ι) : Integrable (fun z => β * weight β (Z t z) i *
        (K i i - ∑ j, weight β (Z t z) j * K i j)) ρ := by
      have hw (j : ι) : Integrable (fun z => weight β (Z t z) j * K i j) ρ := by
        simpa only [mul_comm] using bounded_weight_mul (μ := ρ) (integrable_const (K i j))
          (Z t).continuous β j
      have hh := bounded_weight_mul ((integrable_const (K i i)).sub
        (integrable_finset_sum Finset.univ (fun j _ => hw j))) (Z t).continuous β i
      simpa only [Pi.sub_apply, mul_assoc, mul_comm, mul_left_comm] using hh.const_mul β
    rw [← integral_finsetSum _ (fun i _ => hterm i)]
    apply integral_nonneg
    intro z
    change 0 ≤ ∑ i, β * weight β (Z t z) i *
      (K i i - ∑ j, weight β (Z t z) j * K i j)
    rw [show (∑ i, β * weight β (Z t z) i *
        (K i i - ∑ j, weight β (Z t z) j * K i j)) =
        β * (∑ i, weight β (Z t z) i * (K i i - ∑ j, weight β (Z t z) j * K i j)) by
      simp only [Finset.mul_sum, mul_assoc]]
    exact mul_nonneg hβ.le (weighted_matrix_nonneg _ (weight_nonneg β (Z t z))
      (sum_weight β (Z t z)) K hK)
  have hm : MonotoneOn (fun t => ∫ z, F t z ∂ρ) (Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hdiff t).continuousAt.continuousWithinAt)
      (fun t _ => (hdiff t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hdiff t).deriv]
    exact hnonneg t (interior_subset ht)
  have hp : 0 ≤ Real.pi / 2 := by positivity
  have hb := hm (show 0 ∈ Icc 0 (Real.pi / 2) from ⟨le_rfl, hp⟩)
    (show Real.pi / 2 ∈ Icc 0 (Real.pi / 2) from ⟨hp, le_rfl⟩) hp
  have hz0 (z : S) : Z 0 z = z.1 := by
    ext i
    simp [hZ, turn]
  have hz1 (z : S) : Z (Real.pi / 2) z = z.2 := by
    ext i
    simp [hZ, turn]
  simp only [F, hz0, hz1] at hb
  rw [integral_preserving measurePreserving_fst (continuous_softMax β).aestronglyMeasurable,
    integral_preserving measurePreserving_snd (continuous_softMax β).aestronglyMeasurable] at hb
  exact hb

private lemma gaussian_comparison (μ ν : Measure (ι → ℝ)) [IsGaussian μ] [IsGaussian ν]
    (hμ : ∫ x, x ∂μ = 0) (hν : ∫ x, x ∂ν = 0)
    (hc : ∀ i j, (∫ x, (x i - x j) ^ 2 ∂μ) ≤ ∫ x, (x i - x j) ^ 2 ∂ν) :
    (∫ x, maximum x ∂μ) ≤ ∫ x, maximum x ∂ν := by
  have hμi (i : ι) : Integrable (fun x : ι → ℝ => x i) μ :=
    IsGaussian.integrable_dual μ (ContinuousLinearMap.proj i)
  have hνi (i : ι) : Integrable (fun x : ι → ℝ => x i) ν :=
    IsGaussian.integrable_dual ν (ContinuousLinearMap.proj i)
  by_contra! h
  let m := (∫ x, maximum x ∂μ)
  let k := (∫ x, maximum x ∂ν)
  let b := Real.log (Fintype.card ι : ℝ)
  let β := (b + 1) / (m - k)
  have hg : 0 < m - k := sub_pos.mpr h
  have hb : 0 ≤ b := Real.log_natCast_nonneg _
  have hβ : 0 < β := div_pos (by linarith) hg
  have hl : m ≤ ∫ x, softMax β x ∂μ :=
    integral_mono (integrable_maximum hμi) (integrable_softMax hμi hβ)
      (fun x => (softMax_bounds hβ x).1)
  have hr : (∫ x, softMax β x ∂ν) ≤ k + b / β := by
    have h₀ := integral_mono (integrable_softMax hνi hβ)
      ((integrable_maximum hνi).add (integrable_const (b / β)))
      (fun x => (softMax_bounds hβ x).2)
    simp only [Pi.add_apply] at h₀
    rw [integral_add (integrable_maximum hνi) (integrable_const (b / β))] at h₀
    simpa [k] using h₀
  have hc' := hl.trans ((soft_comparison μ ν hμ hν hc hβ).trans hr)
  have hbad : m - k ≤ b / β := by linarith
  have hmul := (le_div_iff₀ hβ).mp hbad
  have he : (m - k) * β = b + 1 := by
    change (m - k) * ((b + 1) / (m - k)) = b + 1
    field_simp
  rw [he] at hmul
  linarith

private def standardNormal : Measure ℝ := gaussianReal 0 1

private instance : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance

private def normalPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ => standardNormal)

private instance : IsGaussian (normalPi ι) := by
  apply (isGaussian_map_equiv_iff (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm).mp
  change IsGaussian (Measure.map (WithLp.toLp 2) (Measure.pi (fun _ : ι => gaussianReal 0 1)))
  rw [map_pi_eq_stdGaussian]
  infer_instance

private lemma normal_coord_mean (i : ι) : (∫ x, x i ∂normalPi ι) = 0 := by
  exact (integral_preserving (measurePreserving_eval (fun _ : ι => standardNormal) i)
    continuous_id.aestronglyMeasurable).trans integral_id_gaussianReal

private lemma normal_mean : (∫ x, x ∂normalPi ι) = 0 := by
  funext i
  change (ContinuousLinearMap.proj (R := ℝ) i) (∫ x : ι → ℝ, id x ∂normalPi ι) = 0
  rw [← (ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm (φ := id)
    (IsGaussian.integrable_id (μ := normalPi ι))]
  exact normal_coord_mean i

private lemma normal_increment {i j : ι} (hij : i ≠ j) :
    (∫ x, (x i - x j) ^ 2 ∂normalPi ι) = 2 := by
  let Q := normalPi ι
  let f (i : ι) (x : ι → ℝ) := x i
  have hlp (i : ι) : MemLp (f i) 2 Q := memLp_dual_two Q (ContinuousLinearMap.proj i)
  have hvar (i : ι) : Var[f i; Q] = 1 := by
    have hmap := (measurePreserving_eval (fun _ : ι => standardNormal) i).map_eq
    have h := variance_map (X := id) (μ := Q) (Y := f i)
      aemeasurable_id (continuous_apply i).measurable.aemeasurable
    change Measure.map (f i) Q = standardNormal at hmap
    rw [hmap] at h
    exact h.symm.trans (by exact variance_id_gaussianReal)
  have hind : iIndepFun f Q :=
    iIndepFun_pi (X := fun _ : ι => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
  have hcov := (hind.indepFun hij).covariance_eq_zero (hlp i) (hlp j)
  have hsub := variance_fun_sub (hlp i) (hlp j)
  rw [hvar, hvar, hcov] at hsub
  have hmean : (∫ x, f i x - f j x ∂Q) = 0 := by
    rw [integral_sub ((hlp i).integrable (by norm_num)) ((hlp j).integrable (by norm_num))]
    exact sub_eq_zero.mpr ((normal_coord_mean i).trans (normal_coord_mean j).symm)
  have he := variance_eq_sub ((hlp i).sub (hlp j))
  simp only [Pi.sub_apply, Pi.pow_apply, hmean, zero_pow (by decide : 2 ≠ 0), sub_zero] at he
  change Var[(fun x => f i x - f j x); Q] = _ at he
  rw [hsub] at he
  linarith

private def normalDensityFactor : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

private def normalTailConst : ℝ := normalDensityFactor * Real.exp (-1)

private def normalLeftMass : ℝ := standardNormal.real (Iic 0)

private lemma density_factor_pos : 0 < normalDensityFactor := by
  unfold normalDensityFactor
  positivity

private lemma tail_const_pos : 0 < normalTailConst :=
  mul_pos density_factor_pos (Real.exp_pos _)

private lemma normal_unit_interval (l R : ℝ) (hR : 0 ≤ R)
    (h : ∀ x ∈ Icc l (l + 1), |x| ≤ R) :
    normalDensityFactor * Real.exp (-(R ^ 2) / 2) ≤
      standardNormal.real (Icc l (l + 1)) := by
  let b := normalDensityFactor * Real.exp (-(R ^ 2) / 2)
  have hpdf (x : ℝ) : gaussianPDFReal 0 1 x =
      normalDensityFactor * Real.exp (-(x ^ 2) / 2) := by
    simp [gaussianPDFReal_def, normalDensityFactor]
  have hle (x : ℝ) (hx : x ∈ Icc l (l + 1)) : b ≤ gaussianPDFReal 0 1 x := by
    have hs : x ^ 2 ≤ R ^ 2 := by
      calc
        x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h x hx) _
    rw [hpdf]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) density_factor_pos.le
  have hv : volume.real (Icc l (l + 1)) = 1 := by
    rw [measureReal_def, Real.volume_Icc, show l + 1 - l = 1 by ring, ENNReal.ofReal_one,
      ENNReal.toReal_one]
  have hdom := setIntegral_mono_on
    (μ := volume) (integrableOn_const (by rw [Real.volume_Icc]; finiteness))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hle
  rw [setIntegral_const, hv, one_smul] at hdom
  unfold standardNormal
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal (le_trans (by exact (mul_pos density_factor_pos (Real.exp_pos _)).le) hdom)]
  exact hdom

private lemma left_mass_pos : 0 < normalLeftMass := by
  have h := normal_unit_interval (-1) 1 (by norm_num) (by
    intro x hx
    exact abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩)
  refine (mul_pos density_factor_pos (Real.exp_pos _)).trans_le
    (h.trans (measureReal_mono ?_))
  intro x hx
  exact le_trans hx.2 (by norm_num)

private lemma normal_tail_bound (n : ℕ) (hn : 0 < n) :
    normalTailConst / (n : ℝ) ≤ standardNormal.real (Ici (Real.sqrt (Real.log (n : ℝ)))) := by
  let t := Real.sqrt (Real.log (n : ℝ))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hsq : t ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt (Real.log_natCast_nonneg _)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hbd := normal_unit_interval t (t + 1) (by positivity) (by
    intro x hx
    rw [abs_of_nonneg (ht.trans hx.1)]
    exact hx.2)
  calc
    normalTailConst / (n : ℝ) = normalDensityFactor *
        Real.exp (-(Real.log (n : ℝ) + 1)) := by
      rw [show -(Real.log (n : ℝ) + 1) = -Real.log (n : ℝ) + -1 by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log hn']
      unfold normalTailConst
      ring
    _ ≤ normalDensityFactor * Real.exp (-((t + 1) ^ 2) / 2) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) density_factor_pos.le
      nlinarith only [hsq, sq_nonneg (t - 1)]
    _ ≤ standardNormal.real (Icc t (t + 1)) := hbd
    _ ≤ standardNormal.real (Ici t) := measureReal_mono (fun _ hx => hx.1)

private def normalMaxConst : ℝ := normalLeftMass * (normalTailConst / (2 + normalTailConst))

private lemma normalMaxConst_pos : 0 < normalMaxConst :=
  mul_pos left_mass_pos (div_pos tail_const_pos (by linarith [tail_const_pos]))

private lemma normal_max_lower :
    normalMaxConst * Real.sqrt (Real.log (Fintype.card ι : ℝ)) ≤
      ∫ x, maximum x ∂normalPi ι := by
  classical
  let Q := normalPi ι
  let i₀ := Classical.choice (inferInstance : Nonempty ι)
  let n := Fintype.card ι
  let t := Real.sqrt (Real.log (n : ℝ))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hn : 0 < n := Fintype.card_pos
  have hcoord (i : ι) : Integrable (fun x : ι → ℝ => x i) Q :=
    IsGaussian.integrable_dual Q (ContinuousLinearMap.proj i)
  have hm := integrable_maximum hcoord
  have hnonneg : 0 ≤ (∫ x, maximum x ∂Q) := by
    rw [← normal_coord_mean i₀]
    exact integral_mono (hcoord i₀) hm (fun x => le_maximum x i₀)
  change normalMaxConst * t ≤ ∫ x, maximum x ∂Q
  by_cases h₁ : n = 1
  · simpa [t, h₁] using hnonneg
  let p := standardNormal.real (Ici t)
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hp₂ : normalTailConst / (n : ℝ) ≤ p := normal_tail_bound n hn
  have hn₂ : 2 ≤ n := by omega
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn₂' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₂
    linarith
  have hkp : normalTailConst / 2 ≤ ((n - 1 : ℕ) : ℝ) * p := by
    have he : normalTailConst ≤ (n : ℝ) * p := by
      simpa [mul_comm] using (div_le_iff₀ hn₀).mp hp₂
    nlinarith only [he, mul_le_mul_of_nonneg_right hk hp]
  have hpow₀ : 0 ≤ (1 - p) ^ (n - 1) := pow_nonneg (sub_nonneg.mpr hp₁) _
  have hpow : (1 - p) ^ (n - 1) * (1 + normalTailConst / 2) ≤ 1 := by
    calc
      _ ≤ (1 - p) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * p) :=
        mul_le_mul_of_nonneg_left (by linarith) hpow₀
      _ ≤ (1 - p) ^ (n - 1) * (1 + p) ^ (n - 1) :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) _) hpow₀
      _ = ((1 - p) * (1 + p)) ^ (n - 1) := by rw [mul_pow]
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hp₁) (by linarith))
        (by nlinarith [sq_nonneg p])
  have hprob : normalTailConst / (2 + normalTailConst) ≤ 1 - (1 - p) ^ (n - 1) := by
    apply (div_le_iff₀ (by linarith [tail_const_pos] : 0 < 2 + normalTailConst)).mpr
    nlinarith only [hpow]
  -- On G, the maximum exceeds the first coordinate by at least t.
  let A : Set (ι → ℝ) := (fun x => x i₀) ⁻¹' Iic 0
  let bands (i : ι) : Set ℝ := if i = i₀ then Iic 0 else Iio t
  let B : Set (ι → ℝ) := univ.pi bands
  let G : Set (ι → ℝ) := A \ B
  have hA : MeasurableSet A := measurableSet_Iic.preimage (by fun_prop)
  have hB : MeasurableSet B := (measurableSet_pi Set.countable_univ).2 (Or.inl (by
    intro i _
    by_cases hi : i = i₀ <;> simp [bands, hi, measurableSet_Iic, measurableSet_Iio]))
  have hBA : B ⊆ A := by
    intro x hx
    simpa [bands, A] using (Set.mem_pi.mp hx) i₀ (Set.mem_univ i₀)
  have hG : MeasurableSet G := hA.diff hB
  have hMA : Q.real A = normalLeftMass :=
    (measurePreserving_eval (fun _ : ι => standardNormal) i₀).measureReal_preimage
      measurableSet_Iic.nullMeasurableSet
  have hcomp : standardNormal.real (Iio t) = 1 - p := by
    rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]
  have hMB : Q.real B = (1 - p) ^ (n - 1) * normalLeftMass := by
    change (Measure.pi (fun _ : ι => standardNormal)).real (univ.pi bands) = _
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀)]
    change (∏ j ∈ Finset.univ.erase i₀, standardNormal.real (bands j)) *
      standardNormal.real (bands i₀) = _
    have he : (∏ j ∈ Finset.univ.erase i₀, standardNormal.real (bands j)) =
        ∏ _j ∈ Finset.univ.erase i₀, (1 - p) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [bands, (Finset.mem_erase.mp hj).1, hcomp]
    rw [he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
    simp [bands, n, normalLeftMass]
  have hMG : normalMaxConst ≤ Q.real G := by
    rw [show G = A \ B from rfl, measureReal_diff hBA hB, hMA, hMB]
    unfold normalMaxConst
    nlinarith only [mul_le_mul_of_nonneg_left hprob left_mass_pos.le]
  have hgpt (x : ι → ℝ) : G.indicator (fun _ => t) x ≤ maximum x - x i₀ := by
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx]
      have hx₀ : x i₀ ≤ 0 := hx.1
      have hxB : x ∉ B := hx.2
      have hex : ∃ j, t ≤ x j := by
        by_contra! hn'
        apply hxB
        apply Set.mem_pi.mpr
        intro j _
        by_cases hj : j = i₀
        · simpa [bands, hj] using (show x j ≤ 0 by simpa [hj] using hx₀)
        · simpa [bands, hj] using hn' j
      obtain ⟨j, hj⟩ := hex
      linarith [le_maximum x j]
    · rw [indicator_of_notMem hx]
      exact sub_nonneg.mpr (le_maximum x i₀)
  have hh := integral_mono
    ((integrable_indicator_iff hG).2 (integrable_const t).integrableOn)
    (hm.sub (hcoord i₀)) hgpt
  simp only [Pi.sub_apply] at hh
  rw [integral_indicator hG, setIntegral_const, smul_eq_mul, integral_sub hm (hcoord i₀),
    normal_coord_mean i₀, sub_zero] at hh
  exact (mul_le_mul_of_nonneg_right hMG ht).trans hh

private lemma maximum_smul (r : ℝ) (hr : 0 ≤ r) (x : ι → ℝ) :
    maximum (r • x) = r * maximum x := by
  obtain ⟨i, hi⟩ := maximum_attained x
  obtain ⟨j, hj⟩ := maximum_attained (r • x)
  apply le_antisymm
  · rw [hj]
    exact mul_le_mul_of_nonneg_left (le_maximum x j) hr
  · rw [hi]
    exact le_maximum (r • x) i

end
end Sudakov
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_485785.main := by
  open Sudakov in
  exact by
    refine ⟨normalMaxConst / Real.sqrt 2, div_pos normalMaxConst_pos (by positivity), ?_⟩
    intro n hn Ω _ P _ X hX hzero a ha hsep
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let r := a / Real.sqrt 2
    have hr : 0 < r := div_pos ha (by positivity)
    let Q := normalPi (Fin n)
    let e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      r • ContinuousLinearMap.id ℝ (Fin n → ℝ)
    let μ := Measure.map e Q
    let ν := Measure.map X P
    letI : IsGaussian μ := ((IsGaussian.hasGaussianLaw_id (μ := Q)).map e).isGaussian_map
    letI : IsGaussian ν := hX.isGaussian_map
    have hμ : ∫ x, x ∂μ = 0 := by
      change (∫ x, id x ∂Measure.map e Q) = 0
      rw [integral_map e.continuous.measurable.aemeasurable continuous_id.aestronglyMeasurable]
      change (∫ x, e x ∂Q) = 0
      rw [show (∫ x, e x ∂Q) = e (∫ x, x ∂Q) from
        e.integral_comp_comm (φ := id) IsGaussian.integrable_id, normal_mean, map_zero]
    have hν : ∫ x, x ∂ν = 0 := by
      funext i
      change (ContinuousLinearMap.proj (R := ℝ) i) (∫ x, id x ∂ν) = 0
      rw [← (ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm (φ := id)
        (IsGaussian.integrable_id (μ := ν))]
      exact (integral_map hX.aemeasurable ((continuous_apply i).aestronglyMeasurable)).trans (hzero i)
    have hsep' (i j : Fin n) :
        (∫ x, (x i - x j) ^ 2 ∂μ) ≤ ∫ x, (x i - x j) ^ 2 ∂ν := by
      by_cases hij : i = j
      · subst j
        simp
      have hc : Continuous (fun x : Fin n → ℝ => (x i - x j) ^ 2) := by fun_prop
      change (∫ x, (x i - x j) ^ 2 ∂Measure.map e Q) ≤
        ∫ x, (x i - x j) ^ 2 ∂Measure.map X P
      rw [integral_map e.continuous.measurable.aemeasurable hc.aestronglyMeasurable,
        integral_map hX.aemeasurable hc.aestronglyMeasurable]
      have he (x : Fin n → ℝ) : (e x i - e x j) ^ 2 = r ^ 2 * (x i - x j) ^ 2 := by
        change (r * x i - r * x j) ^ 2 = _
        ring
      simp_rw [he]
      rw [integral_const_mul, normal_increment hij]
      have htw : r ^ 2 * 2 = a ^ 2 := by
        unfold r
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [htw]
      exact hsep i j hij
    have hcomparison := gaussian_comparison μ ν hμ hν hsep'
    have hscale : (∫ x, maximum x ∂μ) = r * (∫ x, maximum x ∂Q) := by
      change (∫ x, maximum x ∂Measure.map e Q) = _
      rw [integral_map e.continuous.measurable.aemeasurable continuous_maximum.aestronglyMeasurable]
      change (∫ x, maximum (r • x) ∂Q) = _
      simp_rw [maximum_smul r hr.le, integral_const_mul]
    have htarget : (∫ x, maximum x ∂ν) = ∫ ω, maximum (X ω) ∂P :=
      integral_map hX.aemeasurable continuous_maximum.aestronglyMeasurable
    rw [hscale, htarget] at hcomparison
    change normalMaxConst / Real.sqrt 2 * a * Real.sqrt (Real.log (n : ℝ)) ≤
      ∫ ω, maximum (X ω) ∂P
    have hnormal : normalMaxConst * Real.sqrt (Real.log (n : ℝ)) ≤ ∫ x, maximum x ∂Q := by
      simpa only [Fintype.card_fin] using (normal_max_lower (ι := Fin n))
    calc
      _ = r * (normalMaxConst * Real.sqrt (Real.log (n : ℝ))) := by
        unfold r
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hnormal hr.le).trans hcomparison

