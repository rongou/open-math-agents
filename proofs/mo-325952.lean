import OMAStatements.S_mo_325952

namespace GaussianTranslation

open OMA.S_mo_325952 Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

lemma q0 {n : ℕ} (c : Vec n) : Continuous (dot c) := by
  unfold dot
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma q1 {n : ℕ} (c : Vec n) (β : ℝ) :
    MeasurableSet (lowerHalfspace c β) :=
  (isClosed_Iic.preimage (q0 c).neg).measurableSet

lemma q2 (n : ℕ) (x : Vec n) :
    density n x = (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-dot x x / 2) := by
  simp only [density, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  simp only [dot, sq, ← Finset.sum_neg_distrib, Finset.sum_div]

lemma q3 (n : ℕ) (x : Vec n) : 0 ≤ density n x :=
  Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)

lemma q4 (n : ℕ) : Measurable (fun x => ENNReal.ofReal (density n x)) := by
  apply Measurable.ennreal_ofReal
  have h : (fun x => density n x) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(∑ i : Fin n, x i * x i) / 2) := by
    funext x
    exact q2 n x
  change Measurable (fun x => density n x)
  rw [h]
  fun_prop

instance gaussian_probability (n : ℕ) : IsProbabilityMeasure (gaussian n) := by
  constructor
  rw [gaussian, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (density n) (volume : Measure (Vec n)) := by
    exact Integrable.fintype_prod (f := fun _ : Fin n => gaussianPDFReal 0 1)
      (fun _ => integrable_gaussianPDFReal 0 1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (q3 n))]
  simp [density, integral_fintype_prod_volume_eq_prod, integral_gaussianPDFReal_eq_one]

noncomputable def q5 {n : ℕ} (c x : Vec n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-dot c x - dot c c / 2))

lemma q6 {n : ℕ} (c : Vec n) : Measurable (q5 c) := by
  unfold q5
  refine Measurable.ennreal_ofReal ((Real.continuous_exp.comp ?_).measurable)
  exact (q0 c).neg.sub continuous_const

lemma q7 {n : ℕ} (c x : Vec n) :
    -dot (c + x) (c + x) / 2 = -dot x x / 2 + (-dot c x - dot c c / 2) := by
  have hexp :
      dot (c + x) (c + x) = dot x x + 2 * dot c x + dot c c := by
    unfold dot
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  rw [hexp]
  ring

lemma q8 {n : ℕ} (c x : Vec n) :
    ENNReal.ofReal (density n (c + x)) =
      ENNReal.ofReal (density n x) * q5 c x := by
  rw [q5, ← ENNReal.ofReal_mul (q3 n x), q2, q2,
    q7, Real.exp_add, mul_assoc]

lemma q9 {n : ℕ} (c : Vec n) {A : Set (Vec n)} (hA : MeasurableSet A) :
    gaussian n (shiftSet c A) = ((gaussian n).withDensity (q5 c)) A := by
  have he := (MeasurableEquiv.addLeft c).measurableEmbedding
  have hT : MeasurableSet (shiftSet c A) := he.measurableSet_image.2 hA
  rw [withDensity_apply _ hA]
  conv_rhs => rw [gaussian, setLIntegral_withDensity_eq_setLIntegral_mul _
      (q4 n) (q6 c) hA]
  rw [gaussian, withDensity_apply _ hT]
  calc
    _ = ∫⁻ x in A, ENNReal.ofReal (density n (c + x)) ∂volume :=
      ((measurePreserving_add_left volume c).setLIntegral_comp_emb he _ A).symm
    _ = _ := by simp only [Pi.mul_apply, q8]

lemma q10 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ≥0∞} {τ : ℝ≥0∞} {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : μ A ≤ μ B)
    (hlo : ∀ x ∈ A \ B, f x ≤ τ) (hhi : ∀ x ∈ B \ A, τ ≤ f x) :
    (μ.withDensity f) A ≤ (μ.withDensity f) B := by
  have hmass : μ (A \ B) ≤ μ (B \ A) := by
    apply ENNReal.le_of_add_le_add_left (measure_ne_top μ (A ∩ B))
    rw [measure_inter_add_sdiff A hB, Set.inter_comm A B, measure_inter_add_sdiff B hA]
    exact hAB
  let ν := μ.withDensity f
  have hdiff : ν (A \ B) ≤ ν (B \ A) := by
    dsimp only [ν]
    rw [withDensity_apply _ (hA.diff hB), withDensity_apply _ (hB.diff hA)]
    calc
      _ ≤ ∫⁻ _ in A \ B, τ ∂μ := setLIntegral_mono' (hA.diff hB) hlo
      _ ≤ ∫⁻ _ in B \ A, τ ∂μ := by
        simp only [lintegral_const, Measure.restrict_apply_univ]
        gcongr
      _ ≤ _ := setLIntegral_mono' (hB.diff hA) hhi
  rw [← measure_inter_add_sdiff A hB, ← measure_inter_add_sdiff B hA, Set.inter_comm B A]
  exact add_le_add le_rfl hdiff

end GaussianTranslation

open GaussianTranslation OMA.S_mo_325952 Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_325952.main := by
  intro n A hA c β
  dsimp only
  let H := lowerHalfspace c β
  let τ := ENNReal.ofReal (Real.exp (β - dot c c / 2))
  have hH := q1 c β
  have hlo (x : Vec n) (hx : x ∈ H) : q5 c x ≤ τ :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_sub_right hx _))
  have hhi (x : Vec n) (hx : x ∈ Hᶜ) : τ ≤ q5 c x := by
    have hx' : ¬ -dot c x ≤ β := hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_sub_right (le_of_not_ge hx') _))
  constructor
  · intro hm
    rw [q9 c hH, q9 c hA]
    exact q10 (gaussian n) hH hA hm
      (fun x hx => hlo x hx.1) (fun x hx => hhi x hx.2)
  · intro hm
    rw [q9 c hA, q9 c hH.compl]
    exact q10 (gaussian n) hA hH.compl hm
      (fun x hx => hlo x (not_not.mp hx.2)) (fun x hx => hhi x hx.1)
