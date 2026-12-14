import OMAStatements.S_arxiv_2103_05400

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal
open OMA.S_arxiv_2103_05400

namespace GMRefutation
noncomputable section


def aux : Measure ℝ := volume.restrict (Ioo 0 1)

instance aux_prob : IsProbabilityMeasure aux where
  measure_univ := by simp [aux, Real.volume_Ioo]

def amplitude (z : ℝ) : ℝ := |z⁻¹|

theorem heavy_quadratic (a b c : ℝ) (ha : a ≠ 0) :
    ¬ Integrable (fun z => (a * amplitude z ^ 2 + b * amplitude z + c) ^ 2) aux := by
  intro h
  have h1 : Integrable (fun z => a * amplitude z ^ 2 + b * amplitude z + c) aux := by
    have hm : Measurable (fun z => a * amplitude z ^ 2 + b * amplitude z + c) := by
      unfold amplitude
      fun_prop
    exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 h).integrable (by norm_num)
  have h2 := h1.bdd_mul (f := fun z : ℝ => z) (c := 1)
    measurable_id.aestronglyMeasurable
      ((ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo).mono
        fun z hz => by simpa [Real.norm_eq_abs, abs_of_pos hz.1] using hz.2.le)
  have h3 : Integrable (fun z : ℝ => b + c * z) aux := by
    apply IntegrableOn.mono_set (s := Ioo (0 : ℝ) 1) (t := Icc 0 1) _ Ioo_subset_Icc_self
    exact (by fun_prop : Continuous (fun z : ℝ => b + c * z)).continuousOn.integrableOn_compact isCompact_Icc
  have h4 : Integrable (fun z : ℝ => a * z⁻¹) aux := by
    refine (h2.sub h3).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo] with z hz
    have hz0 : z ≠ 0 := ne_of_gt hz.1
    change z * (a * |z⁻¹| ^ 2 + b * |z⁻¹| + c) - (b + c * z) = a * z⁻¹
    rw [abs_of_pos (inv_pos.mpr hz.1)]
    field_simp
    <;> ring
  have h5 := (integrable_const_mul_iff (μ := aux) (IsUnit.mk0 _ ha) (fun z : ℝ => z⁻¹)).1 h4
  have h6 : IntegrableOn (fun z : ℝ => z ^ (-1 : ℝ)) (Ioo 0 1) := by
    simpa [Real.rpow_neg_one, IntegrableOn, aux] using h5
  exact (by norm_num : ¬ (-1 : ℝ) < -1)
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).1 h6)

theorem integral_quadratic_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : ℝ) (ha : a ≠ 0) (b c : Ω → ℝ) :
    ∫ ω, (a * amplitude ω.2 ^ 2 + b ω.1 * amplitude ω.2 + c ω.1) ^ 2 ∂μ.prod aux = 0 := by
  apply integral_undef
  intro h
  obtain ⟨ω, hω⟩ := h.prod_right_ae.exists
  exact heavy_quadratic a (b ω) (c ω) ha hω


def profile (x : ℝ × ℝ) : ℝ := Real.exp ((x.1 + x.2) / 2)

theorem profile_pos (x : ℝ × ℝ) : 0 < profile x := Real.exp_pos _

theorem continuous_profile : Continuous profile := by unfold profile; fun_prop

theorem continuous_eigenfun (k : ℕ × ℕ) : Continuous (neumannEigenfun k) := by
  unfold neumannEigenfun
  fun_prop

theorem continuous_integrableOn_square {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f square2D volume := by
  apply (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
  exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem exp_cos_mode_ne_zero (n : ℕ) :
    (∫ x in Ioo (0 : ℝ) 1, Real.exp x * Real.cos ((n : ℝ) * Real.pi * x)) ≠ 0 := by
  let a : ℝ := (n : ℝ) * Real.pi
  let F : ℝ → ℝ := fun x => Real.exp x * (Real.cos (a * x) + a * Real.sin (a * x))
  have dF (x : ℝ) : HasDerivAt F ((1 + a^2) * (Real.exp x * Real.cos (a*x))) x := by
    have h := (Real.hasDerivAt_exp x).mul
      (((Real.hasDerivAt_cos (a*x)).comp x ((hasDerivAt_id x).const_mul a)).add
        (((Real.hasDerivAt_sin (a*x)).comp x ((hasDerivAt_id x).const_mul a)).const_mul a))
    have h' : HasDerivAt F
        (Real.exp x * (Real.cos (a*x) + a * Real.sin (a*x)) +
          Real.exp x * (-Real.sin (a*x) * (a*1) + a * (Real.cos (a*x) * (a*1)))) x := h
    rwa [show Real.exp x * (Real.cos (a*x) + a * Real.sin (a*x)) +
        Real.exp x * (-Real.sin (a*x) * (a*1) + a * (Real.cos (a*x) * (a*1))) =
        (1+a^2) * (Real.exp x * Real.cos (a*x)) by ring] at h'
  have e : (∫ x in (0 : ℝ)..1, (1 + a ^ 2) * (Real.exp x * Real.cos (a*x))) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dF x)
      ((by fun_prop : Continuous (fun x : ℝ => (1 + a ^ 2) * (Real.exp x * Real.cos (a*x)))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc] at e
  intro hz
  change (∫ x in Ioo (0 : ℝ) 1, Real.exp x * Real.cos (a*x)) = 0 at hz
  rw [hz, mul_zero] at e
  have he : Real.exp 1 * (-1 : ℝ)^n = 1 := by
    have h := sub_eq_zero.mp e.symm
    simpa [F, a, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi] using h
  have hm := congrArg abs he
  simp [abs_mul, abs_pow, abs_of_pos (Real.exp_pos (1 : ℝ))] at hm

theorem quad_mode_ne_zero (k : ℕ × ℕ) : modeCoeff (fun x => profile x ^ 2) k ≠ 0 := by
  have hn (j : ℕ) : neumannNorm1D j ≠ 0 := by
    unfold neumannNorm1D
    split <;> positivity
  let g (n : ℕ) (x : ℝ) := neumannNorm1D n * (Real.exp x * Real.cos ((n : ℝ) * Real.pi * x))
  have hfun : (fun x => profile x ^ 2 * neumannEigenfun k x) =
      fun x => g k.1 x.1 * g k.2 x.2 := by
    funext x
    have h : profile x ^ 2 = Real.exp x.1 * Real.exp x.2 := by
      rw [pow_two, profile, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h]
    unfold neumannEigenfun g
    ring
  unfold modeCoeff square2D
  rw [hfun, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul]
  simp only [g, integral_const_mul]
  exact mul_ne_zero (mul_ne_zero (hn _) (exp_cos_mode_ne_zero _))
    (mul_ne_zero (hn _) (exp_cos_mode_ne_zero _))

private def major (n : ℕ) : ℝ := (((n+1 : ℕ) : ℝ)^2)⁻¹

private theorem major_summable : Summable major := by
  unfold major
  exact (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ)^2)⁻¹) 1).2
    (Real.summable_nat_pow_inv.2 (by decide))

private theorem major_nonneg (n : ℕ) : 0 ≤ major n := by unfold major; positivity

private theorem major_prod_summable : Summable (fun k : ℕ × ℕ => major k.1 * major k.2) := by
  apply (summable_prod_of_nonneg (fun k => mul_nonneg (major_nonneg k.1) (major_nonneg k.2))).2
  exact ⟨fun n => major_summable.mul_left (major n),
    by simp_rw [tsum_mul_left]; exact major_summable.mul_right _⟩

private theorem eigen_bound (k : ℕ × ℕ) (x : ℝ × ℝ) : |neumannEigenfun k x| ≤ 4 := by
  have hn (j : ℕ) : |neumannNorm1D j| ≤ 2 := by
    unfold neumannNorm1D
    split
    · norm_num
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have bound (j : ℕ) (y : ℝ) :
      |neumannNorm1D j * Real.cos ((j : ℝ) * Real.pi * y)| ≤ 2 := by
    rw [abs_mul]
    calc
      _ ≤ 2 * 1 := mul_le_mul (hn j) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = _ := mul_one _
  rw [neumannEigenfun, abs_mul]
  calc _ ≤ 2 * 2 := mul_le_mul (bound _ _) (bound _ _) (abs_nonneg _) (by norm_num)
       _ = _ := by norm_num

private theorem weight_bound (k : ℕ × ℕ) :
    (1 + neumannEigenval k) ^ (-(4 : ℝ)) ≤ major k.1 * major k.2 := by
  let l : ℝ := (k.1 : ℝ)
  let m : ℝ := (k.2 : ℝ)
  let d : ℝ := 1 + neumannEigenval k
  have hd : 0 < d := by dsimp [d, neumannEigenval]; positivity
  have hp : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  have hle (j : ℕ) : (j : ℝ) ≤ ((j : ℝ) * Real.pi)^2 := by
    have hj : (j : ℝ) ≤ (j : ℝ)^2 := by
      exact_mod_cast (Nat.le_self_pow (n := 2) (by decide) j)
    have h : (j : ℝ) ≤ (j : ℝ) * Real.pi := le_mul_of_one_le_right (by positivity) hp
    exact hj.trans (pow_le_pow_left₀ (by positivity) h 2)
  have hl : l + 1 ≤ d := by
    change l + 1 ≤ 1 + ((l * Real.pi)^2 + (m * Real.pi)^2)
    have h : l ≤ (l * Real.pi)^2 := hle k.1
    linarith [sq_nonneg (m * Real.pi)]
  have hm : m + 1 ≤ d := by
    change m + 1 ≤ 1 + ((l * Real.pi)^2 + (m * Real.pi)^2)
    have h : m ≤ (m * Real.pi)^2 := hle k.2
    linarith [sq_nonneg (l * Real.pi)]
  have hprod : (l + 1)^2 * (m + 1)^2 ≤ d^4 := by
    calc
      _ ≤ d^2 * d^2 := mul_le_mul (pow_le_pow_left₀ (by positivity) hl _)
        (pow_le_pow_left₀ (by positivity) hm _) (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  change d ^ (-(4 : ℝ)) ≤ _
  rw [Real.rpow_neg hd.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [major, Nat.cast_add, Nat.cast_one]
  change (d ^ (4 : ℕ))⁻¹ ≤ ((l + 1)^2)⁻¹ * ((m + 1)^2)⁻¹
  rw [← mul_inv]
  exact inv_anti₀ (by positivity) hprod

theorem continuous_corr : Continuous (stratonovichCorr 4) := by
  unfold stratonovichCorr
  have hw : Summable (fun k : ℕ × ℕ => 16 * (major k.1 * major k.2)) :=
    major_prod_summable.mul_left 16
  have hc (k : ℕ × ℕ) : Continuous (fun x => (1 + neumannEigenval k) ^ (-(4 : ℝ)) *
      neumannEigenfun k x ^ 2) := (continuous_eigenfun k).pow 2 |>.const_mul _
  refine continuous_tsum hc hw (fun k x => ?_)
  have hp : 0 ≤ (1 + neumannEigenval k) ^ (-(4 : ℝ)) := by
    unfold neumannEigenval
    positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_pow]
  calc
    _ ≤ (major k.1 * major k.2) * 4^2 :=
      mul_le_mul (weight_bound k) (pow_le_pow_left₀ (abs_nonneg _) (eigen_bound k x) _)
        (by positivity) (mul_nonneg (major_nonneg _) (major_nonneg _))
    _ = _ := by ring


-- Kolmogorov extension by compact cylinder approximation, specialized to real coordinates.
-- Adapted to the pinned Mathlib from Degenne and Pfaffelhuber (Apache-2.0):
-- https://github.com/leanprover-community/mathlib4/pull/44909
-- Finite intersections of compact cylinders can be tested inside a compact product.
private theorem compact_cylinders (ι : Type) :
    IsCompactSystem (closedCompactCylinders (fun _ : ι => ℝ)) := by
  classical
  apply IsCompactSystem.of_nonempty_iInter
  intro C hC hfinite
  let J n := closedCompactCylinders.finset (hC n)
  let A n := closedCompactCylinders.set (hC n)
  have hEq (n : ℕ) : C n = cylinder (J n) (A n) := closedCompactCylinders.eq_cylinder (hC n)
  have hc (n : ℕ) : IsClosed (C n) := by
    rw [hEq]
    exact (closedCompactCylinders.isClosed (hC n)).preimage (Finset.continuous_restrict _)
  choose y hy using hfinite
  let B (i : ι) : Set ℝ := if h : ∃ n, i ∈ J n then
    (fun z => z ⟨i, Nat.find_spec h⟩) '' A (Nat.find h) else {0}
  have hBc (i : ι) : IsCompact (B i) := by
    unfold B
    split
    · exact (closedCompactCylinders.isCompact (hC _)).image (continuous_apply _)
    · exact isCompact_singleton
  have hB (i : ι) (h : ∃ n, i ∈ J n) (z : ι → ℝ) (hz : z ∈ C (Nat.find h)) :
      z i ∈ B i := by
    rw [hEq, mem_cylinder] at hz
    simp only [B, dif_pos h]
    exact ⟨(J (Nat.find h)).restrict z, hz, rfl⟩
  refine ((isCompact_univ_pi hBc).inter_iInter_nonempty C hc ?_).mono inter_subset_right
  intro F
  let n := F.sup id
  let z (i : ι) : ℝ := if ∃ k ≤ n, i ∈ J k then y n i else
    if h : ∃ k, i ∈ J k then y (Nat.find h) i else 0
  refine ⟨z, fun i _ => ?_, mem_iInter₂.2 fun k hk => ?_⟩
  · unfold z
    split_ifs with hi hi'
    · obtain ⟨k, hk, hik⟩ := hi
      exact hB i ⟨k, hik⟩ (y n)
        (mem_dissipate.1 (hy n) _ ((Nat.find_min' _ hik).trans hk))
    · exact hB i hi' _ (mem_dissipate.1 (hy _) _ le_rfl)
    · simp [B, hi']
  · have hkn : k ≤ n := Finset.le_sup (f := id) hk
    have e : (J k).restrict z = (J k).restrict (y n) := by
      funext i
      change z i = y n i
      exact if_pos ⟨k, hkn, i.2⟩
    have hz : y n ∈ C k := mem_dissipate.1 (hy n) k hkn
    rw [hEq, mem_cylinder] at hz ⊢
    rw [e]
    exact hz

theorem real_projective_limit {ι : Type} (P : ∀ J : Finset ι, Measure (J → ℝ))
    [∀ J, IsFiniteMeasure (P J)] (hp : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P) :
    ∃ ν : Measure (ι → ℝ), IsProjectiveLimit (α := fun _ : ι => ℝ) ν P := by
  let m := projectiveFamilyContent hp
  have hRing : IsSetRing (measurableCylinders (fun _ : ι => ℝ)) := isSetRing_measurableCylinders
  have compactApprox (s : Set (ι → ℝ)) (hs : s ∈ measurableCylinders (fun _ => ℝ))
      (ε : ℝ≥0∞) (he : 0 < ε) :
      ∃ K ∈ closedCompactCylinders (fun _ : ι => ℝ), K ⊆ s ∧ m (s \ K) ≤ ε := by
    obtain ⟨J, A, hA, rfl⟩ := (mem_measurableCylinders s).mp hs
    obtain ⟨K, hKA, ⟨hKc, hKcl⟩, hε⟩ :=
      (innerRegular_isCompact_isClosed_measurableSet_of_finite (P J)).exists_subset_lt_add
        ⟨isCompact_empty, isClosed_empty⟩ hA (measure_ne_top _ _) he.ne'
    refine ⟨cylinder J K, cylinder_mem_closedCompactCylinders _ _ hKcl hKc,
      preimage_mono hKA, ?_⟩
    dsimp only [m]
    rw [sdiff_cylinder_same, projectiveFamilyContent_cylinder _ (hA.diff hKcl.measurableSet)]
    exact (measure_sdiff_lt_of_lt_add hKcl.nullMeasurableSet hKA (measure_ne_top _ _) hε).le
  have hSigma : m.IsSigmaSubadditive := by
    apply isSigmaSubadditive_of_addContent_iUnion_eq_tsum hRing
    refine addContent_iUnion_eq_sum_of_tendsto_zero hRing m
      (fun _ _ => projectiveFamilyContent_ne_top hp) ?_
    intro s hs hanti hEmpty
    rw [ENNReal.tendsto_nhds_zero]
    intro ε he
    obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable he.ne' ℕ
    choose K hK hKs hdiff using fun n => compactApprox (s n) (hs n) (δ n) (by exact_mod_cast hδ n)
    have hKe : ⋂ n, K n = ∅ := by
      apply eq_empty_of_subset_empty
      simpa only [hEmpty] using iInter_mono hKs
    obtain ⟨N, hN⟩ := compact_cylinders ι K hK hKe
    have hKmem n := mem_measurableCylinders_of_mem_closedCompactCylinders (hK n)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hsub : s n ⊆ ⋃ i ∈ Finset.range (n+1), (s i \ K i) := by
      intro x hx
      have hD : dissipate K n = ∅ := eq_empty_of_subset_empty (hN ▸ antitone_dissipate hn)
      have hxK : x ∉ dissipate K n := by rw [hD]; simp
      simp only [mem_dissipate, not_forall] at hxK
      obtain ⟨i, hi, hxki⟩ := hxK
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_range_succ_iff.mpr hi, hanti hi hx, hxki⟩
    have hM i := hRing.sdiff_mem (hs i) (hKmem i)
    calc
      m (s n) ≤ m (⋃ i ∈ Finset.range (n+1), (s i \ K i)) :=
        addContent_mono hRing.isSetSemiring (hs n) (hRing.biUnion_mem _ fun i _ => hM i) hsub
      _ ≤ ∑ i ∈ Finset.range (n+1), m (s i \ K i) := addContent_biUnion_le hRing (fun i _ => hM i)
      _ ≤ ∑ i ∈ Finset.range (n+1), (δ i : ℝ≥0∞) := Finset.sum_le_sum fun i _ => hdiff i
      _ ≤ ∑' i, (δ i : ℝ≥0∞) := ENNReal.sum_le_tsum _
      _ ≤ ε := hsum.le
  have hGen : MeasurableSpace.generateFrom (measurableCylinders (fun _ : ι => ℝ)) =
      (inferInstance : MeasurableSpace (ι → ℝ)) := generateFrom_measurableCylinders
  refine ⟨m.measure isSetSemiring_measurableCylinders hGen.symm.le hSigma, ?_⟩
  intro J
  ext s hs
  rw [Measure.map_apply J.measurable_restrict hs]
  have hmem : J.restrict ⁻¹' s ∈ measurableCylinders (fun _ : ι => ℝ) :=
    (mem_measurableCylinders _).mpr ⟨J, s, hs, rfl⟩
  rw [AddContent.measure_eq _ _ hGen.symm _ hmem]
  exact projectiveFamilyContent_congr hp _ rfl hs

def RawPaths := ℝ≥0 → ℝ

instance : MeasurableSpace RawPaths := inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))

private theorem exists_wiener :
    ∃ μ : Measure RawPaths, IsProjectiveLimit μ BrownianReal.projectiveFamily :=
  real_projective_limit _ BrownianReal.isProjectiveMeasureFamily_projectiveFamily

def wiener : Measure RawPaths := Classical.choose exists_wiener

theorem raw_law : IsPreBrownianReal (fun t (ω : RawPaths) => ω t) wiener := by
  constructor
  intro J
  exact ⟨J.measurable_restrict.aemeasurable, Classical.choose_spec exists_wiener J⟩

instance wiener_prob : IsProbabilityMeasure wiener :=
  IsProjectiveLimit.isProbabilityMeasure (Classical.choose_spec exists_wiener)


def grid (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) / (4 : ℝ≥0)^n

def index (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(4 : ℝ)^n * (t : ℝ)⌋₊

private theorem index_lower (n : ℕ) (t : ℝ≥0) :
    (index n t : ℝ) ≤ (4 : ℝ)^n * (t : ℝ) := Nat.floor_le (by positivity)

private theorem index_upper (n : ℕ) (t : ℝ≥0) :
    (4 : ℝ)^n * (t : ℝ) < (index n t : ℝ) + 1 := Nat.lt_floor_add_one _

theorem index_bounded (n : ℕ) (t : ℝ≥0) (ht : t ≤ 1) : index n t ≤ 4^n := by
  apply Nat.floor_le_of_le
  push_cast
  have h : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  simpa using mul_le_mul_of_nonneg_left h (show 0 ≤ (4 : ℝ)^n by positivity)

theorem index_refines (n : ℕ) (t : ℝ≥0) :
    4 * index n t ≤ index (n + 1) t ∧ index (n + 1) t ≤ 4 * index n t + 3 := by
  constructor
  · apply (Nat.le_floor_iff (by positivity)).2
    push_cast
    rw [pow_succ']
    linarith [index_lower n t]
  · have h : (index (n + 1) t : ℝ) < (4 * index n t + 4 : ℕ) := by
      push_cast
      have hu := index_upper n t
      have hl := index_lower (n+1) t
      rw [pow_succ'] at hl
      linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast h)

theorem grid_refines (n j : ℕ) : grid (n + 1) (4 * j) = grid n j := by
  unfold grid
  rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ', mul_div_mul_left _ _ (by norm_num : (4 : ℝ≥0) ≠ 0)]

theorem grid_step (n j : ℕ) :
    (nndist (grid n j) (grid n (j+1)) : ℝ) = ((4 : ℝ)⁻¹)^n := by
  rw [coe_nndist, NNReal.dist_eq]
  have hd : 0 < (4 : ℝ)^n := by positivity
  have h : ((grid n j : ℝ≥0) : ℝ) - (grid n (j+1) : ℝ≥0) = -1 / (4 : ℝ)^n := by
    simp only [grid, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, Nat.cast_add,
      Nat.cast_one, NNReal.coe_ofNat]
    field_simp
    push_cast
    ring
  rw [h, neg_div, abs_neg, abs_of_nonneg (by positivity), one_div, inv_pow]

theorem grid_error (n : ℕ) (t : ℝ≥0) :
    (nndist t (grid n (index n t)) : ℝ) ≤ ((4 : ℝ)⁻¹)^n := by
  have h : 0 < (4 : ℝ)^n := by positivity
  rw [coe_nndist, NNReal.dist_eq, inv_pow (4:ℝ) n, ← one_div]
  change |(t : ℝ) - (index n t : ℝ) / (4 : ℝ)^n| ≤ _
  have hl : (index n t : ℝ) / (4 : ℝ)^n ≤ (t : ℝ) :=
    (div_le_iff₀ h).2 (by simpa [mul_comm] using index_lower n t)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  have hu := (le_div_iff₀ h).2 (by simpa [mul_comm] using (index_upper n t).le)
  rw [add_div] at hu
  linarith

theorem near_index (n : ℕ) (s t : ℝ≥0)
    (h : dist s t < ((4 : ℝ)⁻¹)^n) : index n s ≤ index n t + 1 := by
  rw [NNReal.dist_eq, inv_pow (4:ℝ) n, ← one_div] at h
  have hp : 0 < (4 : ℝ)^n := by positivity
  have hd := (lt_div_iff₀ hp).1 ((abs_lt.1 h).2)
  have hh : (index n s : ℝ) < (index n t + 2 : ℕ) := by
    push_cast
    linarith [index_lower n s, index_upper n t]
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem chain_bound (f : ℕ → ℝ) (L : ℕ) (a : ℝ)
    (H : ∀ j < L, dist (f j) (f (j + 1)) ≤ a) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) :
    dist (f i) (f j) ≤ (j - i : ℕ) * a := by
  refine (dist_le_Ico_sum_of_dist_le hij (fun {k} _ hk => H k (hk.trans_le hj))).trans_eq ?_
  simp [Nat.card_Ico]


def fourthMoment : ℝ≥0∞ := ∫⁻ x : ℝ, ENNReal.ofReal (|x|^4) ∂gaussianReal 0 1

theorem fourthMoment_ne_top : fourthMoment ≠ ∞ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow' (p := 4)
  have h' := (hasFiniteIntegral_iff_norm (fun x : ℝ => ‖id x‖ ^ (4 : ℕ))).1 h.hasFiniteIntegral
  exact (by simpa [fourthMoment, Real.norm_eq_abs, abs_pow] using h' :
    fourthMoment < ∞).ne

def tailRatio : ℝ≥0∞ := ENNReal.ofReal ((2 / 3 : ℝ)^4)

theorem tailRatio_lt : 4 * tailRatio < 1 := by
  rw [tailRatio, ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)

theorem increment_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X μ)
    (hm : ∀ t, Measurable (X t)) (n : ℕ) {s t : ℝ≥0}
    (hd : (nndist (s : ℝ) t : ℝ) ≤ ((4 : ℝ)⁻¹)^n) :
    μ {ω | (3 / 4 : ℝ)^n < dist (X s ω) (X t ω)} ≤ fourthMoment * tailRatio ^ n := by
  let v : ℝ≥0 := nndist (s : ℝ) t
  let c : ℝ := Real.sqrt v
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc : c ≤ (1 / 2 : ℝ)^n := by
    have hsq : c^2 ≤ ((1/2 : ℝ)^n)^2 := by
      rw [Real.sq_sqrt v.coe_nonneg, ← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
      simpa [v, one_div] using hd
    nlinarith [sq_nonneg (c - (1/2 : ℝ)^n), show 0 < (1/2 : ℝ)^n by positivity]
  have hscale : (gaussianReal 0 1).map (fun x => c * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact Real.sq_sqrt v.coe_nonneg
  let S := {x : ℝ | (3/4 : ℝ)^n < |x|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hmap := (hX.hasLaw_sub s t).map_eq
  change μ.map (X s - X t) = gaussianReal 0 v at hmap
  have hset : μ {ω | (3 / 4 : ℝ)^n < dist (X s ω) (X t ω)} =
      gaussianReal 0 1 {x | (3/4 : ℝ)^n < |c * x|} := by
    change μ ((X s - X t) ⁻¹' S) = gaussianReal 0 1 ((fun x => c*x) ⁻¹' S)
    rw [← Measure.map_apply (show Measurable (X s - X t) from (hm s).sub (hm t)) hS, hmap,
      ← hscale, Measure.map_apply (by fun_prop) hS]
  rw [hset]
  let d : ℝ := (2/3 : ℝ)^n
  have hd0 : 0 < d := by unfold d; positivity
  let e : ℝ≥0∞ := ENNReal.ofReal ((d⁻¹)^4)
  have he0 : e ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (by positivity)
  have hefin : e ≠ ∞ := ENNReal.ofReal_ne_top
  have hmul : ((1/2 : ℝ)^n) * d⁻¹ = (3/4 : ℝ)^n := by
    simp only [d, ← inv_pow, ← mul_pow]
    norm_num
  have hsub : {x : ℝ | (3/4 : ℝ)^n < |c*x|} ⊆
      {x : ℝ | e ≤ ENNReal.ofReal (|x|^4)} := by
    intro x hx
    have hx' : d⁻¹ ≤ |x| := by
      by_contra! H
      have hh : |c*x| ≤ (3/4 : ℝ)^n := by
        rw [abs_mul, abs_of_nonneg hc0, ← hmul]
        exact mul_le_mul hc H.le (abs_nonneg _) (by positivity)
      exact (not_lt_of_ge hh) hx
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hx' _)
  refine (measure_mono hsub).trans ?_
  have hMark := meas_ge_le_lintegral_div (μ := gaussianReal 0 1)
    (f := fun x : ℝ => ENNReal.ofReal (|x|^4)) (by fun_prop) he0 hefin
  apply hMark.trans
  change fourthMoment / e ≤ fourthMoment * tailRatio ^ n
  rw [div_eq_mul_inv]
  have he : e⁻¹ = tailRatio ^ n := by
    change (ENNReal.ofReal (d⁻¹ ^ 4))⁻¹ = _
    rw [inv_pow d 4, ENNReal.ofReal_inv_of_pos (pow_pos hd0 _), inv_inv]
    unfold d tailRatio
    rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [he]

-- Borel–Cantelli bounds the adjacent increments on all sufficiently fine grids.
-- Comparing nearby grid points gives a continuous limit for every good path.
section ContinuousPaths

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable (X : ℝ≥0 → Ω → ℝ)

private def oscillation (n j : ℕ) : Set Ω :=
  {ω | (3/4 : ℝ)^n < dist (X (grid n j) ω) (X (grid n (j+1)) ω)}

private def badLevel (n : ℕ) : Set Ω := ⋃ j ∈ Finset.range (4^n), oscillation X n j

def goodPaths : Set Ω :=
  {ω | ∃ N : ℕ, ∀ n ≥ N, ∀ j < 4^n,
      dist (X (grid n j) ω) (X (grid n (j+1)) ω) ≤ (3/4 : ℝ)^n}

private theorem goodPaths_meas (hm : ∀ t, Measurable (X t)) : MeasurableSet (goodPaths X) := by
  have hEq : goodPaths X = ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n), (badLevel X n)ᶜ := by
    ext ω
    simp [goodPaths, badLevel, oscillation, not_lt]
  rw [hEq]
  exact MeasurableSet.iUnion (fun _ => MeasurableSet.iInter (fun _ => MeasurableSet.iInter
    (fun _ => (Finset.measurableSet_biUnion _ (fun _ _ =>
      measurableSet_lt measurable_const (Measurable.dist (hm _) (hm _)))).compl)))

private theorem ae_goodPaths (hX : IsPreBrownianReal X μ) (hm : ∀ t, Measurable (X t)) :
    ∀ᵐ ω ∂μ, ω ∈ goodPaths X := by
  have hb (n : ℕ) : μ (badLevel X n) ≤ fourthMoment * (4 * tailRatio)^n := calc
    μ (badLevel X n) ≤ ∑ j ∈ Finset.range (4^n), μ (oscillation X n j) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range (4^n), fourthMoment * tailRatio^n :=
      Finset.sum_le_sum fun j _ => increment_tail hX hm n
        (by simpa only [coe_nndist, NNReal.dist_eq, Real.dist_eq] using (grid_step n j).le)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_pow, mul_left_comm]
  have hs : (∑' n, μ (badLevel X n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top fourthMoment_ne_top (tsum_geometric_lt_top.2 tailRatio_lt).ne
  filter_upwards [ae_eventually_notMem hs] with ω hω
  simpa [eventually_atTop, goodPaths, badLevel, oscillation, not_lt] using hω

private def sample (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := X (grid n (index n t)) ω

omit [MeasurableSpace Ω] in
private theorem sample_step (N : ℕ) {ω : Ω}
    (hN : ∀ n ≥ N, ∀ j < 4^n, dist (X (grid n j) ω) (X (grid n (j+1)) ω) ≤ (3/4 : ℝ)^n)
    {t : ℝ≥0} (ht : t ≤ 1) {n : ℕ} (hn : N ≤ n) :
    dist (sample X n t ω) (sample X (n+1) t ω) ≤ 3 * (3/4 : ℝ)^n := by
  obtain ⟨hlo, hhi⟩ := index_refines n t
  unfold sample
  rw [← grid_refines n (index n t)]
  have hh := chain_bound (fun j => X (grid (n+1) j) ω) (4^(n+1)) ((3/4 : ℝ)^(n+1))
    (hN (n+1) (by omega)) hlo (index_bounded _ _ ht)
  refine hh.trans ?_
  have hidx : (index (n+1) t - 4 * index n t : ℕ) ≤ 3 := by omega
  calc
    _ ≤ 3 * (3/4 : ℝ)^(n+1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hidx) (by positivity)
    _ ≤ _ := by rw [pow_succ]; nlinarith [show 0 ≤ (3/4 : ℝ)^n by positivity]

omit [MeasurableSpace Ω] in
private theorem sample_near (n : ℕ) {ω : Ω}
    (hN : ∀ j < 4^n, dist (X (grid n j) ω) (X (grid n (j+1)) ω) ≤ (3/4 : ℝ)^n)
    {s t : ℝ≥0} (hs : s ≤ 1) (ht : t ≤ 1) (h : dist s t < ((4 : ℝ)⁻¹)^n) :
    dist (sample X n s ω) (sample X n t ω) ≤ (3/4 : ℝ)^n := by
  have go (a b : ℝ≥0) (hb : b ≤ 1) (hd : dist a b < ((4 : ℝ)⁻¹)^n)
      (hidx : index n a ≤ index n b) :
      dist (sample X n a ω) (sample X n b ω) ≤ (3/4 : ℝ)^n := by
    have hl : (index n b - index n a : ℕ) ≤ 1 := by have := near_index n b a (by rwa [dist_comm]); omega
    have e := chain_bound (fun j => X (grid n j) ω) (4^n) ((3/4 : ℝ)^n)
      hN hidx (index_bounded _ _ hb)
    refine e.trans ?_
    simpa using mul_le_mul_of_nonneg_right (show ((index n b - index n a : ℕ) : ℝ) ≤ 1 by exact_mod_cast hl)
      (show 0 ≤ (3/4 : ℝ)^n by positivity)
  rcases le_total (index n s) (index n t) with hst | hts
  · exact go s t ht h hst
  · rw [dist_comm]
    exact go t s hs (by rwa [dist_comm]) hts

private def limitSample (t : ℝ≥0) (ω : Ω) : ℝ :=
  limUnder atTop (fun n => sample X n t ω)

private theorem tendsto_sample {ω : Ω} (hω : ω ∈ goodPaths X)
    {t : ℝ≥0} (ht : t ≤ 1) :
    Tendsto (fun n => sample X n t ω) atTop (𝓝 (limitSample X t ω)) := by
  obtain ⟨N, hN⟩ := hω
  have hstep (n : ℕ) : dist (sample X (n+N) t ω) (sample X (n+1+N) t ω) ≤ 3 * (3/4 : ℝ)^n := by
    rw [show n+1+N = n+N+1 by omega]
    refine (sample_step X N hN ht (by omega)).trans ?_
    rw [pow_add]
    have hpow : (3/4 : ℝ)^N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [mul_nonneg (show 0 ≤ (3/4 : ℝ)^n by positivity) (sub_nonneg.mpr hpow)]
  have hc : CauchySeq (fun n => sample X (n+N) t ω) :=
    cauchySeq_of_le_geometric _ _ (by norm_num) hstep
  apply tendsto_nhds_limUnder
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨a, (tendsto_add_atTop_iff_nat (f := fun n => sample X n t ω) N).1 ha⟩

private theorem sample_limit_bound {ω : Ω} (hω : ω ∈ goodPaths X) {N : ℕ}
    (hN : ∀ n ≥ N, ∀ j < 4^n, dist (X (grid n j) ω) (X (grid n (j+1)) ω) ≤ (3/4 : ℝ)^n)
    {t : ℝ≥0} (ht : t ≤ 1) {n : ℕ} (hn : N ≤ n) :
    dist (sample X n t ω) (limitSample X t ω) ≤ 12 * (3/4 : ℝ)^n := by
  have h (m : ℕ) : dist (sample X (m+n) t ω) (sample X (m+1+n) t ω) ≤
      (3 * (3/4 : ℝ)^n) * (3/4 : ℝ)^m := by
    rw [show m+1+n = m+n+1 by omega]
    calc
      _ ≤ 3 * (3/4 : ℝ)^(m+n) := sample_step X N hN ht (by omega)
      _ = _ := by rw [pow_add]; ring
  have H := dist_le_of_le_geometric_of_tendsto₀ (r := (3/4 : ℝ)) (C := 3 * (3/4 : ℝ)^n)
    (by norm_num) h ((tendsto_sample X hω ht).comp (tendsto_add_atTop_nat n))
  simp only [zero_add] at H
  convert H using 1 <;> ring

def regularized (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if t ≤ 1 then if ω ∈ goodPaths X then limitSample X t ω else 0 else X t ω

theorem regularized_meas (hm : ∀ t, Measurable (X t)) (t : ℝ≥0) : Measurable (regularized X t) := by
  classical
  by_cases ht : t ≤ 1
  · refine measurable_of_tendsto_metrizable
      (f := fun n ω => if ω ∈ goodPaths X then sample X n t ω else 0)
      (fun n => Measurable.ite (goodPaths_meas X hm) (hm _) measurable_const) ?_
    apply tendsto_pi_nhds.2
    intro ω
    by_cases hω : ω ∈ goodPaths X
    · simpa [regularized, ht, hω] using tendsto_sample X hω ht
    · simpa [regularized, ht, hω] using (show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds)
  · have e : regularized X t = X t := funext fun ω => by simp [regularized, ht]
    rw [e]
    exact hm t

theorem regularized_continuous (ω : Ω) : ContinuousOn (fun t => regularized X t ω) (Iic 1) := by
  classical
  by_cases hω : ω ∈ goodPaths X
  · have hw := hω
    obtain ⟨N, hN⟩ := hw
    apply Metric.continuousOn_iff.2
    intro t ht ε hε
    have hlim : Tendsto (fun n : ℕ => 25 * (3/4 : ℝ)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3/4)
        (by norm_num)).const_mul (25 : ℝ)
    obtain ⟨n, hNn, hn⟩ := ((eventually_ge_atTop N).and (hlim.eventually_lt_const hε)).exists
    refine ⟨((4 : ℝ)⁻¹)^n, by positivity, fun s hs hst => ?_⟩
    have ht' : t ≤ 1 := ht
    have hs' : s ≤ 1 := hs
    simp only [regularized, ht', hs', hω, if_true]
    have b1 := sample_limit_bound X hω hN hs' hNn
    have b2 := sample_limit_bound X hω hN ht' hNn
    have b3 := sample_near X n (hN n hNn) hs' ht' hst
    have tri := dist_triangle4 (limitSample X s ω) (sample X n s ω)
      (sample X n t ω) (limitSample X t ω)
    rw [dist_comm (limitSample X s ω) (sample X n s ω)] at tri
    linarith
  · exact (continuousOn_const : ContinuousOn (fun _ : ℝ≥0 => (0 : ℝ)) _).congr
      (fun t ht => by simp [regularized, mem_Iic.mp ht, hω])

theorem regularized_ae (hX : IsPreBrownianReal X μ) (hm : ∀ t, Measurable (X t)) (t : ℝ≥0) :
    X t =ᵐ[μ] regularized X t := by
  classical
  by_cases ht : t ≤ 1
  · let A n := {ω | (3/4 : ℝ)^n < dist (X t ω) (sample X n t ω)}
    have hA (n : ℕ) : μ (A n) ≤ fourthMoment * tailRatio^n :=
      increment_tail hX hm n
        (by simpa only [coe_nndist, NNReal.dist_eq, Real.dist_eq] using grid_error n t)
    have hr : tailRatio < 1 := by
      unfold tailRatio
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    have hs : (∑' n, μ (A n)) ≠ ∞ := by
      apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hA)
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top fourthMoment_ne_top (tsum_geometric_lt_top.2 hr).ne
    filter_upwards [ae_goodPaths X hX hm, ae_eventually_notMem hs] with ω hω hAω
    have h₁ := tendsto_sample X hω ht
    have h₂ : Tendsto (fun n => sample X n t ω) atTop (𝓝 (X t ω)) := by
      apply tendsto_iff_dist_tendsto_zero.2
      refine squeeze_zero' (g := fun n : ℕ => (3/4 : ℝ)^n)
        (Eventually.of_forall fun _ => dist_nonneg) ?_
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      exact hAω.mono (fun n hn => by simpa [A, not_lt, dist_comm] using hn)
    simpa [regularized, ht, hω] using tendsto_nhds_unique h₂ h₁
  · exact Eventually.of_forall (fun ω => by simp [regularized, ht])

end ContinuousPaths

-- The activator is affine in the auxiliary amplitude and the inhibitor is constant.
-- Solving the two modal equations for their noise witnesses introduces a quadratic term.
section FakeSolutions

private def evo (a t : ℝ) (x : ℝ × ℝ) : ℝ := (1 + a*t) * profile x

def uPath {Ω : Type} (c t : ℝ) (ω : Ω × ℝ) : ℝ × ℝ → ℝ :=
  evo (c * amplitude ω.2) t

def vPath {Ω : Type} (_t : ℝ) (_ω : Ω × ℝ) (_x : ℝ × ℝ) : ℝ := 1

def liftNoise {Ω : Type} (β : (ℕ × ℕ) → ℝ → Ω → ℝ) (k : ℕ × ℕ) (t : ℝ) (ω : Ω × ℝ) : ℝ :=
  β k t ω.1

private theorem mode_scale (a : ℝ) (f : ℝ × ℝ → ℝ) (k : ℕ × ℕ) :
    modeCoeff (fun x => a * f x) k = a * modeCoeff f k := by
  simp only [modeCoeff, mul_assoc, integral_const_mul]

private theorem mode_evo (a t : ℝ) (k : ℕ × ℕ) :
    modeCoeff (evo a t) k = (1+a*t) * modeCoeff profile k := mode_scale _ _ _

private def correction (x : ℝ × ℝ) := 1 - (1/2 : ℝ) * stratonovichCorr 4 x

private theorem correction_eq (x : ℝ × ℝ) :
    correction x = 1 - (1/2 : ℝ) * stratonovichCorr 4 x := rfl

private theorem continuous_correction : Continuous correction :=
  continuous_const.sub (continuous_corr.const_mul _)

private def quad (k : ℕ × ℕ) := modeCoeff (fun x => profile x ^ 2) k

private def linearU (k : ℕ × ℕ) :=
  -neumannEigenval k * modeCoeff profile k - modeCoeff (fun x => correction x * profile x) k

private def constantV (k : ℕ × ℕ) :=
  -neumannEigenval k * modeCoeff (fun _ => 1) k - modeCoeff correction k

private theorem mode_sub (f g : ℝ × ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (k : ℕ × ℕ) :
    modeCoeff (fun x => f x - g x) k = modeCoeff f k - modeCoeff g k := by
  simp only [modeCoeff, sub_mul]
  exact integral_sub (continuous_integrableOn_square (hf.mul (continuous_eigenfun k)))
    (continuous_integrableOn_square (hg.mul (continuous_eigenfun k)))

private theorem driftU (a s : ℝ) (k : ℕ × ℕ) :
    -neumannEigenval k * modeCoeff (evo a s) k +
      modeCoeff (fun x => (evo a s x)^2 - correction x * evo a s x) k =
    (1+a*s)^2 * quad k + (1+a*s) * linearU k := by
  have h : (fun x => (evo a s x)^2 - correction x * evo a s x) =
      fun x => (1+a*s)^2 * profile x ^ 2 - (1+a*s) * (correction x * profile x) := by
    funext x
    unfold evo
    ring
  have hf : Continuous (fun x => (1+a*s)^2 * profile x ^ 2) :=
    (continuous_profile.pow 2).const_mul _
  have hg : Continuous (fun x => (1+a*s) * (correction x * profile x)) :=
    (continuous_correction.mul continuous_profile).const_mul _
  rw [h, mode_sub _ _ hf hg k, mode_scale, mode_scale, mode_evo]
  unfold quad linearU
  ring

private theorem driftV (a s : ℝ) (k : ℕ × ℕ) :
    -neumannEigenval k * modeCoeff (fun _ => 1) k +
      modeCoeff (fun x => (evo a s x)^2 - correction x) k =
    (1+a*s)^2 * quad k + constantV k := by
  simp only [evo, mul_pow]
  have hf : Continuous (fun x => (1+a*s)^2 * profile x ^ 2) :=
    (continuous_profile.pow 2).const_mul _
  rw [mode_sub _ _ hf continuous_correction k, mode_scale]
  unfold quad constantV
  ring

private def primitive1 (a t : ℝ) := t + a*t^2/2
private def primitive2 (a t : ℝ) := t + a*t^2 + a^2*t^3/3

private theorem integral_affine (a t : ℝ) :
    (∫ s in (0 : ℝ)..t, (1+a*s)) = primitive1 a t := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous fun s : ℝ => a*s).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp [primitive1]
  <;> ring

private theorem integral_quadratic (a t : ℝ) :
    (∫ s in (0 : ℝ)..t, (1+a*s)^2) = primitive2 a t := by
  have he : (fun s : ℝ => (1+a*s)^2) = fun s => (1 + (2*a)*s) + a^2*s^2 := by
    funext s
    ring
  rw [he, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun s : ℝ => 1+(2*a)*s).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ => a^2*s^2).intervalIntegrable _ _),
    integral_affine, intervalIntegral.integral_const_mul, integral_pow]
  simp [primitive1, primitive2]
  <;> ring

private theorem integral_drift (a t Q L : ℝ) :
    (∫ s in (0 : ℝ)..t, ((1+a*s)^2 * Q + (1+a*s) * L)) =
      Q * primitive2 a t + L * primitive1 a t := by
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun s : ℝ => (1+a*s)^2 * Q).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ => (1+a*s) * L).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_quadratic, integral_affine]
  ring

private def witnessU (a : ℝ) (k : ℕ × ℕ) (t : ℝ) : ℝ :=
  a*t*modeCoeff profile k - quad k * primitive2 a t - linearU k * primitive1 a t

private def witnessV (a : ℝ) (k : ℕ × ℕ) (t : ℝ) : ℝ :=
  -quad k * primitive2 a t - constantV k * t

private def leftTime (t : ℝ) (n r : ℕ) := (r : ℝ) * t / (2^n : ℝ)
private def rightTime (t : ℝ) (n r : ℕ) := ((r + 1 : ℕ) : ℝ) * t / (2^n : ℝ)

private def noiseTerm {Ω : Type} (β : (ℕ × ℕ) → ℝ → Ω → ℝ)
    (f : ℝ × ℝ → ℝ) (k : ℕ × ℕ) (t : ℝ) (n r : ℕ) (ω : Ω) : ℝ :=
  ∑' j : ℕ × ℕ,
    (1 + neumannEigenval j) ^ (-(4 : ℝ) / 2) *
      (∫ x in square2D, f x * neumannEigenfun k x * neumannEigenfun j x) *
      (β j (rightTime t n r) ω - β j (leftTime t n r) ω)

private theorem dyadic_separable {Ω : Type} (β : (ℕ × ℕ) → ℝ → Ω → ℝ)
    (f : ℝ × ℝ → ℝ) (g : ℝ → Ω × ℝ → ℝ) (k : ℕ × ℕ) (t : ℝ) (n : ℕ) (ω : Ω × ℝ) :
    dyadicItoSum 4 (liftNoise β) (fun s ω x => g s ω * f x) k t n ω =
      ∑ r ∈ Finset.range (2^n), g (leftTime t n r) ω * noiseTerm β f k t n r ω.1 := by
  unfold dyadicItoSum
  apply Finset.sum_congr rfl
  intro r _
  dsimp only [liftNoise]
  unfold noiseTerm
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  change _ * (∫ x in square2D, (g (leftTime t n r) ω * f x) * neumannEigenfun k x *
    neumannEigenfun j x) * _ = _
  simp only [mul_assoc, integral_const_mul, leftTime, rightTime]
  ring

private theorem dyadic_u {Ω : Type} (β : (ℕ × ℕ) → ℝ → Ω → ℝ)
    (c : ℝ) (k : ℕ × ℕ) (t : ℝ) (n : ℕ) :
    ∃ b d : Ω → ℝ, ∀ ω, dyadicItoSum 4 (liftNoise β) (uPath c) k t n ω =
      (c * amplitude ω.2) * b ω.1 + d ω.1 := by
  refine ⟨fun ω => ∑ r ∈ Finset.range (2^n), leftTime t n r * noiseTerm β profile k t n r ω,
    fun ω => ∑ r ∈ Finset.range (2^n), noiseTerm β profile k t n r ω, fun ω => ?_⟩
  unfold uPath evo
  rw [dyadic_separable, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  ring

private theorem dyadic_v {Ω : Type} (β : (ℕ × ℕ) → ℝ → Ω → ℝ)
    (k : ℕ × ℕ) (t : ℝ) (n : ℕ) :
    ∃ d : Ω → ℝ, ∀ ω, dyadicItoSum 4 (liftNoise β) vPath k t n ω = d ω.1 := by
  refine ⟨fun ω => ∑ r ∈ Finset.range (2^n), noiseTerm β (fun _ => 1) k t n r ω, fun ω => ?_⟩
  change dyadicItoSum 4 (liftNoise β) (fun _ _ _ => (1 : ℝ)) k t n ω = _
  rw [show (fun (_ : ℝ) (_ : Ω × ℝ) (_ : ℝ × ℝ) => (1 : ℝ)) =
    (fun _ _ _ => (1 : ℝ) * 1) by simp, dyadic_separable]
  simp

private theorem modal_u {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (β : (ℕ × ℕ) → ℝ → Ω → ℝ)
    (c : ℝ) (hc : 0 < c) (k : ℕ × ℕ) (t : ℝ) (ht : 0 ≤ t) :
    IsModalItoIntegral (μ.prod aux) 4 (liftNoise β) (uPath c) k t
      (fun ω => witnessU (c*amplitude ω.2) k t) := by
  have hzero (n : ℕ) : (∫ ω, (dyadicItoSum 4 (liftNoise β) (uPath c) k t n ω -
      witnessU (c*amplitude ω.2) k t)^2 ∂μ.prod aux) = 0 := by
    rcases ht.eq_or_lt with h | h
    · subst t
      simp [dyadicItoSum, witnessU, primitive1, primitive2]
    · obtain ⟨b, d, hb⟩ := dyadic_u β c k t n
      let A := quad k * t^3 / 3 * c^2
      let B (ω : Ω) := c * (b ω - t * modeCoeff profile k + quad k * t^2 + linearU k * t^2/2)
      let D (ω : Ω) := d ω + quad k * t + linearU k * t
      have hA : A ≠ 0 := by
        exact mul_ne_zero (div_ne_zero (mul_ne_zero (quad_mode_ne_zero _) (pow_ne_zero _ h.ne'))
          (by norm_num)) (pow_ne_zero _ hc.ne')
      have e : (fun ω => (dyadicItoSum 4 (liftNoise β) (uPath c) k t n ω -
        witnessU (c*amplitude ω.2) k t)^2) =
          (fun ω : Ω × ℝ => (A * amplitude ω.2^2 + B ω.1 * amplitude ω.2 + D ω.1)^2) := by
        funext ω
        rw [hb ω]
        unfold witnessU primitive1 primitive2 A B D
        congr 1
        ring
      rw [e]
      exact integral_quadratic_error μ A hA B D
  unfold IsModalItoIntegral
  simp only [hzero]
  exact tendsto_const_nhds

private theorem modal_v {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (β : (ℕ × ℕ) → ℝ → Ω → ℝ)
    (c : ℝ) (hc : 0 < c) (k : ℕ × ℕ) (t : ℝ) (ht : 0 ≤ t) :
    IsModalItoIntegral (μ.prod aux) 4 (liftNoise β) vPath k t
      (fun ω => witnessV (c*amplitude ω.2) k t) := by
  have hzero (n : ℕ) : (∫ ω, (dyadicItoSum 4 (liftNoise β) vPath k t n ω -
      witnessV (c*amplitude ω.2) k t)^2 ∂μ.prod aux) = 0 := by
    rcases ht.eq_or_lt with h | h
    · subst t
      simp [dyadicItoSum, witnessV, primitive2]
    · obtain ⟨d, hd⟩ := dyadic_v β k t n
      let A := quad k * t^3 / 3 * c^2
      let B (_ω : Ω) := quad k * c * t^2
      let D (ω : Ω) := d ω + quad k * t + constantV k * t
      have hA : A ≠ 0 := by
        exact mul_ne_zero (div_ne_zero (mul_ne_zero (quad_mode_ne_zero _) (pow_ne_zero _ h.ne'))
          (by norm_num)) (pow_ne_zero _ hc.ne')
      have e : (fun ω => (dyadicItoSum 4 (liftNoise β) vPath k t n ω -
        witnessV (c*amplitude ω.2) k t)^2) =
          (fun ω : Ω × ℝ => (A * amplitude ω.2^2 + B ω.1 * amplitude ω.2 + D ω.1)^2) := by
        funext ω
        rw [hd ω]
        unfold witnessV primitive2 A B D
        congr 1
        ring
      rw [e]
      exact integral_quadratic_error μ A hA B D
  unfold IsModalItoIntegral
  simp only [hzero]
  exact tendsto_const_nhds

end FakeSolutions

section Drivers

private def rawProcess (t : ℝ≥0) (ω : RawPaths) : ℝ := ω t

private theorem raw_measurable (t : ℝ≥0) : Measurable (rawProcess t) :=
  measurable_pi_apply t

private def normalized (t : ℝ≥0) (ω : RawPaths) : ℝ :=
  regularized rawProcess t ω - regularized rawProcess 0 ω

private theorem normalized_law : IsPreBrownianReal normalized wiener := by
  apply raw_law.congr
  intro t
  filter_upwards [regularized_ae rawProcess raw_law raw_measurable t,
    regularized_ae rawProcess raw_law raw_measurable 0, raw_law.eval_zero_ae_eq_zero]
    with ω ht h0 hz
  simp [normalized, ← ht, ← h0, rawProcess, hz]

def realBrownian (t : ℝ) (ω : RawPaths) : ℝ := normalized t.toNNReal ω

theorem realBrownian_meas (t : ℝ) : Measurable (realBrownian t) :=
  (regularized_meas rawProcess raw_measurable _).sub (regularized_meas rawProcess raw_measurable _)

theorem realBrownian_standard : IsStandardBrownian wiener 1 realBrownian := by
  refine ⟨fun ω => by simp [realBrownian, normalized], ?_,
    fun t _ => realBrownian_meas t, ?_, ?_⟩
  · intro ω
    have hc : ContinuousOn (fun t => normalized t ω) (Iic 1) :=
      (regularized_continuous rawProcess ω).sub continuousOn_const
    change ContinuousOn ((fun t : ℝ≥0 => normalized t ω) ∘ Real.toNNReal) _
    exact hc.comp continuous_real_toNNReal.continuousOn (fun t ht => by
      have h := Real.toNNReal_le_toNNReal (mem_Icc.mp ht).2
      simpa using h)
  · intro s t hs hst _
    have ht : 0 ≤ t := hs.trans hst.le
    have hv : nndist (t.toNNReal : ℝ) (s.toNNReal : ℝ) =
        ⟨t-s, sub_nonneg.mpr hst.le⟩ := by
      apply NNReal.eq
      change (nndist (t.toNNReal : ℝ) (s.toNNReal : ℝ) : ℝ) = t-s
      simp [coe_nndist, Real.dist_eq, Real.coe_toNNReal', max_eq_left hs, max_eq_left ht,
        abs_of_nonneg (sub_nonneg.mpr hst.le)]
    exact hv ▸ (normalized_law.hasLaw_sub t.toNNReal s.toNNReal).map_eq
  · intro m ts _ hts
    exact normalized_law.hasIndepIncrements m (fun i => (ts i).toNNReal)
      (fun _ _ hij => Real.toNNReal_le_toNNReal ((show StrictMono ts from hts).monotone hij))

private theorem pullback_indep {Ω Ω' ι E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : Ω' → Ω} (hf : MeasurePreserving f ν μ)
    {Y : ι → Ω → E} (hm : ∀ i, Measurable (Y i)) (h : iIndepFun Y μ) :
    iIndepFun (fun i ω => Y i (f ω)) ν := by
  have hY : Measurable (fun ω i => Y i ω) := measurable_pi_lambda _ hm
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (hm i).comp hf.measurable)).2
  change ν.map ((fun ω i => Y i ω) ∘ f) = _
  rw [← Measure.map_map hY hf.measurable, hf.map_eq, h.map_fun_eq_infinitePi_map hm]
  congr 1
  funext i
  rw [← Measure.map_map (hm i) hf.measurable, hf.map_eq]

private theorem pullback_standard {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω' → Ω} (hf : MeasurePreserving f ν μ)
    {B : ℝ → Ω → ℝ} (hB : IsStandardBrownian μ 1 B) :
    IsStandardBrownian ν 1 (fun t ω => B t (f ω)) := by
  obtain ⟨h0, hc, hm, hlaw, hi⟩ := hB
  refine ⟨fun ω => h0 _, fun ω => hc _, fun t ht => (hm t ht).comp hf.measurable, ?_, ?_⟩
  · intro s t hs hst ht
    have hme : Measurable (fun ω => B t ω - B s ω) :=
      (hm t ⟨hs.trans hst.le, ht⟩).sub (hm s ⟨hs, hst.le.trans ht⟩)
    change ν.map ((fun ω => B t ω - B s ω) ∘ f) = _
    rw [← Measure.map_map hme hf.measurable, hf.map_eq, hlaw s t hs hst ht]
  · intro m ts hts hmono
    exact pullback_indep hf (fun i : Fin m => (hm _ (hts i.succ)).sub (hm _ (hts i.castSucc)))
      (hi m ts hts hmono)

abbrev DriversIndex := Bool × (ℕ × ℕ)
abbrev DriversSpace := DriversIndex → RawPaths

def driversMeasure : Measure DriversSpace := Measure.infinitePi (fun _ : DriversIndex => wiener)

instance driversMeasure_prob : IsProbabilityMeasure driversMeasure := by
  unfold driversMeasure
  infer_instance

def noise (b : Bool) (k : ℕ × ℕ) (t : ℝ) (ω : DriversSpace) : ℝ := realBrownian t (ω (b,k))

theorem noise_standard (b : Bool) (k : ℕ × ℕ) :
    IsStandardBrownian (driversMeasure.prod aux) 1 (liftNoise (noise b) k) := by
  have he : MeasurePreserving (fun ω : DriversSpace => ω (b,k)) driversMeasure wiener :=
    measurePreserving_eval_infinitePi (fun _ : DriversIndex => wiener) (b,k)
  exact pullback_standard (he.comp measurePreserving_fst) realBrownian_standard

theorem noise_indep : iIndepFun (fun idx : Bool × (ℕ × ℕ) => fun ω : DriversSpace × ℝ =>
    if idx.1 then fun t => liftNoise (noise true) idx.2 t ω
    else fun t => liftNoise (noise false) idx.2 t ω) (driversMeasure.prod aux) := by
  have hm : Measurable (fun ω : RawPaths => fun t : ℝ => realBrownian t ω) :=
    measurable_pi_lambda _ realBrownian_meas
  let Y (i : DriversIndex) (ω : DriversSpace) (t : ℝ) := realBrownian t (ω i)
  have h : iIndepFun Y driversMeasure := iIndepFun_infinitePi (fun _ => hm)
  have h' := pullback_indep (μ := driversMeasure) (ν := driversMeasure.prod aux) measurePreserving_fst
    (Y := Y) (fun i => hm.comp (measurable_pi_apply i)) h
  have e : (fun idx : DriversIndex => fun ω : DriversSpace × ℝ =>
      if idx.1 then fun t => liftNoise (noise true) idx.2 t ω
      else fun t => liftNoise (noise false) idx.2 t ω) = (fun idx ω => Y idx ω.1) := by
    funext idx ω
    rcases idx with ⟨b, k⟩
    cases b <;> rfl
  rw [e]
  exact h'

end Drivers

private theorem continuous_spectral (a : ℝ) (w : (ℕ × ℕ) → ℝ) :
    Continuous (fun s => ∑' k, w k * (modeCoeff (evo a s) k)^2) := by
  have he : (fun s => ∑' k, w k * (modeCoeff (evo a s) k)^2) =
      fun s => (1+a*s)^2 * ∑' k, w k * (modeCoeff profile k)^2 := by
    funext s
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [mode_evo]
    ring
  rw [he]
  fun_prop

theorem fake_solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β₁ β₂ : (ℕ × ℕ) → ℝ → Ω → ℝ) (c : ℝ) (hc : 0 < c) :
    IsStochGMSolution2D (μ.prod aux) 1 1 1 1 1 1 1 1 1 4 4 (11/10)
      (liftNoise β₁) (liftNoise β₂) profile (fun _ => 1) (uPath c) vPath := by
  refine ⟨ae_of_all _ (fun ω => ?_), fun k t ht => ?_⟩
  · let a : ℝ := c * amplitude ω.2
    have ha : 0 ≤ a := mul_nonneg hc.le (abs_nonneg _)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht x _
      exact ⟨mul_nonneg (by have := mul_nonneg ha (mem_Icc.mp ht).1; linarith) (profile_pos x).le,
        zero_lt_one⟩
    · let C := ∫ x in square2D, profile x ^ 2
      let V := ∫ _x in square2D, (1 : ℝ)
      have hC : 0 ≤ C := integral_nonneg (fun _ => sq_nonneg _)
      refine ⟨max ((1+a)^2 * C) V, fun t ht => ?_⟩
      have hu : Continuous (evo a t) := continuous_profile.const_mul _
      refine ⟨continuous_integrableOn_square (hu.pow 2),
        continuous_integrableOn_square ((continuous_const : Continuous (fun _ : ℝ × ℝ => (1 : ℝ))).pow 2),
        ?_, ?_⟩
      · change (∫ x in square2D, (evo a t x)^2) ≤ _
        simp only [evo, mul_pow, integral_const_mul]
        have ht0 : 0 ≤ t := ht.1
        have ht1 : t ≤ 1 := ht.2
        have hu0 : 0 ≤ 1+a*t := by have := mul_nonneg ha ht0; linarith
        have hu1 : 1+a*t ≤ 1+a := by have := mul_le_mul_of_nonneg_left ht1 ha; linarith
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu1 2) hC).trans (le_max_left _ _)
      · simp only [vPath, one_pow]
        exact le_max_right ((1+a)^2 * C) V
    · intro k
      have h : Continuous (fun t => modeCoeff (evo a t) k) := by
        simp only [mode_evo]
        fun_prop
      exact ⟨h.continuousOn, by unfold vPath; exact continuousOn_const⟩
    · exact (continuous_spectral a _).continuousOn.integrableOn_compact isCompact_Icc
    · unfold vPath
      exact continuous_const.continuousOn.integrableOn_compact isCompact_Icc
    · intro x hx
      simp [uPath, evo, vPath]
  · refine ⟨fun ω => witnessU (c*amplitude ω.2) k t, fun ω => witnessV (c*amplitude ω.2) k t,
      modal_u μ β₁ c hc k t ht.1, modal_v μ β₂ c hc k t ht.1, ae_of_all _ (fun ω => ?_)⟩
    let a := c * amplitude ω.2
    constructor
    · change modeCoeff (evo a t) k = modeCoeff profile k +
        (∫ s in (0 : ℝ)..t, (-1 : ℝ) * neumannEigenval k * modeCoeff (evo a s) k +
          modeCoeff (fun x => 1 * (evo a s x)^2 / 1 -
            (1 - (1/2 : ℝ) * 1^2 * stratonovichCorr 4 x) * evo a s x) k) + 1 * witnessU a k t
      simp only [neg_one_mul, one_mul, div_one, one_pow, mul_one, ← correction_eq]
      simp_rw [driftU]
      rw [integral_drift, mode_evo]
      unfold witnessU
      ring
    · change modeCoeff (fun _ => 1) k = modeCoeff (fun _ => 1) k +
        (∫ s in (0 : ℝ)..t, (-1 : ℝ) * neumannEigenval k * modeCoeff (fun _ => 1) k +
          modeCoeff (fun x => 1 * (evo a s x)^2 -
            (1 - (1/2 : ℝ) * 1^2 * stratonovichCorr 4 x) * 1) k) + 1 * witnessV a k t
      simp only [neg_one_mul, one_mul, one_pow, mul_one, ← correction_eq]
      simp_rw [driftV]
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun s : ℝ => (1+a*s)^2 * quad k).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_mul_const, integral_quadratic,
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      unfold witnessV
      ring

theorem paths_distinct {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ.prod aux, (∫ x in square2D, (uPath 1 1 ω x - uPath 2 1 ω x)^2) ≠ 0 := by
  have hp : ∀ᵐ ω ∂μ.prod aux, ω.2 ∈ Ioo (0 : ℝ) 1 := by
    have hf := measurePreserving_snd (μ := μ) (ν := aux)
    apply ae_of_ae_map hf.measurable.aemeasurable
    rw [hf.map_eq]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hp] with ω hω
  have ha : 0 < amplitude ω.2 := by
    unfold amplitude
    exact abs_pos.mpr (inv_ne_zero (ne_of_gt hω.1))
  have he : (fun x => (uPath 1 1 ω x - uPath 2 1 ω x)^2) =
      fun x => amplitude ω.2^2 * profile x^2 := by
    funext x
    unfold uPath evo
    ring
  rw [he, integral_const_mul]
  apply mul_ne_zero (pow_ne_zero _ ha.ne')
  simpa [modeCoeff, neumannEigenfun, neumannNorm1D] using quad_mode_ne_zero (0,0)


end
end GMRefutation

open GMRefutation

-- Problem: arxiv-2103.05400
-- Credit: @apullin
-- The defining squared-error integral is zero on nonintegrable functions.
-- The processes below exploit that behavior at every positive time and mode.
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2103_05400.main) := by
  intro h
  have hEq := h (driversMeasure.prod aux) 1 1 1 1 1 1 1 1 1 4 4 (11/10)
    (liftNoise (noise true)) (liftNoise (noise false)) profile (fun _ => 1)
    (uPath 1) vPath (uPath 2) vPath
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (noise_standard true) (noise_standard false) noise_indep
    continuous_profile.continuousOn continuousOn_const
    (fun x _ => ⟨(profile_pos x).le, zero_lt_one⟩)
    (fake_solution driversMeasure (noise true) (noise false) 1 (by norm_num))
    (fake_solution driversMeasure (noise true) (noise false) 2 (by norm_num))
    1 (by norm_num)
  have hFalse : ∀ᵐ _ ∂driversMeasure.prod aux, False := by
    filter_upwards [hEq, paths_distinct driversMeasure] with ω he hn
    exact hn he.1
  exact hFalse.exists.elim (fun _ hn => hn)
