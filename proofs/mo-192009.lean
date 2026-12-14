import OMAStatements.S_mo_192009

/-
Crux. For every Hausdorff, second-countable, locally compact topological group G
with its Borel measurable space, every compact subgroup K, and the Borel
quotient G ⧸ K equipped with the pushforward of left Haar measure, the complex
linear span of {regularTranslate K g f | g ∈ G, f ∈ L²(G ⧸ K), and
∀ k : K, regularTranslate K k f = f} is dense in L²(G ⧸ K).
-/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Manifold lp Pointwise Topology ComplexConjugate
open OMA.S_mo_192009

noncomputable section

namespace OMA

section Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (K : Subgroup G) [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]

private abbrev quotientProjection : G → G ⧸ K := QuotientGroup.mk

variable (G) in
private abbrev leftHaarMeasure : Measure G := Measure.haar

private abbrev quotientL2 := Lp ℂ 2 (quotientHaar K)

private lemma mk_mul (g : G) (k : K) : (quotientProjection K) (g * k) = (quotientProjection K) g := by
  rw [QuotientGroup.eq]
  simpa using K.inv_mem k.property

private lemma preimage_mk_image (A : Set G) : (quotientProjection K) ⁻¹' ((quotientProjection K) '' A) = A * (K : Set G) := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨y, hy, y⁻¹ * x, QuotientGroup.eq.mp he, by simp⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨y, hy, (mk_mul K y ⟨z, hz⟩).symm⟩

private lemma quotient_proper (hK : IsCompact (K : Set G)) : IsProperMap (quotientProjection K) := by
  haveI : IsClosed (K : Set G) := hK.isClosed
  refine isProperMap_iff_isCompact_preimage.mpr ⟨QuotientGroup.continuous_mk, ?_⟩
  intro A hA
  obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds (1 : G)
  let U : G → Set (G ⧸ K) := fun g => (quotientProjection K) '' ((g * ·) '' interior C)
  have ho (g : G) : IsOpen (U g) :=
    QuotientGroup.isOpenMap_coe _ ((Homeomorph.mulLeft g).isOpenMap _ isOpen_interior)
  have hu : A ⊆ ⋃ g, U g := by
    intro x _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact mem_iUnion.mpr ⟨g, g, ⟨1, mem_interior_iff_mem_nhds.mpr hCn, mul_one g⟩, rfl⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover U ho hu
  refine (s.finite_toSet.isCompact_biUnion (f := fun g : G => ((g * ·) '' C) * (K : Set G)) fun g _ =>
      (hC.image (continuous_const.mul continuous_id)).mul hK).of_isClosed_subset
        (hA.isClosed.preimage QuotientGroup.continuous_mk) ?_
  intro x hx
  obtain ⟨g, hg, hU⟩ := mem_iUnion₂.mp (hs hx)
  refine mem_iUnion₂.mpr ⟨g, hg, ?_⟩
  change x ∈ (quotientProjection K) ⁻¹' ((quotientProjection K) '' ((g * ·) '' interior C)) at hU
  rw [preimage_mk_image K] at hU
  exact mul_subset_mul (image_mono interior_subset) Subset.rfl hU

private lemma quotient_finite_compacts (hK : IsCompact (K : Set G)) :
    IsFiniteMeasureOnCompacts (quotientHaar K) := by
  haveI : IsClosed (K : Set G) := hK.isClosed
  constructor
  intro A hA
  rw [quotientHaar, Measure.map_apply QuotientGroup.continuous_mk.measurable hA.isClosed.measurableSet]
  exact ((quotient_proper K hK).isCompact_preimage hA).measure_lt_top

private lemma translate_preserving (g : G) :
    MeasurePreserving (fun x : G ⧸ K => g⁻¹ • x) (quotientHaar K) (quotientHaar K) := by
  have hm : Measurable (quotientProjection K) := QuotientGroup.continuous_mk.measurable
  refine ⟨(continuous_const_smul _).measurable, ?_⟩
  have hg := measurePreserving_mul_left (leftHaarMeasure G) g⁻¹
  rw [quotientHaar, Measure.map_map (continuous_const_smul g⁻¹).measurable hm]
  change Measure.map ((quotientProjection K) ∘ (g⁻¹ * ·)) (leftHaarMeasure G) = Measure.map (quotientProjection K) (leftHaarMeasure G)
  rw [← Measure.map_map hm hg.measurable, hg.map_eq]

private lemma translate_indicator (g : G) {A : Set (G ⧸ K)}
    (hA : MeasurableSet A) (hAf : quotientHaar K A ≠ ⊤) :
    regularTranslate K g (indicatorConstLp 2 hA hAf (1 : ℂ)) =
      indicatorConstLp 2 (hA.preimage (translate_preserving K g).measurable)
        (by rwa [(translate_preserving K g).measure_preimage hA.nullMeasurableSet]) (1 : ℂ) :=
  Lp.indicatorConstLp_compMeasurePreserving hA hAf 1 (translate_preserving K g)

private lemma compact_uniform_right {H : G → ℂ} (hH : Continuous H)
    (hHc : HasCompactSupport H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (1 : G), ∀ y : G, ‖H (y * t) - H y‖ < ε := by
  letI : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  have hv : {(x, y) : G × G | dist (H x) (H y) < ε} ∈ uniformity G :=
    (hHc.uniformContinuous_of_continuous hH) (Metric.dist_mem_uniformity hε)
  change _ ∈ Filter.comap (fun p : G × G => p.1⁻¹ * p.2) (𝓝 (1 : G)) at hv
  obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp hv
  filter_upwards [hU] with t ht y
  have hp : dist (H y) (H (y * t)) < ε :=
    hsub (a := (y, y * t)) (show y⁻¹ * (y * t) ∈ U by simpa using ht)
  rwa [dist_comm, dist_eq_norm] at hp

private lemma compact_near_one {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ C : Set G, IsCompact C ∧ C ∈ 𝓝 (1 : G) ∧ C ⊆ U ∧
      (∀ t : G, t⁻¹ ∈ C ↔ t ∈ C) := by
  have hUi : Inv.inv ⁻¹' U ∈ 𝓝 (1 : G) := by
    exact (continuous_inv.tendsto (1 : G)) (by simpa using hU)
  obtain ⟨C, ⟨hCn, hCc⟩, hCU⟩ := (compact_basis_nhds (1 : G)).mem_iff.mp (inter_mem hU hUi)
  refine ⟨C ∪ C⁻¹, hCc.union hCc.inv, mem_of_superset hCn subset_union_left, ?_, ?_⟩
  · intro t ht
    rcases ht with ht | ht
    · exact (hCU ht).1
    · simpa using (hCU ht).2
  · intro t
    change (t⁻¹ ∈ C ∨ t⁻¹⁻¹ ∈ C) ↔ (t ∈ C ∨ t⁻¹ ∈ C)
    simp [or_comm]

private def doubleSaturate (C : Set G) : Set G := (K : Set G) * C * (K : Set G)

private lemma subset_doubleSaturate (C : Set G) : C ⊆ doubleSaturate K C := by
  intro t ht
  simpa [doubleSaturate] using (Set.mul_mem_mul (Set.mul_mem_mul K.one_mem ht) K.one_mem :
    (1 : G) * t * 1 ∈ doubleSaturate K C)

private lemma inv_mem_doubleSaturate {C : Set G} (hC : ∀ t : G, t⁻¹ ∈ C ↔ t ∈ C)
    (t : G) : t⁻¹ ∈ doubleSaturate K C ↔ t ∈ doubleSaturate K C := by
  have h (a : G) (ha : a ∈ doubleSaturate K C) : a⁻¹ ∈ doubleSaturate K C := by
    obtain ⟨_, ⟨k, hk, c, hc, rfl⟩, l, hl, rfl⟩ := ha
    simpa only [doubleSaturate, mul_inv_rev, mul_assoc] using
      (Set.mul_mem_mul (Set.mul_mem_mul (K.inv_mem hl) ((hC c).2 hc)) (K.inv_mem hk) :
        l⁻¹ * c⁻¹ * k⁻¹ ∈ doubleSaturate K C)
  exact ⟨fun ht => inv_inv t ▸ h t⁻¹ ht, h t⟩

private lemma mul_mem_doubleSaturate_iff {C : Set G} (k : K) (t : G) :
    (k : G) * t ∈ doubleSaturate K C ↔ t ∈ doubleSaturate K C := by
  have h (l : K) (a : G) (ha : a ∈ doubleSaturate K C) :
      (l : G) * a ∈ doubleSaturate K C := by
    obtain ⟨_, ⟨b, hb, c, hc, rfl⟩, d, hd, rfl⟩ := ha
    simpa only [doubleSaturate, mul_assoc] using (Set.mul_mem_mul
      (Set.mul_mem_mul (K.mul_mem l.property hb) hc) hd :
        ((l : G) * b) * c * d ∈ doubleSaturate K C)
  exact ⟨fun ht => by simpa using h k⁻¹ _ ht, h k t⟩

private lemma doubleSaturate_mul_K (C : Set G) :
    doubleSaturate K C * (K : Set G) = doubleSaturate K C := by
  rw [doubleSaturate, mul_assoc ((K : Set G) * C)]
  congr 1
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact K.mul_mem ha hb
  · intro hx
    exact ⟨x, hx, 1, K.one_mem, mul_one _⟩

private lemma translated_kernel {F H : G → ℂ} (hF : StronglyMeasurable F)
    (hFl : ∀ A : Set G, IsCompact A → IntegrableOn F A (leftHaarMeasure G))
    (hH : Continuous H) (hHc : HasCompactSupport H)
    {S : Set G} (hSc : IsCompact S) (hSi : ∀ t : G, t⁻¹ ∈ S ↔ t ∈ S)
    (hzero : ∀ g : G, ∫ y in {y | g⁻¹ * y ∈ S}, F y ∂(leftHaarMeasure G) = 0) :
    ∫ y, (∫ t in S, H (y * t) ∂(leftHaarMeasure G)) * F y ∂(leftHaarMeasure G) = 0 := by
  classical
  let A := tsupport H
  let B := A * S
  have hBm : MeasurableSet B := (hHc.mul hSc).isClosed.measurableSet
  have hSm := hSc.isClosed.measurableSet
  let f : G → G → ℂ := fun g y => if g⁻¹ * y ∈ S then H g * F y else 0
  have hfi : Integrable (Function.uncurry f) (Measure.prod (leftHaarMeasure G) (leftHaarMeasure G)) := by
    have hb := (hFl B (hHc.mul hSc)).norm
    have hb' : Integrable (B.indicator fun y => ‖F y‖) (leftHaarMeasure G) := (integrable_indicator_iff hBm).2 hb
    refine ((hH.integrable_of_hasCompactSupport hHc).norm.mul_prod hb').mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      exact Measurable.ite (hSm.preimage (by fun_prop)) ((hH.measurable.comp measurable_fst).mul (hF.measurable.comp measurable_snd))
        measurable_const
    · apply Eventually.of_forall
      rintro ⟨g, y⟩
      by_cases hgy : g⁻¹ * y ∈ S
      · by_cases hg : g ∈ A
        · have hy : y ∈ B := by simpa using Set.mul_mem_mul hg hgy
          simp [f, hgy, Set.indicator_of_mem hy, norm_mul]
        · have hz : H g = 0 := image_eq_zero_of_notMem_tsupport hg
          simp [f, hz]
      · simpa [f, hgy] using mul_nonneg (norm_nonneg (H g))
          (Set.indicator_nonneg (fun _ _ => norm_nonneg _) y)
  -- Integrate first in the variable appearing in the translated indicator.
  have hfirst (g : G) : ∫ y, f g y ∂(leftHaarMeasure G) = 0 := by
    have hm : MeasurableSet {y | g⁻¹ * y ∈ S} := hSm.preimage (by fun_prop)
    change ∫ y, ({y | g⁻¹ * y ∈ S} : Set G).indicator (fun y => H g * F y) y ∂(leftHaarMeasure G) = 0
    rw [integral_indicator hm, integral_const_mul, hzero g, mul_zero]
  -- Changing variables by left translation rewrites the other iterated integral.
  have hsecond (y : G) : ∫ g, f g y ∂(leftHaarMeasure G) = (∫ t in S, H (y * t) ∂(leftHaarMeasure G)) * F y := by
    rw [← integral_mul_left_eq_self (μ := (leftHaarMeasure G)) (fun g => f g y) y]
    have hh (t : G) : f (y * t) y = S.indicator (fun t => H (y * t) * F y) t := by
      simp [f, mul_inv_rev, mul_assoc, hSi, Set.indicator_apply]
    simp_rw [hh]
    rw [integral_indicator hSm, integral_mul_const]
  simp_rw [← hsecond]
  rw [← integral_integral_swap hfi]
  simp [hfirst]

private lemma annihilates_compact_tests (hK : IsCompact (K : Set G))
    {F H : G → ℂ} (hF : StronglyMeasurable F)
    (hFl : ∀ A : Set G, IsCompact A → IntegrableOn F A (leftHaarMeasure G))
    (hH : Continuous H) (hHc : HasCompactSupport H)
    (hHK : ∀ y : G, ∀ k : K, H (y * k) = H y)
    (hzero : ∀ C : Set G, IsCompact C → ∀ g : G,
      ∫ y in {y | g⁻¹ * y ∈ doubleSaturate K C}, F y ∂(leftHaarMeasure G) = 0) :
    ∫ y, H y * F y ∂(leftHaarMeasure G) = 0 := by
  classical
  obtain ⟨C₀, hC₀c, hC₀n⟩ := exists_compact_mem_nhds (1 : G)
  let S₀ := doubleSaturate K C₀
  have hS₀c : IsCompact S₀ := (hK.mul hC₀c).mul hK
  let B := tsupport H ∪ tsupport H * S₀
  have hBc : IsCompact B := hHc.union (hHc.mul hS₀c)
  have hBm := hBc.isClosed.measurableSet
  let M : ℝ := ∫ y in B, ‖F y‖ ∂(leftHaarMeasure G)
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hFi : Integrable (B.indicator fun y => ‖F y‖) (leftHaarMeasure G) :=
    (integrable_indicator_iff hBm).mpr (hFl B hBc).norm
  have hHFi : Integrable (fun y => H y * F y) (leftHaarMeasure G) := by
    obtain ⟨R, hR⟩ := hHc.exists_bound_of_continuous hH
    refine (hFi.const_mul R).mono' (hH.measurable.mul hF.measurable).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ B
    · simpa [hy, norm_mul] using mul_le_mul_of_nonneg_right (hR y) (norm_nonneg (F y))
    · have hz : H y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (Or.inl h))
      simp [hy, hz]
  by_contra hne
  let δ := ‖∫ y, H y * F y ∂(leftHaarMeasure G)‖
  have hδ : 0 < δ := norm_pos_iff.mpr hne
  let ε := δ / (M + 1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  obtain ⟨C, hCc, hCn, hCsub, hCi⟩ :=
    compact_near_one (inter_mem hC₀n (compact_uniform_right hH hHc hε))
  let S := doubleSaturate K C
  have hSc : IsCompact S := (hK.mul hCc).mul hK
  have hSn : S ∈ 𝓝 (1 : G) := mem_of_superset hCn (subset_doubleSaturate K C)
  have hSm := hSc.isClosed.measurableSet
  have hSsub : S ⊆ S₀ := mul_subset_mul (mul_subset_mul Subset.rfl
    (fun _ ht => (hCsub ht).1)) Subset.rfl
  have hunif (y t : G) (ht : t ∈ S) : ‖H (y * t) - H y‖ ≤ ε := by
    obtain ⟨_, ⟨k, hk, c, hc, rfl⟩, l, hl, rfl⟩ := ht
    rw [← mul_assoc y (k * c) l, hHK _ ⟨l, hl⟩, ← mul_assoc y k c, ← hHK y ⟨k, hk⟩]
    exact ((hCsub hc).2 (y * k)).le
  let r : ℝ := Measure.real (leftHaarMeasure G) S
  have hr : 0 < r := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds (leftHaarMeasure G) hSn).ne'
    hSc.measure_ne_top
  -- The right-K-invariant test function is uniformly close to its Haar average over S.
  let J : G → ℂ := fun y => (↑r : ℂ)⁻¹ * ∫ t in S, H (y * t) ∂(leftHaarMeasure G)
  have hJ : StronglyMeasurable J := by
    have hh : StronglyMeasurable (fun z : G × G => H (z.1 * z.2)) :=
      (hH.comp (continuous_fst.mul continuous_snd)).stronglyMeasurable
    exact stronglyMeasurable_const.mul (hh.integral_prod_right' (ν := Measure.restrict (leftHaarMeasure G) S))
  have hJzero : ∫ y, J y * F y ∂(leftHaarMeasure G) = 0 := by
    simp only [J, mul_assoc, integral_const_mul]
    rw [translated_kernel hF hFl hH hHc hSc (inv_mem_doubleSaturate K hCi) (hzero C hCc),
      mul_zero]
  have hJoff (y : G) (hy : y ∉ B) : J y = 0 := by
    have ht (t : G) (htS : t ∈ S) : H (y * t) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      apply hy
      right
      have hi := (inv_mem_doubleSaturate K hCi t).2 htS
      simpa using Set.mul_mem_mul hmem (hSsub hi)
    have hJU : ∫ t in S, H (y * t) ∂(leftHaarMeasure G) = 0 := by
      refine integral_eq_zero_of_ae ?_
      exact (ae_restrict_iff' hSm).mpr (Eventually.of_forall ht)
    simp [J, hJU]
  have hJclose (y : G) : ‖J y - H y‖ ≤ ε := by
    have hi : IntegrableOn (fun t => H (y * t)) S (leftHaarMeasure G) :=
      (hH.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact hSc
    have hic : IntegrableOn (fun _ : G => H y) S (leftHaarMeasure G) := integrableOn_const hSc.measure_ne_top
    have he : J y - H y = (↑r : ℂ)⁻¹ * (∫ t in S, (H (y * t) - H y) ∂(leftHaarMeasure G)) := by
      rw [integral_sub hi hic, setIntegral_const]
      simp only [J, mul_sub, Complex.real_smul, ← show Measure.real (leftHaarMeasure G) S = r from rfl]
      rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hr.ne'), one_mul]
    rw [he, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hb := norm_setIntegral_le_of_norm_le_const (μ := (leftHaarMeasure G)) hSc.measure_lt_top (hunif y)
    calc
      r⁻¹ * ‖∫ t in S, (H (y * t) - H y) ∂(leftHaarMeasure G)‖ ≤ r⁻¹ * (r * ε) :=
        mul_le_mul_of_nonneg_left (by simpa only [r, mul_comm ε] using hb) (inv_nonneg.mpr hr.le)
      _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  let W : G → ℂ := fun y => (H y - J y) * F y
  have hWb (y : G) : ‖W y‖ ≤ ε * B.indicator (fun y => ‖F y‖) y := by
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy, show W y = (H y - J y) * F y from rfl, norm_mul, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (hJclose y) (norm_nonneg _)
    · have hz : H y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (Or.inl h))
      simp [W, hz, hJoff y hy, hy]
  have hWi : Integrable W (leftHaarMeasure G) := (hFi.const_mul ε).mono'
    ((hH.stronglyMeasurable.sub hJ).mul hF).aestronglyMeasurable (Eventually.of_forall hWb)
  have hJF : Integrable (fun y => J y * F y) (leftHaarMeasure G) := by
    convert hHFi.sub hWi using 1
    ext y
    simp [W, sub_mul]
  have heq : (∫ y, W y ∂(leftHaarMeasure G)) = ∫ y, H y * F y ∂(leftHaarMeasure G) := by
    simp only [W, sub_mul]
    rw [integral_sub hHFi hJF, hJzero, sub_zero]
  have hbound : δ ≤ ε * M := calc
    δ = ‖∫ y, W y ∂(leftHaarMeasure G)‖ := by rw [heq]
    _ ≤ ∫ y, ‖W y‖ ∂(leftHaarMeasure G) := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ε * B.indicator (fun y => ‖F y‖) y ∂(leftHaarMeasure G) :=
      integral_mono hWi.norm (hFi.const_mul ε) hWb
    _ = ε * M := by rw [integral_const_mul, integral_indicator hBm]
  have hrw : ε * (M + 1) = δ := div_mul_cancel₀ δ (by linarith)
  nlinarith

private def fixedTranslates : Set (quotientL2 K) :=
  {w | ∃ (g : G) (f : (quotientL2 K)), (∀ k : K, regularTranslate K (k : G) f = f) ∧
    regularTranslate K g f = w}

private lemma fixedTranslates_dense (hK : IsCompact (K : Set G)) :
    (Submodule.span ℂ (fixedTranslates K)).topologicalClosure = ⊤ := by
  classical
  haveI : IsClosed (K : Set G) := hK.isClosed
  letI : IsFiniteMeasureOnCompacts (quotientHaar K) := quotient_finite_compacts K hK
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro f hf
  have horth := (Submodule.mem_orthogonal _ f).mp hf
  let F : G → ℂ := f ∘ (quotientProjection K)
  have hq : MeasurePreserving (quotientProjection K) (leftHaarMeasure G) (quotientHaar K) := ⟨QuotientGroup.continuous_mk.measurable, rfl⟩
  have hF : StronglyMeasurable F := (Lp.stronglyMeasurable f).comp_measurable hq.measurable
  have hF₂ : MemLp F 2 (leftHaarMeasure G) := (Lp.memLp f).comp_measurePreserving hq
  have hFl (A : Set G) (hA : IsCompact A) : IntegrableOn F A (leftHaarMeasure G) :=
    (integrableOn_Lp_of_measure_ne_top (hF₂.toLp F) (by norm_num) hA.measure_ne_top).congr
      (hF₂.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self))
  have hzero (C : Set G) (hC : IsCompact C) (g : G) :
      ∫ y in {y | g⁻¹ * y ∈ doubleSaturate K C}, F y ∂(leftHaarMeasure G) = 0 := by
    let S := doubleSaturate K C
    let U := (quotientProjection K) '' S
    have hUc : IsCompact U := ((hK.mul hC).mul hK).image QuotientGroup.continuous_mk
    have hUm := hUc.isClosed.measurableSet
    have hUf := hUc.measure_ne_top (μ := quotientHaar K)
    have hS : (quotientProjection K) ⁻¹' U = S := (preimage_mk_image K S).trans (doubleSaturate_mul_K K C)
    let W := indicatorConstLp 2 hUm hUf (1 : ℂ)
    have hW (k : K) : regularTranslate K (k : G) W = W := by
      have hpre : (fun x : G ⧸ K => (k : G)⁻¹ • x) ⁻¹' U = U := by
        ext x
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
        change (quotientProjection K) ((k : G)⁻¹ * y) ∈ U ↔ (quotientProjection K) y ∈ U
        change ((k : G)⁻¹ * y) ∈ (quotientProjection K) ⁻¹' U ↔ y ∈ (quotientProjection K) ⁻¹' U
        rw [hS]
        exact mul_mem_doubleSaturate_iff K k⁻¹ y
      unfold W
      rw [translate_indicator K]
      exact Lp.ext (by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hUm) (hμs := hUf) (c := (1 : ℂ)),
          indicatorConstLp_coeFn (p := 2) (hs := hUm.preimage (translate_preserving K k).measurable)
            (hμs := by rwa [(translate_preserving K k).measure_preimage hUm.nullMeasurableSet])
            (c := (1 : ℂ))]
          with x hx hx'
        rw [hx, hx', hpre])
    have hv := horth _ (Submodule.subset_span (show regularTranslate K g W ∈ fixedTranslates K
      from ⟨g, W, hW, rfl⟩))
    change inner ℂ (regularTranslate K g (indicatorConstLp 2 hUm hUf (1 : ℂ))) f = 0 at hv
    rw [translate_indicator K, L2.inner_indicatorConstLp_one] at hv
    let A := (fun x : G ⧸ K => g⁻¹ • x) ⁻¹' U
    have hAm : MeasurableSet A := hUm.preimage (translate_preserving K g).measurable
    change ∫ x in A, f x ∂quotientHaar K = 0 at hv
    rw [← integral_indicator hAm] at hv
    have hv' : (∫ x, A.indicator f x ∂Measure.map (quotientProjection K) (leftHaarMeasure G)) = 0 := hv
    rw [integral_map hq.measurable.aemeasurable
      ((Lp.stronglyMeasurable f).indicator hAm).aestronglyMeasurable] at hv'
    have hpre : (quotientProjection K) ⁻¹' A = {y | g⁻¹ * y ∈ S} := by
      ext y
      change g⁻¹ * y ∈ (quotientProjection K) ⁻¹' U ↔ _
      rw [hS]
      rfl
    rw [← hpre, ← integral_indicator (hAm.preimage hq.measurable)]
    calc
      (∫ y, ((quotientProjection K) ⁻¹' A).indicator F y ∂(leftHaarMeasure G)) = (∫ y, A.indicator f ((quotientProjection K) y) ∂(leftHaarMeasure G)) :=
        integral_congr_ae (Eventually.of_forall fun y => Set.indicator_comp_right (quotientProjection K))
      _ = 0 := hv'
  let Z : Set (quotientL2 K) := {v | inner ℂ v f = 0}
  have hZ : IsClosed Z := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have htest {h : G ⧸ K → ℂ} (hc : HasCompactSupport h) (hh : Continuous h)
      (h₂ : MemLp h 2 (quotientHaar K)) : h₂.toLp h ∈ Z := by
    let H : G → ℂ := fun y => conj (h ((quotientProjection K) y))
    have hH : Continuous H := Complex.continuous_conj.comp (hh.comp QuotientGroup.continuous_mk)
    have hHc : HasCompactSupport H :=
      ((quotient_proper K hK).isCompact_preimage hc).of_isClosed_subset isClosed_closure
        (closure_minimal (by
          intro y hy
          change conj (h ((quotientProjection K) y)) ≠ 0 at hy
          exact subset_tsupport _ (by simpa using hy)) (isClosed_closure.preimage
            QuotientGroup.continuous_mk))
    have hHK (y : G) (k : K) : H (y * k) = H y := by simp only [H, mk_mul K y k]
    have he := annihilates_compact_tests K hK hF hFl hH hHc hHK hzero
    change inner ℂ (h₂.toLp h) f = 0
    rw [L2.inner_def]
    calc
      (∫ x, inner ℂ (h₂.toLp h x) (f x) ∂quotientHaar K) =
          ∫ x, conj (h x) * f x ∂quotientHaar K := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx]
        simp [RCLike.inner_apply, mul_comm]
      _ = ∫ y, H y * F y ∂(leftHaarMeasure G) :=
        integral_map hq.measurable.aemeasurable
          ((Complex.continuous_conj.comp hh).stronglyMeasurable.mul
            (Lp.stronglyMeasurable f)).aestronglyMeasurable
      _ = 0 := he
  have hz : f ∈ Z := by
    rw [← hZ.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨h, hc, he, hh, h₂⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε))
    refine ⟨h₂.toLp h, htest hc hh h₂, ?_⟩
    rw [dist_eq_norm]
    have hnorm : ‖f - h₂.toLp h‖ = (eLpNorm (⇑f - h) 2 (quotientHaar K)).toReal := by
      calc
        ‖f - h₂.toLp h‖ = ‖((Lp.memLp f).sub h₂).toLp (⇑f - h)‖ := by
          rw [MemLp.toLp_sub (Lp.memLp f) h₂, Lp.toLp_coeFn f (Lp.memLp f)]
        _ = _ := Lp.norm_toLp _ ((Lp.memLp f).sub h₂)
    rw [hnorm]
    refine lt_of_le_of_lt (ENNReal.toReal_mono ENNReal.ofReal_ne_top he) ?_
    rw [ENNReal.toReal_ofReal (half_pos hε).le]
    linarith
  exact (Submodule.mem_bot ℂ).mpr (inner_self_eq_zero.mp hz)

private lemma spherical_fibers (hK : IsCompact (K : Set G))
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (D : IrreducibleDecomposition K μ) :
    ∀ᵐ x ∂μ, ∃ v : (D.V x).toSubmodule, v ≠ 0 ∧ ∀ k : K, D.π x (k : G) v = v := by
  classical
  haveI : IsClosed (K : Set G) := hK.isClosed
  letI : IsFiniteMeasureOnCompacts (quotientHaar K) := quotient_finite_compacts K hK
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨T, hTsub, hTc, hTd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (fixedTranslates K)).exists_countable_dense_subset
  letI : Countable T := hTc.to_subtype
  have hw (i : T) : ∃ (g : G) (f : (quotientL2 K)), (∀ k : K, regularTranslate K (k : G) f = f) ∧
      regularTranslate K g f = (i : (quotientL2 K)) := hTsub i.property
  choose g f hf hgf using hw
  let w (i : T) : (quotientL2 K) := regularTranslate K (g i) (f i)
  have hwT : range w = T := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      change regularTranslate K (g i) (f i) ∈ T
      rw [hgf i]
      exact i.property
    · intro hz
      exact ⟨⟨z, hz⟩, hgf ⟨z, hz⟩⟩
  have hspan : (Submodule.span ℂ (range w)).topologicalClosure = ⊤ := by
    apply top_unique
    rw [← fixedTranslates_dense K hK]
    apply closure_minimal
    · apply Submodule.span_le.mpr
      exact hTd.trans (closure_mono (hwT.symm.le.trans Submodule.subset_span))
    · exact Submodule.isClosed_topologicalClosure _
  let P (x : X) := (D.V x).toSubmodule.orthogonalProjectionOnto
  let u (i : T) : Lp FiberSpace 2 μ := D.identify (f i)
  let v (i : T) (x : X) : (D.V x).toSubmodule := P x (u i x)
  have hmem : ∀ᵐ x ∂μ, ∀ i : T, u i x ∈ (D.V x).toSubmodule :=
    ae_all_iff.mpr fun i => (D.identify (f i)).property
  have hcoe : ∀ᵐ x ∂μ, ∀ i : T, (v i x : FiberSpace) = u i x := by
    filter_upwards [hmem] with x hx i
    exact congrArg Subtype.val ((D.V x).toSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨u i x, hx i⟩)
  obtain ⟨A, hAc, hAd⟩ := TopologicalSpace.exists_countable_dense (↥(K : Set G))
  letI : Countable A := hAc.to_subtype
  have hfixed_countable : ∀ᵐ x ∂μ, ∀ (i : T) (k : A),
      (u i x) = (D.π x ((k : K) : G) (v i x) : FiberSpace) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
    have he := D.intertwines ((k : K) : G) (f i)
    rw [hf i (k : K)] at he
    exact he
  -- B consists of the fibers on which the countably many fixed sections all vanish.
  let B := {x | ∀ i : T, u i x = 0}
  have hBm : MeasurableSet B := by
    have he : B = ⋂ i : T, {x | ‖u i x‖ = 0} := by
      ext x
      simp [B]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun (Lp.stronglyMeasurable (u i)).norm.measurable measurable_const
  have hvan (i : T) : ∀ᵐ x ∂μ, x ∈ B → (D.identify (w i) : Lp FiberSpace 2 μ) x = 0 := by
    filter_upwards [D.intertwines (g i) (f i)] with x hx hxB
    have h0 : u i x = 0 := hxB i
    change (D.identify (w i) : Lp FiberSpace 2 μ) x = (D.π x (g i) (P x (u i x)) : FiberSpace) at hx
    simpa [h0] using hx
  have hsect (s : squareIntegrableSections μ D.V)
      (hs : ∀ᵐ x ∂μ, x ∉ B → (s : Lp FiberSpace 2 μ) x = 0) : s = 0 := by
    let z := D.identify.symm s
    have hz (i : T) : inner ℂ (w i) z = 0 := by
      rw [← D.identify.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      change inner ℂ (D.identify (w i) : Lp FiberSpace 2 μ) (s : Lp FiberSpace 2 μ) = 0
      rw [L2.inner_def]
      apply integral_eq_zero_of_ae
      filter_upwards [hvan i, hs] with x hi hxs
      by_cases hx : x ∈ B
      · simp [hi hx]
      · simp [hxs hx]
    have ho : z ∈ (Submodule.span ℂ (range w))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a ha => obtain ⟨i, rfl⟩ := ha; exact hz i
      | zero => simp
      | add a b _ _ ha hb => simp [inner_add_left, ha, hb]
      | smul c a _ ha => simp [inner_smul_left, ha]
    rw [Submodule.topologicalClosure_eq_top_iff] at hspan
    rw [hspan] at ho
    have hzo : z = 0 := (Submodule.mem_bot ℂ).mp ho
    apply D.identify.symm.injective
    simpa only [z, map_zero] using hzo
  -- Cut off the projected coordinate vectors on finite-measure pieces of B.
  have hbasis (n j : ℕ) : ∀ᵐ x ∂μ, x ∈ B ∩ spanningSets μ j →
      P x (lp.single 2 n (1 : ℂ)) = 0 := by
    let b : FiberSpace := lp.single 2 n (1 : ℂ)
    let C := B ∩ spanningSets μ j
    have hCm : MeasurableSet C := hBm.inter (measurableSet_spanningSets μ j)
    have hCf : μ C < ⊤ := (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ j)
    letI : IsFiniteMeasure (μ.restrict C) := ⟨by simpa [Measure.restrict_apply] using hCf⟩
    let p (x : X) : FiberSpace := P x b
    have hp : MemLp p 2 (μ.restrict C) :=
      MemLp.of_bound (D.measurableProjections b).restrict ‖b‖
        (Eventually.of_forall fun x => (D.V x).toSubmodule.norm_starProjection_apply_le b)
    have hpC := (memLp_indicator_iff_restrict hCm).mpr hp
    let s₀ := hpC.toLp (C.indicator p)
    have hs₀ : ∀ᵐ x ∂μ, s₀ x = C.indicator p x := hpC.coeFn_toLp
    let s : squareIntegrableSections μ D.V := ⟨s₀, by
      filter_upwards [hs₀] with x hx
      rw [hx]
      by_cases hc : x ∈ C
      · exact (Set.indicator_of_mem hc p).symm ▸ (P x b).property
      · simp [hc]⟩
    have hs : s = 0 := hsect s (by
      filter_upwards [hs₀] with x hx h
      change s₀ x = 0
      rw [hx, Set.indicator_of_notMem (fun hc => h hc.1)])
    have hs₀zero : s₀ = 0 := congrArg Subtype.val hs
    filter_upwards [hs₀, Lp.coeFn_zero FiberSpace 2 μ] with x hx hz hxc
    apply Subtype.ext
    rw [Set.indicator_of_mem hxc] at hx
    rw [hs₀zero] at hx
    change (P x b : FiberSpace) = 0
    exact hx.symm.trans (by simpa only [Pi.zero_apply] using hz)
  have hbad : ∀ᵐ x ∂μ, x ∉ B := by
    filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hbasis n)), D.irreducible]
      with x hx hi hxB
    have hP : P x = 0 := by
      apply lp.ext_continuousLinearMap (by norm_num)
      intro n
      apply ContinuousLinearMap.ext
      intro c
      obtain ⟨j, hj⟩ : ∃ j, x ∈ spanningSets μ j := by
        have : x ∈ ⋃ j, spanningSets μ j := by rw [iUnion_spanningSets]; trivial
        simpa only [mem_iUnion] using this
      have hzero := hx n j ⟨hxB, hj⟩
      have hc : (lp.single 2 n c : FiberSpace) = c • (lp.single 2 n (1 : ℂ) : FiberSpace) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      change P x (lp.single 2 n c) = 0
      rw [hc, map_smul, hzero, smul_zero]
    letI : Nontrivial (D.V x).toSubmodule := hi.1
    obtain ⟨a, ha⟩ := exists_ne (0 : (D.V x).toSubmodule)
    apply ha
    have he := (D.V x).toSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self a
    change P x (a : FiberSpace) = a at he
    simpa [hP] using he.symm
  filter_upwards [hcoe, hfixed_countable, hbad, D.irreducible] with x hx hfK hnx hi
  have hex : ∃ i : T, u i x ≠ 0 := by
    by_contra h
    apply hnx
    exact fun i => by by_contra hi; exact h ⟨i, hi⟩
  obtain ⟨i, hi'⟩ := hex
  refine ⟨v i x, fun hz => hi' ((hx i).symm.trans (by rw [hz]; rfl)), ?_⟩
  have he : (fun k : K => D.π x (k : G) (v i x)) = fun _ => v i x := by
    apply DenseRange.equalizer (f := (Subtype.val : A → K)) (by simpa using hAd)
      ((hi.2.1 (v i x)).comp continuous_subtype_val) continuous_const
    funext k
    exact Subtype.ext ((hfK i k).symm.trans (hx i).symm)
  exact congr_fun he

end Quotient

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_192009.main := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ K _ _ hK _ X _ μ _ D
  exact OMA.spherical_fibers K hK μ D
