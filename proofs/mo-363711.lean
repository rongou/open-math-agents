import OMAStatements.S_mo_363711

/-
Crux: On the type Ω of all countable subsets of ℝ≥0, there exist a measurable
space m and a probability measure P on (Ω, m) such that for every t : ℝ≥0,
the set {ω : Ω | t ∈ ω.val} is measurable and has P-measure one.
For each countable collection of times, the corresponding membership
constraints have a common tail, witnessed by the union of the collections.
-/

open MeasureTheory ProbabilityTheory Set Filter
open OMA.S_mo_363711
open scoped BigOperators ENNReal NNReal Topology

namespace OMA

universe u

private structure Samples : Type u where
  val : Set ℝ≥0
  property : val.Countable

private def Large (s : Set Samples.{u}) : Prop :=
  ∃ a : Samples.{u}, ∀ b : Samples.{u}, a.val ⊆ b.val → b ∈ s

private theorem large_univ : Large (univ : Set Samples.{u}) :=
  ⟨⟨∅, countable_empty⟩, fun _ _ => mem_univ _⟩

private theorem large_mono {s t : Set Samples.{u}} (h : Large s) (hst : s ⊆ t) :
    Large t := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun b hb => hst (ha b hb)⟩

private theorem large_nonempty {s : Set Samples.{u}} (h : Large s) : s.Nonempty := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha a Subset.rfl⟩

private theorem large_inter {s t : Set Samples.{u}} (hs : Large s) (ht : Large t) :
    Large (s ∩ t) := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  refine ⟨⟨a.val ∪ b.val, a.property.union b.property⟩, fun c hc => ?_⟩
  exact ⟨ha c (subset_union_left.trans hc), hb c (subset_union_right.trans hc)⟩

private theorem large_iInter {s : ℕ → Set Samples.{u}} (hs : ∀ n, Large (s n)) :
    Large (⋂ n, s n) := by
  choose a ha using hs
  refine ⟨⟨⋃ n, (a n).val, countable_iUnion fun n => (a n).property⟩, fun b hb => ?_⟩
  exact mem_iInter.2 fun n => ha n b ((subset_iUnion (fun i => (a i).val) n).trans hb)

private theorem large_compl_iUnion {s : ℕ → Set Samples.{u}}
    (hs : ∀ n, Large (s n) ∨ Large (s n)ᶜ) (h : ∀ n, ¬ Large (s n)) :
    Large (⋃ n, s n)ᶜ := by
  rw [compl_iUnion]
  exact large_iInter fun n => (hs n).resolve_left (h n)

private instance sampleMeasurableSpace : MeasurableSpace Samples.{u} where
  MeasurableSet' s := Large s ∨ Large sᶜ
  measurableSet_empty := Or.inr (by simpa using large_univ)
  measurableSet_compl s h := by simpa only [compl_compl] using h.symm
  measurableSet_iUnion s hs := by
    classical
    by_cases h : ∃ n, Large (s n)
    · obtain ⟨n, hn⟩ := h
      exact Or.inl (large_mono hn (subset_iUnion s n))
    · exact Or.inr (large_compl_iUnion hs (not_exists.mp h))

private noncomputable def mass (s : Set Samples.{u}) : ℝ≥0∞ := by
  classical
  exact if Large s then 1 else 0

private theorem mass_large {s : Set Samples.{u}} (h : Large s) : mass s = 1 := by
  simp [mass, h]

private theorem mass_small {s : Set Samples.{u}} (h : ¬ Large s) : mass s = 0 := by
  simp [mass, h]

private theorem large_not_disjoint {s t : Set Samples.{u}} (hs : Large s) (ht : Large t) :
    ¬ Disjoint s t := by
  obtain ⟨a, ha, hb⟩ := large_nonempty (large_inter hs ht)
  exact fun h => (Set.disjoint_left.mp h ha) hb

private noncomputable def sampleMeasure : Measure Samples.{u} :=
  Measure.ofMeasurable (fun s _ => mass s)
    (mass_small fun h => by simpa using large_nonempty h) (by
      intro f hf hd
      classical
      by_cases h : ∃ n, Large (f n)
      · obtain ⟨n, hn⟩ := h
        rw [mass_large (large_mono hn (subset_iUnion f n)), tsum_eq_single n, mass_large hn]
        intro i hi
        exact mass_small fun hfi => large_not_disjoint hfi hn (hd hi)
      · have hs : Large (⋃ n, f n)ᶜ :=
          large_compl_iUnion hf (not_exists.mp h)
        rw [mass_small (fun hu => large_not_disjoint hu hs disjoint_compl_right)]
        exact (ENNReal.tsum_eq_zero.mpr fun n => mass_small (not_exists.mp h n)).symm)

private theorem sampleMeasure_apply {s : Set Samples.{u}} (hs : MeasurableSet s) :
    sampleMeasure s = mass s :=
  Measure.ofMeasurable_apply s hs

private instance : IsProbabilityMeasure sampleMeasure.{u} :=
  ⟨(sampleMeasure_apply MeasurableSet.univ).trans (mass_large large_univ)⟩

private theorem large_has_time (t : ℝ≥0) : Large {ω : Samples.{u} | t ∈ ω.val} :=
  ⟨⟨{t}, countable_singleton t⟩, fun _ h => h (mem_singleton t)⟩

private theorem measurable_has_time (t : ℝ≥0) : MeasurableSet {ω : Samples.{u} | t ∈ ω.val} :=
  Or.inl (large_has_time t)

private theorem ae_has_time (t : ℝ≥0) : ∀ᵐ ω ∂sampleMeasure, t ∈ ω.val := by
  rw [ae_iff]
  exact (sampleMeasure_apply (measurable_has_time t).compl).trans
    (mass_small fun h => large_not_disjoint (large_has_time t) h disjoint_compl_right)

private theorem timeEmbedding : MeasurableEmbedding (fun t : ℝ≥0 => (t : ℝ)) :=
  MeasurableEmbedding.subtype_coe (measurableSet_Ici (a := (0 : ℝ)))

private theorem timeMeasure_interval (t : ℝ≥0) :
    timeMeasure (Ioc 0 t) = ENNReal.ofReal (t : ℝ) := by
  have hImage : (fun s : ℝ≥0 => (s : ℝ)) '' Ioc 0 t = Ioc 0 (t : ℝ) := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hx
      exact ⟨⟨x, hx.1.le⟩, hx, rfl⟩
  rw [timeMeasure, timeEmbedding.comap_apply, hImage, Real.volume_Ioc, sub_zero]

private theorem sample_timeMeasure_zero (ω : Samples.{u}) : timeMeasure ω.val = 0 := by
  rw [timeMeasure, timeEmbedding.comap_apply]
  exact (ω.property.image _).measure_zero _

private theorem probability_on_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (x : α) (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s hs
  by_cases hx : x ∈ s
  · have he : s = univ := eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    simp [he]
  · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun y =>
      (Subsingleton.elim x y) ▸ hx
    simp [he]

private theorem zero_wiener :
    IsStandardWiener (k := 0) sampleMeasure.{u} (fun _ _ => 0) := by
  refine ⟨fun _ => measurable_const, ae_of_all _ (fun _ => ⟨rfl, continuous_const⟩), ?_, ?_⟩
  · intro n t ht
    simp only [sub_self]
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (μ := sampleMeasure) (f := fun (_ : Fin n) (_ : Samples.{u}) => (0 : Euclidean 0))
      (fun _ => measurable_const.aemeasurable)).2
    letI : IsProbabilityMeasure
        (sampleMeasure.map (fun _ : Samples.{u} => fun _ : Fin n => (0 : Euclidean 0))) :=
      Measure.isProbabilityMeasure_map measurable_const.aemeasurable
    letI (i : Fin n) : IsProbabilityMeasure
        (sampleMeasure.map (fun _ : Samples.{u} => (0 : Euclidean 0))) :=
      Measure.isProbabilityMeasure_map measurable_const.aemeasurable
    exact probability_on_subsingleton (fun _ : Fin n => (0 : Euclidean 0)) _ _
  · intro s t hst
    simp only [sub_self]
    refine ⟨measurable_const.aemeasurable, ?_⟩
    letI : IsProbabilityMeasure (sampleMeasure.map (fun _ : Samples.{u} => (0 : Euclidean 0))) :=
      Measure.isProbabilityMeasure_map measurable_const.aemeasurable
    exact probability_on_subsingleton (0 : Euclidean 0) _ _

private theorem zero_ito {a : ℝ≥0 → Samples.{u} → Euclidean 0} {J : ℝ≥0 → Samples.{u} → ℝ}
    (h : HasItoIntegral sampleMeasure (fun _ _ => 0) a J) (t : ℝ≥0) :
    ∀ᵐ ω ∂sampleMeasure, J t ω = 0 := by
  obtain ⟨F, hW, hind, b, hb, hab, hJ, ht⟩ := h
  obtain ⟨hi, c, hc, hbc, hstep, hsum⟩ := ht t
  simp only [sub_self, inner_zero_right, Finset.sum_const_zero] at hsum
  have hz : TendstoInMeasure sampleMeasure (fun (_ : ℕ) (_ : Samples.{u}) => (0 : ℝ))
      atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds)
  exact tendstoInMeasure_ae_unique hsum hz

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363711.main) := by
  classical
  intro h
  let Λ : TopologicalSpace.Opens (Euclidean 0) := ⊤
  let μ := (volume : Measure (Euclidean 0)).restrict Λ
  have hμ : μ = volume := by simp [μ, Λ]
  letI : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  let v : SpatialL2 Λ := Lp.const 2 μ (1 : ℝ)
  have hv : v ≠ 0 := by
    have hpos : 0 < μ univ := by
      rw [hμ]
      exact isOpen_univ.measure_pos volume ⟨0, mem_univ _⟩
    have hreal : 0 < μ.real univ := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    apply norm_ne_zero_iff.mp
    change ‖Lp.const 2 μ (1 : ℝ)‖ ≠ 0
    rw [Lp.norm_const' (p := (2 : ℝ≥0∞)) (μ := μ) (c := (1 : ℝ))
      (by norm_num) (by norm_num)]
    exact (mul_pos (by norm_num) (Real.rpow_pos_of_pos hreal _)).ne'
  let X (t : ℝ≥0) (ω : Samples.{u_1}) : SpatialL2 Λ :=
    if t ∈ ω.val then (t : ℝ) • v else 0
  let Y (_ : ℝ≥0) (_ : Samples.{u_1}) : SpatialL2 Λ := v
  let W (_ : ℝ≥0) (_ : Samples.{u_1}) : Euclidean 0 := 0
  have hX : ∀ t, Measurable[sampleMeasurableSpace, borel (SpatialL2 Λ)] (X t) := by
    intro t
    exact Measurable.ite (measurable_has_time t) measurable_const measurable_const
  have hY : ∀ t, Measurable[sampleMeasurableSpace, borel (SpatialL2 Λ)] (Y t) :=
    fun _ => measurable_const
  have hX0 (ω : Samples.{u_1}) : X 0 ω = 0 := by simp [X]
  specialize h sampleMeasure 0 0 Λ X Y hX hY W zero_wiener 0
  obtain ⟨J, hJ, henergy⟩ := h (by
    intro t
    filter_upwards [ae_has_time t] with ω hω
    intro φ
    constructor
    · change IntegrableOn (fun _ => inner ℝ v (testVector φ)) (Ioc 0 t) timeMeasure
      exact integrableOn_const (by simp [timeMeasure_interval]) (enorm_ne_top)
    · simp [Y, X, hω, hX0, integral_const, measureReal_restrict_apply_univ, measureReal_def,
        timeMeasure_interval, ENNReal.toReal_ofReal, t.coe_nonneg, real_inner_smul_left])
  have hdrift (ω : Samples.{u_1}) :
      (∫ s in Ioc 0 (1 : ℝ≥0), inner ℝ (X s ω) (Y s ω) ∂timeMeasure) = 0 := by
    have hω : ∀ᵐ s ∂timeMeasure, s ∉ ω.val := by
      rw [ae_iff]
      simpa using sample_timeMeasure_zero ω
    calc
      _ = ∫ _ in Ioc 0 (1 : ℝ≥0), (0 : ℝ) ∂timeMeasure := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hω] with s hs
        simp [X, hs]
      _ = 0 := integral_zero _ _
  have hfalse : ∀ᵐ ω ∂sampleMeasure, False := by
    filter_upwards [henergy 1, zero_ito hJ 1, ae_has_time 1] with ω he hzero hω
    have hnorm : ‖v‖ ^ 2 = 0 := by
      simpa [X, hω, hX0, hdrift ω, hzero] using he.2
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)) hnorm
  exact IsProbabilityMeasure.ne_zero sampleMeasure (by simpa using hfalse)
