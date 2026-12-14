import OMAStatements.S_mo_120561
import Mathlib

open OMA.S_mo_120561
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal Topology

namespace Mo120561Proof

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F]

lemma measurable_translate (a : E) : Measurable (fun z : E => z + a) :=
  (continuous_id.add continuous_const).measurable

lemma shift_gaussian (γ : Measure E) [IsGaussian γ] (a : E) :
    IsGaussian (shift γ a) := by
  unfold shift
  infer_instance

lemma shift_map_dual (γ : Measure E) [IsGaussian γ]
    (hγ : ∀ L : StrongDual ℝ E, (∫ z, L z ∂γ) = 0)
    (a : E) (L : StrongDual ℝ E) :
    (shift γ a).map L = gaussianReal (L a) (variance (L : E → ℝ) γ).toNNReal := by
  have hL : Measurable (L : E → ℝ) := L.continuous.measurable
  have hr : Measurable (fun r : ℝ => r + L a) :=
    (continuous_id.add continuous_const).measurable
  have hc : (L : E → ℝ) ∘ (fun z : E => z + a) =
      (fun r : ℝ => r + L a) ∘ (L : E → ℝ) := by
    funext z
    exact map_add L z a
  unfold shift
  rw [Measure.map_map hL (measurable_translate a), hc, ← Measure.map_map hr hL,
    IsGaussian.map_eq_gaussianReal (μ := γ) L, hγ L, gaussianReal_map_add_const, zero_add]

lemma shift_moments (γ : Measure E) [IsGaussian γ]
    (hγ : ∀ L : StrongDual ℝ E, (∫ z, L z ∂γ) = 0)
    (a : E) (L : StrongDual ℝ E) :
    (∫ x, L x ∂(shift γ a)) = L a ∧
      variance (L : E → ℝ) (shift γ a) = variance (L : E → ℝ) γ := by
  have hL : Measurable (L : E → ℝ) := L.continuous.measurable
  have h := shift_map_dual γ hγ a L
  constructor
  · calc
      (∫ x, L x ∂(shift γ a)) =
          ∫ r : ℝ, r ∂((shift γ a).map L) := by
        symm
        exact integral_map hL.aemeasurable continuous_id.aestronglyMeasurable
      _ = L a := by rw [h, integral_id_gaussianReal]
  · calc
      variance (L : E → ℝ) (shift γ a) =
          variance id ((shift γ a).map L) :=
        (variance_id_map (μ := shift γ a) hL.aemeasurable).symm
      _ = variance (L : E → ℝ) γ := by
        rw [h, variance_id_gaussianReal]
        exact Real.coe_toNNReal _ (variance_nonneg _ _)

lemma disintegrates_shift_iff [SecondCountableTopology E]
    (μ γ : Measure E) [IsProbabilityMeasure γ]
    (φ : E →L[ℝ] F) {m : F → E} (hm : Measurable m) :
    Disintegrates μ φ (fun y => shift γ (m y)) ↔
      μ.map (fun x => (φ x, x - m (φ x))) = (μ.map φ).prod γ := by
  let j : E → F × E := fun x => (φ x, x)
  let T : F × E → F × E := fun p => (p.1, p.2 + m p.1)
  let U : F × E → F × E := fun p => (p.1, p.2 - m p.1)
  let q : Measure (F × E) := (μ.map φ).prod γ
  have hj : Measurable j := φ.continuous.measurable.prodMk measurable_id
  have hT : Measurable T :=
    measurable_fst.prodMk (measurable_snd.add (hm.comp measurable_fst))
  have hU : Measurable U :=
    measurable_fst.prodMk (measurable_snd.sub (hm.comp measurable_fst))
  have hUT : U ∘ T = id := by
    funext p
    simp [Function.comp_def, T, U]
  have hTUj : T ∘ (U ∘ j) = j := by
    funext x
    simp [Function.comp_def, T, U, j]
  have hq (B : Set (F × E)) (hB : MeasurableSet B) :
      q.map T B = ∫⁻ y, shift γ (m y) (Prod.mk y ⁻¹' B) ∂(μ.map φ) := by
    rw [Measure.map_apply hT hB]
    change ((μ.map φ).prod γ) (T ⁻¹' B) = _
    rw [Measure.prod_apply (hT hB)]
    apply lintegral_congr
    intro y
    have hy : Measurable (Prod.mk y : E → F × E) :=
      measurable_const.prodMk measurable_id
    exact (Measure.map_apply (μ := γ) (measurable_translate (m y)) (hy hB)).symm
  have hd : Disintegrates μ φ (fun y => shift γ (m y)) ↔ μ.map j = q.map T := by
    constructor
    · intro h
      apply Measure.ext
      intro B hB
      exact (h B hB).trans (hq B hB).symm
    · intro h B hB
      exact (congrArg (fun ν : Measure (F × E) => ν B) h).trans (hq B hB)
  rw [hd]
  change μ.map j = q.map T ↔ μ.map (U ∘ j) = q
  constructor
  · intro h
    calc
      μ.map (U ∘ j) = (μ.map j).map U := (Measure.map_map hU hj).symm
      _ = (q.map T).map U := congrArg (Measure.map U) h
      _ = q := by rw [Measure.map_map hU hT, hUT, Measure.map_id]
  · intro h
    calc
      μ.map j = (μ.map (U ∘ j)).map T := by
        rw [Measure.map_map hT (hU.comp hj), hTUj]
      _ = q.map T := congrArg (Measure.map T) h

lemma classification [SecondCountableTopology E] : Classification (E := E) (F := F) := by
  intro μ γ hμ hγ φ m hm hcenter R
  constructor
  · rintro ⟨κ, hR, hd, hκ⟩
    have hk : κ = fun y => shift γ (m y) := by
      funext y
      letI : IsGaussian (κ y) := (hκ y).1
      letI : IsGaussian (shift γ (m y)) := shift_gaussian γ (m y)
      apply Measure.ext_of_charFunDual
      funext L
      simp only [charFunDual_eq_charFun_map_one]
      rw [IsGaussian.map_eq_gaussianReal (μ := κ y) L, ((hκ y).2 L).1,
        ((hκ y).2 L).2, shift_map_dual γ hcenter (m y) L]
    subst κ
    exact ⟨(disintegrates_shift_iff μ γ φ hm).mp hd, hR⟩
  · rintro ⟨hp, hR⟩
    refine ⟨fun y => shift γ (m y), hR, (disintegrates_shift_iff μ γ φ hm).mpr hp, ?_⟩
    intro y
    exact ⟨shift_gaussian γ (m y), shift_moments γ hcenter (m y)⟩

lemma continuous_shift_proba (γ : Measure E) [IsGaussian γ] :
    Continuous (shiftProba γ) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  change Tendsto (shiftProba γ) (𝓝 a) (𝓝 (shiftProba γ a))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hf (b : E) :
      (∫ z, f z ∂(shiftProba γ b : Measure E)) = ∫ z, f (z + b) ∂γ := by
    change (∫ z, f z ∂(γ.map (fun x : E => x + b))) = _
    exact integral_map (measurable_translate b).aemeasurable f.continuous.aestronglyMeasurable
  simp only [hf]
  refine tendsto_integral_filter_of_norm_le_const (μ := γ)
    (F := fun b z => f (z + b)) ?_ ?_ ?_
  · exact Eventually.of_forall fun b =>
      (f.continuous.comp (continuous_id.add continuous_const :
        Continuous (fun z : E => z + b))).aestronglyMeasurable
  · exact ⟨‖f‖, Eventually.of_forall fun b =>
      Eventually.of_forall fun z => f.norm_coe_le_norm (z + b)⟩
  · exact Eventually.of_forall fun z =>
      (f.continuous.comp (continuous_const.add continuous_id :
        Continuous (fun b : E => z + b))).continuousAt.tendsto

lemma shift_proba_injective (γ : Measure E) [IsGaussian γ]
    (hγ : ∀ L : StrongDual ℝ E, (∫ z, L z ∂γ) = 0) :
    Function.Injective (shiftProba γ) := by
  intro a b hab
  have h : shift γ a = shift γ b :=
    congrArg (fun p : ProbabilityMeasure E => (p : Measure E)) hab
  obtain ⟨L, _, hL⟩ := exists_dual_vector'' ℝ (a - b)
  have he : L a = L b := by
    calc
      L a = ∫ x, L x ∂(shift γ a) := (shift_moments γ hγ a L).1.symm
      _ = ∫ x, L x ∂(shift γ b) := by rw [h]
      _ = L b := (shift_moments γ hγ b L).1
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  calc
    ‖a - b‖ = L (a - b) := by simpa using hL.symm
    _ = L a - L b := map_sub L a b
    _ = 0 := sub_eq_zero.mpr he

lemma isClosedMap_shift_proba [SecondCountableTopology E]
    (γ : Measure E) [IsGaussian γ] : IsClosedMap (shiftProba γ) := by
  classical
  letI : FirstCountableTopology (ProbabilityMeasure E) := by
    first
    | infer_instance
    | exact (LevyProkhorov.probabilityMeasureHomeomorph
        (Ω := E)).isEmbedding.firstCountableTopology
  intro s hs
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hp
  have hw (n : ℕ) : ∃ x ∈ s, shiftProba γ x = u n := hu n
  choose a ha hau using hw
  have ht' : Tendsto (fun n => shiftProba γ (a n)) atTop (𝓝 p) := by
    rw [show (fun n => shiftProba γ (a n)) = u from funext hau]
    exact ht
  let S : Set (ProbabilityMeasure E) :=
    insert (shiftProba γ 0) (insert p (range (fun n => shiftProba γ (a n))))
  have hS : IsCompact S :=
    ht'.isCompact_insert_range.insert (shiftProba γ 0)
  have hSc : IsCompact (closure S) := by
    rw [hS.isClosed.closure_eq]
    exact hS
  let ε : ℝ≥0∞ := ENNReal.ofReal (1 / 4)
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr (by norm_num)
  have hεsum : ε + ε < 1 := by
    dsimp only [ε]
    rw [← ENNReal.ofReal_add (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num),
      ENNReal.ofReal_lt_one]
    norm_num
  obtain ⟨K, hK, hsmall⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_of_isCompact_closure hSc) ε hε
  have hbase : γ Kᶜ ≤ ε := by
    have h := hsmall (shift γ (0 : E)) ⟨shiftProba γ 0, by simp [S], rfl⟩
    simpa [shift] using h
  have hKn (n : ℕ) : a n ∈ (fun v : E × E => v.1 - v.2) '' (K ×ˢ K) := by
    have hv : γ ((fun z : E => z + a n) ⁻¹' Kᶜ) ≤ ε := by
      calc
        γ ((fun z : E => z + a n) ⁻¹' Kᶜ) = shift γ (a n) Kᶜ :=
          (Measure.map_apply (measurable_translate (a n)) hK.isClosed.measurableSet.compl).symm
        _ ≤ ε := hsmall _ ⟨shiftProba γ (a n),
          mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self n)), rfl⟩
    have hmeet : ∃ z ∈ K, z + a n ∈ K := by
      by_contra h
      have hunion : Kᶜ ∪ ((fun z : E => z + a n) ⁻¹' Kᶜ) = univ := by
        ext z
        refine ⟨fun _ => mem_univ z, fun _ => ?_⟩
        by_cases hz : z ∈ K
        · exact Or.inr (fun hz' => h ⟨z, hz, hz'⟩)
        · exact Or.inl hz
      have hle : (1 : ℝ≥0∞) ≤ ε + ε := calc
        1 = γ (Kᶜ ∪ ((fun z : E => z + a n) ⁻¹' Kᶜ)) := by rw [hunion, measure_univ]
        _ ≤ γ Kᶜ + γ ((fun z : E => z + a n) ⁻¹' Kᶜ) := measure_union_le _ _
        _ ≤ ε + ε := add_le_add hbase hv
      exact (not_lt_of_ge hle) hεsum
    obtain ⟨z, hz, hza⟩ := hmeet
    refine ⟨(z + a n, z), ⟨hza, hz⟩, ?_⟩
    change z + a n - z = a n
    abel
  have hK' : IsCompact ((fun v : E × E => v.1 - v.2) '' (K ×ˢ K)) :=
    (hK.prod hK).image (continuous_fst.sub continuous_snd)
  obtain ⟨x, _, ψ, hψ, hlim⟩ := hK'.tendsto_subseq hKn
  refine ⟨x, hs.mem_of_tendsto hlim (Eventually.of_forall fun n => ha (ψ n)), ?_⟩
  exact tendsto_nhds_unique
    ((continuous_shift_proba γ).continuousAt.tendsto.comp hlim)
    (ht'.comp hψ.tendsto_atTop)

lemma continuity_criterion [SecondCountableTopology E] :
    ContinuityCriterion (E := E) (F := F) := by
  intro γ hγ hcenter m
  have h : IsClosedEmbedding (shiftProba γ) :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_shift_proba γ)
      (shift_proba_injective γ hcenter) (isClosedMap_shift_proba γ)
  exact h.isEmbedding.continuous_iff.symm

lemma radon_classification : RadonClassification (E := E) (F := F) := by
  classical
  intro μ hμ hreg
  obtain ⟨r, _, hr, hlim⟩ :=
    exists_seq_strictMono_tendsto' (show (0 : ℝ≥0∞) < 1 by simp)
  have hk (n : ℕ) : ∃ K : Set E, IsCompact K ∧ r n < μ K := by
    have hn : r n < μ univ := by
      simpa only [measure_univ] using (hr n).2
    obtain ⟨K, _, hK, hmass⟩ :=
      MeasurableSet.exists_lt_isCompact_of_ne_top (μ := μ) MeasurableSet.univ
        (measure_ne_top μ univ) hn
    exact ⟨K, hK, hmass⟩
  choose K hK hmass using hk
  let V := Submodule.span ℝ (⋃ n, K n)
  let S := V.topologicalClosure
  have hs : IsClosed (S : Set E) := V.isClosed_topologicalClosure
  have hsepV : IsSeparable (V : Set E) :=
    (IsSeparable.iUnion fun n => (hK n).isSeparable).span
  have hsep : IsSeparable (S : Set E) := by
    change IsSeparable (V.topologicalClosure : Set E)
    rw [Submodule.topologicalClosure_coe]
    exact hsepV.closure
  have hsub (n : ℕ) : K n ⊆ (S : Set E) := by
    intro x hx
    exact V.le_topologicalClosure
      (show x ∈ V from Submodule.subset_span (mem_iUnion.mpr ⟨n, hx⟩))
  have hfull : μ (S : Set E) = 1 := by
    refine le_antisymm ?_ (le_of_tendsto' hlim fun n => (hmass n).le.trans (measure_mono (hsub n)))
    calc
      μ (S : Set E) ≤ μ univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have hae : ∀ᵐ x ∂μ, x ∈ (S : Set E) :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hs.measurableSet).mpr hfull)
  let σ : Measure S := Measure.comap (fun z : S => (z : E)) μ
  have hmap : σ.map (fun z : S => (z : E)) = μ :=
    (map_comap_subtype_coe hs.measurableSet μ).trans
      (Measure.restrict_eq_self_of_ae_mem hae)
  have hσ : IsProbabilityMeasure σ := by
    constructor
    have he : (σ.map (fun z : S => (z : E))) univ = σ univ :=
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ
    rw [← he, hmap]
    exact measure_univ
  letI : CompleteSpace S := by
    dsimp only [S]
    infer_instance
  letI : SeparableSpace S := hsep.separableSpace
  letI : SecondCountableTopology S := inferInstance
  exact ⟨S, hs, hsep, σ, hσ, hmap, classification, continuity_criterion⟩

lemma no_continuous_step {X : Type*} [TopologicalSpace X] [T2Space X]
    {a b : X} (hab : a ≠ b) :
    ¬ ∃ g : ℝ → X, Continuous g ∧
      g =ᵐ[gaussianReal 0 1] fun y => if y < 0 then a else b := by
  rintro ⟨g, hg, he⟩
  letI : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero).isOpenPosMeasure
  have hl : g =ᵐ[(gaussianReal 0 1).restrict (Iio (0 : ℝ))] fun _ => a := by
    apply (ae_restrict_iff' isOpen_Iio.measurableSet).mpr
    filter_upwards [he] with y hy
    intro hy'
    have hy0 : y < 0 := hy'
    simpa only [if_pos hy0] using hy
  have hr : g =ᵐ[(gaussianReal 0 1).restrict (Ioi (0 : ℝ))] fun _ => b := by
    apply (ae_restrict_iff' isOpen_Ioi.measurableSet).mpr
    filter_upwards [he] with y hy
    intro hy'
    have hy0 : 0 < y := hy'
    simpa only [if_neg (not_lt_of_ge hy0.le)] using hy
  have hleft := Measure.eqOn_open_of_ae_eq hl isOpen_Iio
    hg.continuousOn continuous_const.continuousOn
  have hright := Measure.eqOn_open_of_ae_eq hr isOpen_Ioi
    hg.continuousOn continuous_const.continuousOn
  have at_zero (s : Set ℝ) (c : X) (hc : EqOn g (fun _ => c) s)
      (hz : (0 : ℝ) ∈ closure s) : g 0 = c := by
    have hpre : IsClosed (g ⁻¹' ({c} : Set X)) := isClosed_singleton.preimage hg
    have hsub : s ⊆ g ⁻¹' ({c} : Set X) :=
      fun _ hy => mem_singleton_iff.mpr (hc hy)
    exact mem_singleton_iff.mp (closure_minimal hsub hpre hz)
  have hzl : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by
    simpa only [closure_Iio, mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)
  have hzr : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    simpa only [closure_Ioi, mem_Ici] using (le_rfl : (0 : ℝ) ≤ 0)
  exact hab ((at_zero _ _ hleft hzl).symm.trans (at_zero _ _ hright hzr))

lemma step_obstruction : StepObstruction := by
  constructor
  · exact no_continuous_step (a := (0 : ℝ)) (b := 1) zero_ne_one
  · intro γ hγ hcenter
    exact no_continuous_step (a := shiftProba γ 0) (b := shiftProba γ 1)
      (fun h => zero_ne_one (shift_proba_injective γ hcenter h))

end Mo120561Proof

theorem OMA.solution : type_of% @OMA.S_mo_120561.main := by
  intros
  refine ⟨Mo120561Proof.radon_classification, ?_, Mo120561Proof.step_obstruction⟩
  intro
  exact ⟨Mo120561Proof.classification, Mo120561Proof.continuity_criterion⟩
