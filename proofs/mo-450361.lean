import OMAStatements.S_mo_450361

/-
Crux. For every probability measure W on Path whose evaluation process is
standard Brownian motion, there exists a probability measure Q on Path
such that for every n : ℕ and every Borel set E of Path, the Q-probability
that t ↦ ω(min t n) belongs to E equals the W-integral of 1 + ω(n) over
paths ω satisfying both ω(t) > −1 for every t ∈ [0,n] and
(t ↦ ω(min t n)) ∈ E.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace OMA.S_mo_450361

private theorem evalEmbedding {A : Type*} [TopologicalSpace A]
    [PolishSpace (ContinuousMap A ℝ)] [MeasurableSpace (ContinuousMap A ℝ)]
    [BorelSpace (ContinuousMap A ℝ)] {D : Set A} [Countable D] (hd : Dense D) :
    MeasurableEmbedding (fun (ω : ContinuousMap A ℝ) (t : D) ↦ ω t) := by
  apply Continuous.measurableEmbedding
  · exact continuous_pi (fun t ↦ continuous_eval_const (t : A))
  · intro f g h
    ext t
    exact (denseRange_subtype_val.mpr hd).induction_on t
      (isClosed_eq f.continuous g.continuous) fun u ↦ congr_fun h u

private theorem continuousMap_measurable {A Ω : Type*} [TopologicalSpace A] [TopologicalSpace.SeparableSpace A]
    [MeasurableSpace Ω] [PolishSpace (ContinuousMap A ℝ)]
    [MeasurableSpace (ContinuousMap A ℝ)] [BorelSpace (ContinuousMap A ℝ)]
    {F : Ω → ContinuousMap A ℝ} (hF : ∀ t, Measurable (fun ω ↦ F ω t)) :
    Measurable F := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense A
  letI : Countable D := hDc.to_subtype
  exact (evalEmbedding hDd).measurable_comp_iff.mp
    (measurable_pi_lambda _ (fun t : D ↦ hF t))

private def shiftPath (s : ℝ≥0) (ω : Path) : Path :=
  ⟨fun t ↦ ω (s + t) - ω s, by fun_prop⟩

private theorem eval_map_injective :
    Function.Injective (fun W : Measure Path ↦ W.map (fun (ω : Path) (t : ℝ≥0) ↦ ω t)) := by
  letI : PolishSpace Path := ⟨⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  letI : Countable D := hDc.to_subtype
  intro P Q h
  apply (evalEmbedding hDd).map_injective
  let res := fun (f : ℝ≥0 → ℝ) (t : D) ↦ f t
  have mres : Measurable res := measurable_pi_lambda _ (fun t ↦ measurable_pi_apply _)
  have mfull : Measurable (fun (ω : Path) (t : ℝ≥0) ↦ ω t) :=
    measurable_pi_lambda _ (fun t ↦ (continuous_eval_const t).measurable)
  change P.map (res ∘ _) = Q.map (res ∘ _)
  change P.map (fun (ω : Path) (t : ℝ≥0) ↦ ω t) =
    Q.map (fun (ω : Path) (t : ℝ≥0) ↦ ω t) at h
  rw [← Measure.map_map mres mfull, ← Measure.map_map mres mfull, h]

private instance segmentMeasurable (s : ℝ≥0) :
    MeasurableSpace (ContinuousMap (Icc (0 : ℝ≥0) s) ℝ) := borel _

private instance segmentBorel (s : ℝ≥0) : BorelSpace (ContinuousMap (Icc (0 : ℝ≥0) s) ℝ) :=
  ⟨rfl⟩

private theorem measurable_initialSegment (s : ℝ≥0) : Measurable (initialSegment s) := by
  letI : PolishSpace (ContinuousMap (Icc 0 s) ℝ) := ⟨⟩
  exact continuousMap_measurable (fun t ↦ (continuous_eval_const (t : ℝ≥0)).measurable)

private theorem measurable_shiftPath (s : ℝ≥0) : Measurable (shiftPath s) := by
  letI : PolishSpace Path := ⟨⟩
  exact continuousMap_measurable (fun t ↦
    (continuous_eval_const (s + t)).measurable.sub (continuous_eval_const s).measurable)

private theorem segment_shift_indep (W : Measure Path)
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W) (s : ℝ≥0) :
    IndepFun (shiftPath s) (initialSegment s) W := by
  letI : PolishSpace Path := ⟨⟩
  letI : PolishSpace (ContinuousMap (Icc 0 s) ℝ) := ⟨⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  letI : Countable D := hDc.to_subtype
  obtain ⟨E, hEc, hEd⟩ := TopologicalSpace.exists_countable_dense (Icc 0 s)
  letI : Countable E := hEc.to_subtype
  let evD := fun (ω : Path) (t : D) ↦ ω t
  let evE := fun (ω : ContinuousMap (Icc 0 s) ℝ) (t : E) ↦ ω t
  obtain ⟨iD, hiD, hiDinv⟩ := (evalEmbedding hDd).exists_measurable_extend
    (g := id) measurable_id (fun _ ↦ inferInstance)
  obtain ⟨iE, hiE, hiEinv⟩ := (evalEmbedding hEd).exists_measurable_extend
    (g := id) measurable_id (fun _ ↦ inferInstance)
  have hD' : iD ∘ evD = id := hiDinv
  have hE' : iE ∘ evE = id := hiEinv
  have hind := (hW.indepFun_shift s).comp
    (φ := fun f : ℝ≥0 → ℝ ↦ iD (fun t : D ↦ f t))
    (ψ := fun g : Iic s → ℝ ↦ iE (fun t : E ↦ g ⟨t.1.1, t.1.2.2⟩))
    (hiD.comp (measurable_pi_lambda _ (fun t ↦ measurable_pi_apply _)))
    (hiE.comp (measurable_pi_lambda _ (fun t ↦ measurable_pi_apply _)))
  have h₁ (ω : Path) : iD (evD (shiftPath s ω)) = shiftPath s ω := congr_fun hD' _
  have h₂ (ω : Path) : iE (evE (initialSegment s ω)) = initialSegment s ω := congr_fun hE' _
  exact hind.congr (Eventually.of_forall h₁) (Eventually.of_forall h₂)

private theorem reflect_endpoint_joint (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    (s d : ℝ≥0) :
    W.map (fun ω ↦ (ω (s + d), initialSegment s ω)) =
      W.map (fun ω ↦ (2 * ω s - ω (s + d), initialSegment s ω)) := by
  let Y : Path → ℝ := fun ω ↦ shiftPath s ω d
  let F := initialSegment s
  have mY : Measurable Y := (continuous_eval_const d).measurable.comp (measurable_shiftPath s)
  have mF : Measurable F := measurable_initialSegment s
  have hind : IndepFun Y F W :=
    (segment_shift_indep W hW s).comp (continuous_eval_const d).measurable measurable_id
  have hindNeg : IndepFun (fun ω ↦ -Y ω) F W := hind.comp measurable_neg measurable_id
  have hy : W.map Y = gaussianReal 0 d := ((hW.shift s).hasLaw_eval d).map_eq
  have hyNeg : W.map (fun ω ↦ -Y ω) = gaussianReal 0 d := by
    rw [show (fun ω ↦ -Y ω) = Neg.neg ∘ Y from rfl,
      ← Measure.map_map measurable_neg mY, hy, gaussianReal_map_neg, neg_zero]
  have hsymm : W.map (fun ω ↦ (Y ω, F ω)) = W.map (fun ω ↦ (-Y ω, F ω)) := by
    have mNeg : Measurable (fun ω ↦ -Y ω) := mY.neg
    calc
      _ = (W.map Y).prod (W.map F) :=
        hind.map_prod_eq_prod_map_map mY.aemeasurable mF.aemeasurable
      _ = (W.map (fun ω ↦ -Y ω)).prod (W.map F) := by rw [hy, hyNeg]
      _ = _ := (hindNeg.map_prod_eq_prod_map_map mNeg.aemeasurable mF.aemeasurable).symm
  let shiftByLast := fun p : ℝ × ContinuousMap (Icc (0 : ℝ≥0) s) ℝ ↦
    (p.1 + p.2 ⟨s, ⟨bot_le, le_rfl⟩⟩, p.2)
  have mS : Measurable shiftByLast :=
    (measurable_fst.add ((continuous_eval_const _).measurable.comp measurable_snd)).prodMk
      measurable_snd
  have hleft : (fun ω ↦ (ω (s + d), initialSegment s ω)) =
      shiftByLast ∘ (fun ω ↦ (Y ω, F ω)) := by
    funext ω
    congr 1
    change ω (s + d) = ω (s + d) - ω s + ω s
    ring
  have hright : (fun ω ↦ (2 * ω s - ω (s + d), initialSegment s ω)) =
      shiftByLast ∘ (fun ω ↦ (-Y ω, F ω)) := by
    funext ω
    congr 1
    change 2 * ω s - ω (s + d) = -(ω (s + d) - ω s) + ω s
    ring
  have mNeg : Measurable (fun ω ↦ -Y ω) := mY.neg
  rw [hleft, hright, ← Measure.map_map mS (mY.prodMk mF),
    ← Measure.map_map mS (mNeg.prodMk mF), hsymm]

private theorem reflect_endpoint_restrict (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W) {s T : ℝ≥0} (hst : s ≤ T)
    {A : Set (ContinuousMap (Icc (0 : ℝ≥0) s) ℝ)} (hA : MeasurableSet A) :
    (W.restrict (initialSegment s ⁻¹' A)).map (fun ω ↦ ω T) =
      (W.restrict (initialSegment s ⁻¹' A)).map (fun ω ↦ 2 * ω s - ω T) := by
  have heq := reflect_endpoint_joint W hW s (T - s)
  rw [add_tsub_cancel_of_le hst] at heq
  have m₁ : Measurable (fun ω : Path ↦ ω T) := (continuous_eval_const T).measurable
  have m₂ : Measurable (fun ω : Path ↦ 2 * ω s - ω T) :=
    (measurable_const.mul (continuous_eval_const s).measurable).sub m₁
  have mF := measurable_initialSegment s
  ext E hE
  rw [Measure.map_apply m₁ hE, Measure.map_apply m₂ hE,
    Measure.restrict_apply (m₁ hE), Measure.restrict_apply (m₂ hE)]
  have he := congrArg (fun μ : Measure (ℝ × ContinuousMap (Icc (0 : ℝ≥0) s) ℝ) ↦
    μ (E ×ˢ A)) heq
  rw [Measure.map_apply (m₁.prodMk mF) (hE.prod hA),
    Measure.map_apply (m₂.prodMk mF) (hE.prod hA)] at he
  exact he

private def hit {A : Type*} [TopologicalSpace A] (K : Set A) (a : ℝ) :
    Set (ContinuousMap A ℝ) := {ω | ∃ t ∈ K, ω t ≤ -a}

private theorem isClosed_hit {A : Type*} [TopologicalSpace A] {K : Set A}
    (hK : IsCompact K) (a : ℝ) : IsClosed (hit K a) := by
  rw [← isOpen_compl_iff]
  convert ContinuousMap.isOpen_setOfPred_mapsTo hK (isOpen_Ioi (a := -a)) using 1
  ext ω
  simp [hit, MapsTo, not_exists, not_and, not_le]

private def hitBy (a : ℝ) (T : ℝ≥0) := hit (Icc 0 T) a

private theorem hitBy_mono (a : ℝ) : Monotone (hitBy a) := by
  intro s t hst ω hω
  obtain ⟨u, hu, huω⟩ := hω
  exact ⟨u, ⟨hu.1, hu.2.trans hst⟩, huω⟩

private theorem hitBy_preimage (a : ℝ) {s T : ℝ≥0} (hs : s ≤ T) :
    hitBy a s = initialSegment T ⁻¹'
      hit {t : Icc (0 : ℝ≥0) T | (t : ℝ≥0) ≤ s} a := by
  ext ω
  constructor
  · rintro ⟨t, ht, hw⟩
    exact ⟨⟨t, ht.1, ht.2.trans hs⟩, ht.2, hw⟩
  · rintro ⟨t, ht, hw⟩
    exact ⟨t, ⟨t.property.1, ht⟩, hw⟩

private theorem isClosed_segment_hit (a : ℝ) (s T : ℝ≥0) :
    IsClosed (hit {t : Icc (0 : ℝ≥0) T | (t : ℝ≥0) ≤ s} a) :=
  isClosed_hit (isClosed_le continuous_subtype_val continuous_const).isCompact a

private noncomputable def mesh (T : ℝ≥0) (n i : ℕ) : ℝ≥0 :=
  min (T * i / (n + 1)) T

private theorem mesh_mono (T : ℝ≥0) (n : ℕ) : Monotone (mesh T n) := by
  intro i j hij
  exact min_le_min_right T (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) T.property) (by positivity))

private theorem mesh_last (T : ℝ≥0) (n : ℕ) : mesh T n (n + 1) = T := by
  unfold mesh
  rw [Nat.cast_add, Nat.cast_one, mul_div_cancel_right₀ _ (by positivity), min_self]

private theorem mesh_zero (T : ℝ≥0) (n : ℕ) : mesh T n 0 = 0 := by
  simp [mesh]

private theorem mesh_dist (T : ℝ≥0) (n i : ℕ) (hi : i < n + 1) :
    (mesh T n (i + 1) : ℝ) - (mesh T n i : ℝ) = (T : ℝ) / (n + 1) := by
  have hle (j : ℕ) (hj : j ≤ n + 1) : T * j / (n + 1) ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) T.property
  unfold mesh
  rw [min_eq_left (hle (i + 1) (by omega)), min_eq_left (hle i (by omega))]
  push_cast
  ring

private def meshBucket (a : ℝ) (T : ℝ≥0) (n i : ℕ) : Set Path :=
  hitBy a (mesh T n i) \ ⋃ j : {j : ℕ // j < i}, hitBy a (mesh T n j)

private theorem meshBucket_measurable (a : ℝ) (T : ℝ≥0) (n i : ℕ) :
    MeasurableSet (meshBucket a T n i) :=
  (isClosed_hit isCompact_Icc a).measurableSet.diff
    (MeasurableSet.iUnion fun _ ↦ (isClosed_hit isCompact_Icc a).measurableSet)

private theorem meshBucket_disjoint (a : ℝ) (T : ℝ≥0) (n : ℕ) :
    Pairwise (fun i j ↦ Disjoint (meshBucket a T n i) (meshBucket a T n j)) := by
  apply (pairwise_disjoint_on _).2
  intro i j hij
  apply Set.disjoint_left.2
  intro ω hi hj
  exact hj.2 (mem_iUnion.2 ⟨⟨i, hij⟩, hi.1⟩)

private theorem meshBucket_union (a : ℝ) (T : ℝ≥0) (n : ℕ) :
    (⋃ i ∈ Finset.range (n + 2), meshBucket a T n i) = hitBy a T := by
  classical
  ext ω
  constructor
  · intro hw
    obtain ⟨i, hi, hω⟩ := mem_iUnion₂.mp hw
    exact hitBy_mono a (min_le_right _ _) hω.1
  · intro hw
    have hex : ∃ i, ω ∈ hitBy a (mesh T n i) := ⟨n + 1, by rwa [mesh_last]⟩
    have hlast : ω ∈ hitBy a (mesh T n (n + 1)) := by rwa [mesh_last]
    have hi : Nat.find hex ∈ Finset.range (n + 2) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.find_min' hex hlast))
    have hmem : ω ∈ meshBucket a T n (Nat.find hex) := by
      refine ⟨Nat.find_spec hex, ?_⟩
      rintro hj
      obtain ⟨j, hj⟩ := mem_iUnion.mp hj
      exact Nat.find_min hex j.property hj
    exact mem_iUnion₂.mpr ⟨Nat.find hex, hi, hmem⟩

private theorem meshBucket_preimage (a : ℝ) (T : ℝ≥0) (n i : ℕ) :
    ∃ A : Set (ContinuousMap (Icc (0 : ℝ≥0) (mesh T n i)) ℝ), MeasurableSet A ∧
      meshBucket a T n i = initialSegment (mesh T n i) ⁻¹' A := by
  let K (j : ℕ) := {t : Icc (0 : ℝ≥0) (mesh T n i) | (t : ℝ≥0) ≤ mesh T n j}
  refine ⟨hit (K i) a \ ⋃ j : {j : ℕ // j < i}, hit (K j) a,
    (isClosed_segment_hit a _ _).measurableSet.diff
      (MeasurableSet.iUnion fun _ ↦ (isClosed_segment_hit a _ _).measurableSet), ?_⟩
  change hitBy a (mesh T n i) \ _ = _
  rw [preimage_diff, preimage_iUnion, hitBy_preimage a (le_refl (mesh T n i))]
  congr 1
  congr 1
  funext j
  exact hitBy_preimage a (mesh_mono T n j.property.le)

private noncomputable def firstHit (a : ℝ) (ω : Path) : ℝ≥0 :=
  sInf {t | ω t ≤ -a}

private theorem firstHit_mem (a : ℝ) (ω : Path) {T : ℝ≥0} (hω : ω ∈ hitBy a T) :
    firstHit a ω ≤ T ∧ ω (firstHit a ω) ≤ -a := by
  obtain ⟨t, ht, hval⟩ := hω
  refine ⟨(csInf_le (s := {t : ℝ≥0 | ω t ≤ -a}) (OrderBot.bddBelow _) hval).trans ht.2, ?_⟩
  exact (isClosed_le ω.continuous continuous_const).csInf_mem ⟨t, hval⟩ (OrderBot.bddBelow _)

private theorem firstHit_eq (a : ℝ) (ha : 0 < a) (ω : Path) {T : ℝ≥0}
    (hω : ω ∈ hitBy a T) (h0 : ω 0 = 0) :
    ω (firstHit a ω) = -a := by
  refine (firstHit_mem a ω hω).2.antisymm ?_
  by_contra! hlt
  obtain ⟨t, ht, hval⟩ := intermediate_value_Icc' (bot_le : 0 ≤ firstHit a ω)
    ω.continuous.continuousOn (show -a ∈ Icc (ω (firstHit a ω)) (ω 0) by
      rw [h0]
      exact ⟨hlt.le, by linarith⟩)
  have hle : firstHit a ω ≤ t :=
    csInf_le (s := {t : ℝ≥0 | ω t ≤ -a}) (OrderBot.bddBelow _) hval.le
  have heq := hle.antisymm ht.2
  rw [← heq] at hval
  exact hlt.ne hval

private theorem meshBucket_dist (a : ℝ) (ha : 0 < a) (T : ℝ≥0) (ω : Path)
    (h0 : ω 0 = 0) (n i : ℕ) (hi : i < n + 2) (hw : ω ∈ meshBucket a T n i) :
    dist (mesh T n i) (firstHit a ω) ≤ (T : ℝ) / (n + 1) := by
  have hle : firstHit a ω ≤ mesh T n i := (firstHit_mem a ω hw.1).1
  cases i with
  | zero =>
    obtain ⟨u, hu, hval⟩ := hw.1
    rw [mesh_zero] at hu
    rw [le_antisymm hu.2 bot_le, h0] at hval
    linarith
  | succ j =>
    have hge : mesh T n j ≤ firstHit a ω := by
      by_contra! hlt
      exact hw.2 (mem_iUnion.2 ⟨⟨j, Nat.lt_succ_self _⟩,
        firstHit a ω, ⟨bot_le, hlt.le⟩, (firstHit_mem a ω hw.1).2⟩)
    change dist (mesh T n (j + 1) : ℝ) (firstHit a ω : ℝ) ≤ _
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.2 hle)),
      ← mesh_dist T n j (by omega)]
    exact sub_le_sub_left (NNReal.coe_le_coe.2 hge) _

private noncomputable def meshReflect (a : ℝ) (T : ℝ≥0) (n : ℕ) (ω : Path) : ℝ :=
  ∑ i ∈ Finset.range (n + 2),
    (meshBucket a T n i).indicator (fun p ↦ 2 * p (mesh T n i) - p T) ω

private theorem measurable_meshReflect (a : ℝ) (T : ℝ≥0) (n : ℕ) :
    Measurable (meshReflect a T n) := by
  unfold meshReflect
  apply Finset.measurable_sum
  intro i hi
  exact ((measurable_const.mul (continuous_eval_const _).measurable).sub
    (continuous_eval_const _).measurable).indicator (meshBucket_measurable a T n i)

private theorem meshReflect_eq (a : ℝ) (T : ℝ≥0) (n i : ℕ) {ω : Path}
    (hi : i ∈ Finset.range (n + 2)) (hω : ω ∈ meshBucket a T n i) :
    meshReflect a T n ω = 2 * ω (mesh T n i) - ω T := by
  classical
  unfold meshReflect
  rw [Finset.sum_eq_single i, indicator_of_mem hω]
  · intro j _ hji
    exact indicator_of_notMem
      (fun hj ↦ Set.disjoint_left.mp (meshBucket_disjoint a T n hji) hj hω) _
  · exact fun h ↦ (h hi).elim

private theorem meshReflect_tendsto (a : ℝ) (ha : 0 < a) (T : ℝ≥0) {ω : Path}
    (h0 : ω 0 = 0) (hω : ω ∈ hitBy a T) :
    Tendsto (fun n ↦ meshReflect a T n ω) atTop (𝓝 (-2 * a - ω T)) := by
  have ex (n : ℕ) : ∃ i ∈ Finset.range (n+2), ω ∈ meshBucket a T n i := by
    rw [← meshBucket_union a T n] at hω
    obtain ⟨i, hi, hw⟩ := mem_iUnion₂.mp hω
    exact ⟨i, hi, hw⟩
  choose i hi hw using ex
  have ht : Tendsto (fun n ↦ mesh T n (i n)) atTop (𝓝 (firstHit a ω)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ meshBucket_dist a ha T ω h0 n (i n) (Finset.mem_range.1 (hi n)) (hw n))
    simpa [Function.comp_def, Nat.cast_add] using
      (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hh := (ω.continuous.continuousAt.tendsto.comp ht).const_mul (2 : ℝ)
    |>.sub_const (ω T)
  rw [firstHit_eq a ha ω hω h0] at hh
  convert hh using 1
  · funext n
    exact meshReflect_eq a T n (i n) (hi n) (hw n)
  · ring_nf

private theorem meshReflect_integral (a : ℝ) (T : ℝ≥0) (n : ℕ)
    (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    (f : ℝ →ᵇ ℝ) :
    (∫ ω in hitBy a T, f (meshReflect a T n ω) ∂W) =
      ∫ ω in hitBy a T, f (ω T) ∂W := by
  have mf : Measurable f := f.continuous.measurable
  have mR := measurable_meshReflect a T n
  have mT : Measurable (fun ω : Path ↦ ω T) := (continuous_eval_const T).measurable
  have hinteg {g : Path → ℝ} (mg : Measurable g) : Integrable (fun ω ↦ f (g ω)) W :=
    (integrable_const ‖f‖).mono' (mf.comp mg).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ f.norm_coe_le_norm (g ω))
  rw [← meshBucket_union a T n]
  rw [integral_biUnion_finset (Finset.range (n + 2)) (fun i _ ↦ meshBucket_measurable a T n i)
      ((meshBucket_disjoint a T n).set_pairwise _) (fun _ _ ↦ (hinteg mR).integrableOn),
    integral_biUnion_finset (Finset.range (n + 2)) (fun i _ ↦ meshBucket_measurable a T n i)
      ((meshBucket_disjoint a T n).set_pairwise _) (fun _ _ ↦ (hinteg mT).integrableOn)]
  apply Finset.sum_congr rfl
  intro i hi
  let s := mesh T n i
  have hr : Measurable (fun ω : Path ↦ 2 * ω s - ω T) :=
    (measurable_const.mul (continuous_eval_const s).measurable).sub mT
  calc
    _ = ∫ ω in meshBucket a T n i, f (2 * ω s - ω T) ∂W := by
      apply setIntegral_congr_fun (meshBucket_measurable a T n i)
      intro ω hw
      exact congrArg f (meshReflect_eq a T n i hi hw)
    _ = _ := by
      obtain ⟨A, hA, heq⟩ := meshBucket_preimage a T n i
      rw [heq, ← integral_map hr.aemeasurable mf.aestronglyMeasurable,
        ← integral_map mT.aemeasurable mf.aestronglyMeasurable]
      have hst : mesh T n i ≤ T := min_le_right _ _
      rw [reflect_endpoint_restrict W hW hst hA]

private theorem reflect_hit_endpoint (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    (a : ℝ) (ha : 0 < a) (T : ℝ≥0) :
    (W.restrict (hitBy a T)).map (fun ω ↦ ω T) =
      (W.restrict (hitBy a T)).map (fun ω ↦ -2 * a - ω T) := by
  have mT : Measurable (fun ω : Path ↦ ω T) := (continuous_eval_const T).measurable
  have mr : Measurable (fun ω : Path ↦ -2 * a - ω T) := measurable_const.sub mT
  have hA : MeasurableSet (hitBy a T) := (isClosed_hit isCompact_Icc a).measurableSet
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have mf := f.continuous.measurable
  rw [integral_map mT.aemeasurable mf.aestronglyMeasurable,
    integral_map mr.aemeasurable mf.aestronglyMeasurable]
  have hlim := tendsto_integral_of_dominated_convergence
    (μ := W.restrict (hitBy a T)) (F := fun n ω ↦ f (meshReflect a T n ω))
    (f := fun ω ↦ f (-2 * a - ω T)) (fun _ ↦ ‖f‖)
    (fun n ↦ (mf.comp (measurable_meshReflect a T n)).aestronglyMeasurable)
    (integrable_const _)
    (fun n ↦ Eventually.of_forall (fun ω ↦ f.norm_coe_le_norm (meshReflect a T n ω)))
    (by
      filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hW.eval_zero_ae_eq_zero] with ω hω h0
      exact f.continuous.continuousAt.tendsto.comp (meshReflect_tendsto a ha T h0 hω))
  simp_rw [meshReflect_integral a T _ W hW f] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

private noncomputable def killedEndpoint (W : Measure Path) (a : ℝ) (T : ℝ≥0) : Measure ℝ :=
  (W.restrict (hitBy a T)ᶜ).map (fun ω ↦ a + ω T)

private theorem killedEndpoint_add_reflected (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    {a : ℝ} (ha : 0 < a) (T : ℝ≥0) :
    killedEndpoint W a T + (gaussianReal (-a) T).restrict (Ioi 0) =
      (gaussianReal a T).restrict (Ioi 0) := by
  let Z := fun ω : Path ↦ ω T
  let U := fun z : ℝ ↦ a + z
  let V := fun z : ℝ ↦ -a + z
  let A := hitBy a T
  have mZ : Measurable Z := (continuous_eval_const T).measurable
  have mU : Measurable U := measurable_const.add measurable_id
  have mV : Measurable V := measurable_const.add measurable_id
  have hA : MeasurableSet A := (isClosed_hit isCompact_Icc a).measurableSet
  have hZ : W.map Z = gaussianReal 0 T := (hW.hasLaw_eval T).map_eq
  have hU : W.map (U ∘ Z) = gaussianReal a T := by
    rw [← Measure.map_map mU mZ, hZ, gaussianReal_map_const_add, zero_add]
  have hV : W.map (fun ω ↦ -a - Z ω) = gaussianReal (-a) T := by
    change W.map (V ∘ Neg.neg ∘ Z) = _
    rw [← Measure.map_map mV (measurable_neg.comp mZ), ← Measure.map_map measurable_neg mZ,
      hZ, gaussianReal_map_neg, neg_zero, gaussianReal_map_const_add, zero_add]
  have href : (W.restrict A).map (U ∘ Z) = (W.restrict A).map (fun ω ↦ -a - Z ω) := by
    have h := reflect_hit_endpoint W hW a ha T
    have he : (fun ω ↦ -a - Z ω) = U ∘ (fun ω ↦ -2 * a - Z ω) := by
      funext ω
      dsimp [U, Function.comp_def]
      ring
    have mr : Measurable (fun ω ↦ -2 * a - Z ω) := measurable_const.sub mZ
    rw [he, ← Measure.map_map mU mZ, ← Measure.map_map mU mr]
    exact congrArg (fun μ : Measure ℝ ↦ μ.map U) h
  have hs : ((W.restrict Aᶜ).map (U ∘ Z)).restrict (Ioi 0) =
      (W.restrict Aᶜ).map (U ∘ Z) := by
    ext E hE
    rw [Measure.restrict_apply hE, Measure.map_apply (mU.comp mZ) (hE.inter measurableSet_Ioi),
      Measure.map_apply (mU.comp mZ) hE,
      Measure.restrict_apply ((mU.comp mZ) (hE.inter measurableSet_Ioi)),
      Measure.restrict_apply ((mU.comp mZ) hE)]
    congr 1
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, Function.comp_apply]
    constructor
    · tauto
    · rintro ⟨he, hn⟩
      refine ⟨⟨he, ?_⟩, hn⟩
      by_contra! hw
      exact hn ⟨T, ⟨bot_le, le_rfl⟩, (show ω T ≤ -a by
        change a + ω T ≤ 0 at hw
        linarith)⟩
  have ht : ((W.restrict A).map (fun ω ↦ -a - Z ω)).restrict (Ioi 0) =
      (W.map (fun ω ↦ -a - Z ω)).restrict (Ioi 0) := by
    have m : Measurable (fun ω ↦ -a - Z ω) := measurable_const.sub mZ
    ext E hE
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE,
      Measure.map_apply m (hE.inter measurableSet_Ioi),
      Measure.map_apply m (hE.inter measurableSet_Ioi),
      Measure.restrict_apply (m (hE.inter measurableSet_Ioi))]
    congr 1
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_Ioi]
    constructor
    · tauto
    · rintro ⟨he, hw⟩
      exact ⟨⟨he, hw⟩, T, ⟨bot_le, le_rfl⟩, (show ω T ≤ -a by
        change 0 < -a - ω T at hw
        linarith)⟩
  have hsum := congrArg (fun μ : Measure Path ↦ (μ.map (U ∘ Z)).restrict (Ioi (0 : ℝ)))
    (Measure.restrict_compl_add_restrict (μ := W) hA)
  rw [Measure.map_add _ _ (mU.comp mZ), Measure.restrict_add,
    hs, href, ht, hU, hV] at hsum
  exact hsum

private theorem killedEndpoint_density (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    killedEndpoint W a T = (volume.restrict (Ioi 0)).withDensity
      (fun y ↦ ENNReal.ofReal (gaussianPDFReal a T y - gaussianPDFReal (-a) T y)) := by
  let k := fun y ↦ ENNReal.ofReal (gaussianPDFReal a T y - gaussianPDFReal (-a) T y)
  have hp : ∀ y : ℝ, y ∈ Ioi 0 → gaussianPDFReal (-a) T y ≤ gaussianPDFReal a T y := by
    intro y hy
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    change 0 < y at hy
    nlinarith
  have hk : Measurable k :=
    ((measurable_gaussianPDFReal a T).sub (measurable_gaussianPDFReal (-a) T)).ennreal_ofReal
  have hsum : (volume.restrict (Ioi 0)).withDensity k +
      (gaussianReal (-a) T).restrict (Ioi 0) = (gaussianReal a T).restrict (Ioi 0) := by
    rw [gaussianReal_of_var_ne_zero (-a) hT.ne', gaussianReal_of_var_ne_zero a hT.ne',
      restrict_withDensity measurableSet_Ioi, restrict_withDensity measurableSet_Ioi,
      ← withDensity_add_left hk]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    change ENNReal.ofReal (gaussianPDFReal a T y - gaussianPDFReal (-a) T y) +
      ENNReal.ofReal (gaussianPDFReal (-a) T y) = ENNReal.ofReal (gaussianPDFReal a T y)
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hp y hy)) (gaussianPDFReal_nonneg _ _ _),
      sub_add_cancel]
  have he := (killedEndpoint_add_reflected W hW ha T).trans hsum.symm
  ext E hE
  have heE := congrArg (fun μ : Measure ℝ ↦ μ E) he
  simp only [Measure.add_apply] at heE
  exact (ENNReal.add_left_inj (measure_ne_top _ _)).mp heE

private noncomputable def bridge (T : ℝ≥0) (ω : Path) :
    ContinuousMap (Icc (0 : ℝ≥0) T) ℝ :=
  ⟨fun s ↦ ω s - ((s : ℝ≥0) : ℝ) / (T : ℝ) * ω T, by fun_prop⟩

private theorem measurable_bridge (T : ℝ≥0) : Measurable (bridge T) := by
  letI : PolishSpace (ContinuousMap (Icc 0 T) ℝ) := ⟨⟩
  exact continuousMap_measurable fun s ↦
    (continuous_eval_const (s : ℝ≥0)).measurable.sub
      (measurable_const.mul (continuous_eval_const T).measurable)

set_option maxHeartbeats 400000 in
private theorem endpoint_bridge_indep (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    {T : ℝ≥0} (hT : 0 < T) :
    IndepFun (fun ω : Path ↦ ω T) (bridge T) W := by
  classical
  let A := Icc (0 : ℝ≥0) T
  letI : PolishSpace (ContinuousMap A ℝ) := ⟨⟩
  let X (_ : Unit) (ω : Path) := ω T
  let Y (s : A) (ω : Path) := bridge T ω s
  have hG : IsGaussianProcess (Sum.elim X Y) W := by
    apply hW.isGaussianProcess.of_isGaussianProcess
    rintro (_ | s)
    · exact ⟨{T}, ContinuousLinearMap.proj ⟨T, by simp⟩, by intro ω; rfl⟩
    · refine ⟨{(s : ℝ≥0), T}, ContinuousLinearMap.proj ⟨s, by simp⟩ -
        (((s : ℝ≥0) : ℝ) / (T : ℝ)) • ContinuousLinearMap.proj ⟨T, by simp⟩, ?_⟩
      intro ω
      rfl
  have hind := hG.indepFun_of_covariance_eq_zero
    (fun _ ↦ (continuous_eval_const T).measurable.aemeasurable)
    (fun s ↦ ((continuous_eval_const s).measurable.comp (measurable_bridge T)).aemeasurable)
    (by
      intro _ s
      change cov[(fun ω : Path ↦ ω T),
        (fun ω : Path ↦ ω s - ((s : ℝ≥0) : ℝ) / (T : ℝ) * ω T); W] = 0
      have hmem (t : ℝ≥0) := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
      rw [covariance_fun_sub_right (hmem T) (hmem _) ((hmem T).const_mul _),
        covariance_const_mul_right, hW.covariance_eval, hW.covariance_eval,
        min_eq_right s.property.2, min_self,
        div_mul_cancel₀ _ (ne_of_gt (NNReal.coe_pos.2 hT)), sub_self])
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense A
  letI : Countable D := hDc.to_subtype
  obtain ⟨F, hF, hFinv⟩ := (evalEmbedding hDd).exists_measurable_extend
    (g := id) measurable_id (fun _ ↦ inferInstance)
  have hi := hind.comp (measurable_pi_apply ())
    (hF.comp (measurable_pi_lambda _ (fun s : D ↦ measurable_pi_apply (s : A))))
  apply hi.congr (Eventually.of_forall fun _ ↦ rfl)
  exact Eventually.of_forall (fun ω ↦ congr_fun hFinv (bridge T ω))

private noncomputable def driftWeight (c : ℝ) (T : ℝ≥0) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (c * z - c ^ 2 * T / 2))

private theorem measurable_driftWeight (c : ℝ) (T : ℝ≥0) :
    Measurable (driftWeight c T) := by
  unfold driftWeight
  fun_prop

private theorem gaussian_driftWeight (c : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    (gaussianReal 0 T).withDensity (driftWeight c T) = gaussianReal (c * T) T := by
  rw [gaussianReal_of_var_ne_zero 0 hT.ne', gaussianReal_of_var_ne_zero _ hT.ne',
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_driftWeight c T)]
  congr 1
  funext z
  rw [Pi.mul_apply, gaussianPDF_def, gaussianPDF_def, driftWeight,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  have hTr : (T : ℝ) ≠ 0 := ne_of_gt (NNReal.coe_pos.2 hT)
  field_simp
  <;> ring

private theorem density_pushforward {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (W : Measure Ω) {F : Ω → E} (mF : Measurable F) {w : E → ℝ≥0∞}
    (mw : Measurable w) :
    (W.withDensity (w ∘ F)).map F = (W.map F).withDensity w := by
  ext A hA
  rw [Measure.map_apply mF hA, withDensity_apply _ (mF hA), withDensity_apply _ hA,
    Measure.restrict_map mF hA, lintegral_map mw mF]
  rfl

private def addDrift (c : ℝ) (ω : Path) : Path :=
  ⟨fun t ↦ ω t + c * (t : ℝ), by fun_prop⟩

private theorem drift_segment_density (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    (c : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    W.map (initialSegment T ∘ addDrift c) =
      (W.withDensity (fun ω ↦ driftWeight c T (ω T))).map (initialSegment T) := by
  let A := Icc (0 : ℝ≥0) T
  let E := ContinuousMap A ℝ
  letI : PolishSpace E := ⟨⟩
  let Z := fun ω : Path ↦ ω T
  let G := fun ω ↦ (Z ω, bridge T ω)
  let H := fun p : ℝ × E ↦ (p.1 + c * (T : ℝ), p.2)
  let rebuild := fun p : ℝ × E ↦
    (⟨fun t : A ↦ p.2 t + ((t : ℝ≥0) : ℝ) / (T : ℝ) * p.1, by fun_prop⟩ : E)
  have mZ : Measurable Z := (continuous_eval_const T).measurable
  have mB := measurable_bridge T
  have mG : Measurable G := mZ.prodMk mB
  have mH : Measurable H := (measurable_fst.add measurable_const).prodMk measurable_snd
  have mR : Measurable rebuild := continuousMap_measurable fun t ↦
    ((continuous_eval_const t).measurable.comp measurable_snd).add
      (measurable_const.mul measurable_fst)
  have hG : W.map G = (gaussianReal 0 T).prod (W.map (bridge T)) := by
    rw [(endpoint_bridge_indep W hW hT).map_prod_eq_prod_map_map mZ.aemeasurable mB.aemeasurable]
    rw [show W.map Z = gaussianReal 0 T from (hW.hasLaw_eval T).map_eq]
  have hR : rebuild ∘ G = initialSegment T := by
    funext ω
    ext t
    change ω t - _ * ω T + _ * ω T = ω t
    ring
  have hRH : rebuild ∘ H ∘ G = initialSegment T ∘ addDrift c := by
    funext ω
    ext t
    change ω t - (((t : ℝ≥0) : ℝ) / (T : ℝ)) * ω T +
      (((t : ℝ≥0) : ℝ) / (T : ℝ)) * (ω T + c * (T : ℝ)) = ω t + c * (t : ℝ≥0)
    have hTr : (T : ℝ) ≠ 0 := ne_of_gt (NNReal.coe_pos.2 hT)
    field_simp
    <;> ring
  have mw : Measurable (driftWeight c T ∘ Prod.fst : ℝ × E → ℝ≥0∞) :=
    (measurable_driftWeight c T).comp measurable_fst
  rw [← hRH, ← hR, ← Measure.map_map mR (mH.comp mG), ← Measure.map_map mH mG,
    ← Measure.map_map mR mG,
    show (fun ω : Path ↦ driftWeight c T (ω T)) = (driftWeight c T ∘ Prod.fst) ∘ G from rfl,
    density_pushforward W mG mw, hG]
  congr 1
  change ((gaussianReal 0 T).prod (W.map (bridge T))).map
      (Prod.map (· + c * (T : ℝ)) id) =
    ((gaussianReal 0 T).prod (W.map (bridge T))).withDensity (fun p ↦ driftWeight c T p.1)
  rw [← prod_withDensity_left (measurable_driftWeight c T), ← Measure.map_prod_map _ _
    (by fun_prop : Measurable (· + c * (T : ℝ))) measurable_id, Measure.map_id,
    gaussianReal_map_add_const, zero_add, gaussian_driftWeight c hT]


private noncomputable def scaledKernel (a t y : ℝ) : ℝ :=
  Real.exp (-y) * Real.exp (-(y - a) ^ 2 / (2 * t)) *
    (t * (1 - Real.exp (-(2 * a * y) / t)))

private theorem exp_diff_bounds (c t : ℝ) (hc : 0 ≤ c) (ht : 0 < t) :
    c * Real.exp (-c / t) ≤ t * (1 - Real.exp (-c / t)) ∧
      t * (1 - Real.exp (-c / t)) ≤ c := by
  have h_cancel : c / t * t = c := div_mul_cancel₀ c ht.ne'
  constructor
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c / t))
      (Real.exp_pos (-c / t)).le
    have he : Real.exp (c / t) * Real.exp (-c / t) = 1 := by
      rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
    rw [he, add_mul, one_mul] at h
    have h := mul_le_mul_of_nonneg_right h ht.le
    rw [add_mul, one_mul, mul_assoc (c / t),
      mul_comm (Real.exp (-c / t)) t, ← mul_assoc, h_cancel] at h
    linarith
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-c / t)) ht.le
    rw [add_mul, one_mul, neg_div, neg_mul, h_cancel] at h
    rw [← neg_div] at h
    linarith

private theorem scaledKernel_bounds (a t y : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hy : 0 < y) :
    0 ≤ scaledKernel a t y ∧ scaledKernel a t y ≤ 2 * a * (Real.exp (-y) * y) := by
  have hc : 0 ≤ 2 * a * y := by positivity
  obtain ⟨hl, hu⟩ := exp_diff_bounds _ _ hc ht
  have hleft : 0 ≤ t * (1 - Real.exp (-(2 * a * y) / t)) :=
    (mul_nonneg hc (Real.exp_pos _).le).trans hl
  have hexp : Real.exp (-(y - a) ^ 2 / (2 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  constructor
  · exact mul_nonneg (by positivity) hleft
  unfold scaledKernel
  calc
    _ ≤ Real.exp (-y) * 1 * (t * (1 - Real.exp (-(2 * a * y) / t))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le) hleft
    _ ≤ Real.exp (-y) * 1 * (2 * a * y) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

private theorem scaledKernel_tendsto_pointwise (a y : ℝ) (ha : 0 ≤ a) (hy : 0 < y) :
    Tendsto (fun t : ℝ ↦ scaledKernel a t y) atTop
      (𝓝 (2 * a * (Real.exp (-y) * y))) := by
  have hdiv (k : ℝ) : Tendsto (fun t : ℝ ↦ k / t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul k :
      Tendsto (fun t : ℝ ↦ k * t⁻¹) atTop (𝓝 (k * 0)))
  let c := 2 * a * y
  have hlow : Tendsto (fun t : ℝ ↦ c * Real.exp (-c / t)) atTop (𝓝 c) := by
    have he := Real.continuous_exp.continuousAt (x := (0 : ℝ)) |>.tendsto.comp (hdiv (-c))
    simpa using he.const_mul c
  have hmain : Tendsto (fun t : ℝ ↦ t * (1 - Real.exp (-c / t))) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (exp_diff_bounds c t (by dsimp [c]; positivity) ht).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (exp_diff_bounds c t (by dsimp [c]; positivity) ht).2
  have hfac : Tendsto (fun t : ℝ ↦ Real.exp (-y) * Real.exp (-(y - a) ^ 2 / (2 * t)))
      atTop (𝓝 (Real.exp (-y))) := by
    have hd := hdiv (-(y - a) ^ 2 / 2)
    simp only [div_div] at hd
    have he := Real.continuous_exp.continuousAt (x := (0 : ℝ)) |>.tendsto.comp hd
    simpa using he.const_mul (Real.exp (-y))
  rw [show 2 * a * (Real.exp (-y) * y) = Real.exp (-y) * c by dsimp [c]; ring]
  exact hfac.mul hmain

private theorem scaledKernel_tendsto (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun t : ℝ ↦ ∫ y : ℝ in Ioi 0, scaledKernel a t y) atTop (𝓝 (2 * a)) := by
  have hInt : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    norm_num [Real.rpow_one] at h
    exact h
  have hValue : (∫ y : ℝ in Ioi 0, Real.exp (-y) * y) = 1 := by
    calc
      _ = Real.Gamma 2 := by rw [Real.Gamma_eq_integral (by norm_num)]; norm_num
      _ = 1 := by norm_num
  have hd := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := scaledKernel a) (f := fun y ↦ 2 * a * (Real.exp (-y) * y))
      (fun y ↦ 2 * a * (Real.exp (-y) * y))
      (Eventually.of_forall fun t ↦ (show Continuous (scaledKernel a t) by
        unfold scaledKernel
        fun_prop).aestronglyMeasurable)
      (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        obtain ⟨hl, hu⟩ := scaledKernel_bounds a t y ha ht hy
        simpa [Real.norm_eq_abs, abs_of_nonneg hl] using hu)
      (hInt.const_mul (2 * a))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact scaledKernel_tendsto_pointwise a y ha hy)
  rwa [integral_const_mul, hValue, mul_one] at hd

private noncomputable def normalizedSurvival (a t : ℝ) : ℝ :=
  ∫ y : ℝ in Ioi 0, scaledKernel a t y

private noncomputable def survivalNorm (T : ℝ≥0) : ℝ :=
  Real.sqrt (2 * Real.pi * T) * T

private theorem survivalNorm_pos {T : ℝ≥0} (hT : 0 < T) :
    0 < survivalNorm T := by
  have h : 0 < (T : ℝ) := NNReal.coe_pos.2 hT
  unfold survivalNorm
  positivity

private theorem normalizedSurvival_bounds (a : ℝ) {t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    0 ≤ normalizedSurvival a t ∧ normalizedSurvival a t ≤ 2 * a := by
  have hm := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 0))
  have hel : ∫ y : ℝ in Ioi 0, Real.exp (-y) * y = 1 := by
    calc
      _ = Real.Gamma 2 := by rw [Real.Gamma_eq_integral (by norm_num)]; norm_num
      _ = 1 := by norm_num
  have hIG : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    norm_num [Real.rpow_one] at h
    exact h
  have hI : IntegrableOn (scaledKernel a t) (Ioi 0) :=
    (hIG.const_mul (2 * a)).mono'
      ((show Continuous (scaledKernel a t) by unfold scaledKernel; fun_prop).aestronglyMeasurable)
      (by filter_upwards [hm] with y hy
          obtain ⟨hl, hu⟩ := scaledKernel_bounds a t y ha ht hy
          simpa [Real.norm_eq_abs, abs_of_nonneg hl] using hu)
  refine ⟨integral_nonneg_of_ae ?_, ?_⟩
  · filter_upwards [hm] with y hy
    exact (scaledKernel_bounds a t y ha ht hy).1
  · calc
      _ ≤ ∫ y : ℝ in Ioi 0, 2 * a * (Real.exp (-y) * y) :=
        integral_mono_ae hI (hIG.const_mul _) (by
          filter_upwards [hm] with y hy
          exact (scaledKernel_bounds a t y ha ht hy).2)
      _ = _ := by rw [integral_const_mul, hel, mul_one]

private theorem killed_exp_integral (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    (∫ ω in (hitBy a T)ᶜ, Real.exp (-(a + ω T)) ∂W) =
      normalizedSurvival a T / survivalNorm T := by
  have mZ : Measurable (fun ω : Path ↦ a + ω T) :=
    measurable_const.add (continuous_eval_const T).measurable
  have hd : Measurable (fun y ↦ ENNReal.ofReal
      (gaussianPDFReal a T y - gaussianPDFReal (-a) T y)) :=
    ((measurable_gaussianPDFReal a T).sub (measurable_gaussianPDFReal (-a) T)).ennreal_ofReal
  have hTr : 0 < (T : ℝ) := NNReal.coe_pos.2 hT
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * T) := by positivity
  calc
    _ = ∫ y : ℝ, Real.exp (-y) ∂(killedEndpoint W a T) := by
      exact (integral_map mZ.aemeasurable
        (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable).symm
    _ = ∫ y : ℝ in Ioi 0, scaledKernel a T y / survivalNorm T := by
      rw [killedEndpoint_density W hW ha hT,
        integral_withDensity_eq_integral_toReal_smul hd
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change 0 < y at hy
      have hpow : -(y - -a) ^ 2 / (2 * (T : ℝ)) =
          -(y - a) ^ 2 / (2 * (T : ℝ)) + -(2 * a * y) / (T : ℝ) := by
        field_simp
        <;> ring
      simp only [gaussianPDFReal_def, hpow, Real.exp_add]
      have he : Real.exp (-(2 * a * y) / (T : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          apply div_nonpos_of_nonpos_of_nonneg _ hTr.le
          exact neg_nonpos.mpr (by positivity))
      have hnon : 0 ≤ (Real.sqrt (2 * Real.pi * T))⁻¹ *
          Real.exp (-(y - a) ^ 2 / (2 * (T : ℝ))) *
            (1 - Real.exp (-(2 * a * y) / (T : ℝ))) := by positivity
      rw [show (Real.sqrt (2 * Real.pi * T))⁻¹ * Real.exp (-(y - a) ^ 2 / (2 * (T : ℝ))) -
            (Real.sqrt (2 * Real.pi * T))⁻¹ * (Real.exp (-(y - a) ^ 2 / (2 * (T : ℝ))) *
              Real.exp (-(2 * a * y) / (T : ℝ))) =
          (Real.sqrt (2 * Real.pi * T))⁻¹ * Real.exp (-(y - a) ^ 2 / (2 * (T : ℝ))) *
            (1 - Real.exp (-(2 * a * y) / (T : ℝ))) by ring,
        ENNReal.toReal_ofReal hnon, smul_eq_mul]
      unfold scaledKernel survivalNorm
      field_simp
      <;> ring
    _ = _ := integral_div _ _

private theorem shiftPath_law (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W) (S : ℝ≥0) :
    W.map (shiftPath S) = W := by
  apply eval_map_injective
  change (W.map (shiftPath S)).map (fun (ω : Path) t ↦ ω t) =
    W.map (fun (ω : Path) t ↦ ω t)
  have mE : Measurable (fun (ω : Path) (t : ℝ≥0) ↦ ω t) :=
    measurable_pi_lambda _ (fun t ↦ (continuous_eval_const t).measurable)
  rw [Measure.map_map mE (measurable_shiftPath S)]
  apply IsProjectiveLimit.unique (P := projectiveFamily)
  · intro I
    rw [Measure.map_map (Finset.measurable_restrict I) (mE.comp (measurable_shiftPath S))]
    exact ((hW.shift S).hasLaw I).map_eq
  · intro I
    rw [Measure.map_map (Finset.measurable_restrict I) mE]
    exact (hW.hasLaw I).map_eq

private def translated (a : ℝ) (ω : Path) : Path :=
  ⟨fun t ↦ a + ω t, by fun_prop⟩

private theorem measurable_translated {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → ℝ} {ω : Ω → Path} (ma : Measurable a) (mω : Measurable ω) :
    Measurable (fun p ↦ translated (a p) (ω p)) := by
  letI : PolishSpace Path := ⟨⟩
  exact continuousMap_measurable fun t ↦
    ma.add ((continuous_eval_const t).measurable.comp mω)

private theorem not_hitBy (a : ℝ) (T : ℝ≥0) (ω : Path) :
    ω ∈ (hitBy a T)ᶜ ↔ ∀ t : ℝ≥0, t ≤ T → 0 < a + ω t := by
  simp only [mem_compl_iff, hitBy, hit, mem_setOf_eq, not_exists, not_and,
    mem_Icc, show ∀ t : ℝ≥0, 0 ≤ t from fun _ ↦ bot_le, true_and, not_le,
    neg_lt_iff_pos_add, add_comm]

private theorem hitBy_split (a : ℝ) (S D : ℝ≥0) (ω : Path) :
    ω ∈ (hitBy a (S + D))ᶜ ↔ ω ∈ (hitBy a S)ᶜ ∧
      translated (a + ω S) (shiftPath S ω) ∈ (hitBy 0 D)ᶜ := by
  simp only [not_hitBy, zero_add]
  have he (u : ℝ≥0) : translated (a + ω S) (shiftPath S ω) u = a + ω (S + u) := by
    change a + ω S + (ω (S + u) - ω S) = a + ω (S + u)
    ring
  simp only [he]
  constructor
  · intro h
    exact ⟨fun t ht ↦ h t (ht.trans le_self_add), fun u hu ↦ h _ (add_le_add_right hu _)⟩
  · rintro ⟨h₁, h₂⟩ t ht
    by_cases h : t ≤ S
    · exact h₁ t h
    · have hs : S ≤ t := le_of_not_ge h
      have hh := h₂ (t - S) (tsub_le_iff_right.2 (by simpa [add_comm] using ht))
      rwa [add_tsub_cancel_of_le hs] at hh

set_option maxHeartbeats 500000 in
private theorem weighted_survival_split (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    (a : ℝ) (S : ℝ≥0) {D : ℝ≥0} (hD : 0 < D)
    (f : ContinuousMap (Icc (0 : ℝ≥0) S) ℝ →ᵇ ℝ) :
    (∫ ω in (hitBy a (S + D))ᶜ,
      f (initialSegment S ω) * Real.exp (-(a + ω (S + D))) ∂W) =
      ∫ ω in (hitBy a S)ᶜ, f (initialSegment S ω) *
        (normalizedSurvival (a + ω S) D / survivalNorm D) ∂W := by
  classical
  let E := ContinuousMap (Icc (0 : ℝ≥0) S) ℝ
  let s : Icc (0 : ℝ≥0) S := ⟨S, bot_le, le_rfl⟩
  let G := initialSegment S
  let F := fun ω ↦ (G ω, shiftPath S ω)
  let A : Set E := (hit univ a)ᶜ
  let U : E × Path → Path := fun p ↦ translated (a + p.1 s) p.2
  let B := U ⁻¹' (hitBy 0 D)ᶜ
  let H : E × Path → ℝ := ((A ×ˢ univ) ∩ B).indicator
    (fun p ↦ f p.1 * Real.exp (-U p D))
  have mA : MeasurableSet A := (isClosed_hit isCompact_univ a).measurableSet.compl
  have mU : Measurable U :=
    measurable_translated (measurable_const.add
      ((continuous_eval_const s).measurable.comp measurable_fst)) measurable_snd
  have mB : MeasurableSet B := mU (isClosed_hit isCompact_Icc 0).measurableSet.compl
  have mf := f.continuous.measurable
  have mH : Measurable H :=
    ((mf.comp measurable_fst).mul
      (Real.continuous_exp.measurable.comp
        ((continuous_eval_const D).measurable.comp mU).neg)).indicator
      ((mA.prod MeasurableSet.univ).inter mB)
  have hH (p : E × Path) : ‖H p‖ ≤ ‖f‖ := by
    by_cases hp : p ∈ (A ×ˢ univ) ∩ B
    · have hu : 0 < U p D := by
        simpa only [zero_add] using (not_hitBy 0 D (U p)).1 hp.2 D le_rfl
      rw [show H p = _ from indicator_of_mem hp _, norm_mul,
        Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2
        (neg_nonpos.2 hu.le))).trans (f.norm_coe_le_norm p.1)
    · rw [show H p = 0 from indicator_of_notMem hp _, norm_zero]
      exact norm_nonneg _
  have mG : Measurable G := measurable_initialSegment S
  have mF : Measurable F := mG.prodMk (measurable_shiftPath S)
  have hprod : W.map F = (W.map G).prod W := by
    have h := (segment_shift_indep W hW S).symm.map_prod_eq_prod_map_map
      mG.aemeasurable (measurable_shiftPath S).aemeasurable
    rwa [shiftPath_law W hW S] at h
  have hA (ω : Path) : G ω ∈ A ↔ ω ∈ (hitBy a S)ᶜ := by
    simp only [A, G, mem_compl_iff, hitBy, hit, mem_setOf_eq, mem_univ, true_and]
    exact not_congr ⟨fun ⟨t, ht⟩ ↦ ⟨t, t.property, ht⟩,
      fun ⟨t, ht, hval⟩ ↦ ⟨⟨t, ht⟩, hval⟩⟩
  have hF (ω : Path) : F ω ∈ (A ×ˢ univ) ∩ B ↔ ω ∈ (hitBy a (S + D))ᶜ := by
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true, B, mem_preimage, F]
    rw [hA, hitBy_split]
    rfl
  have hEnd (ω : Path) : U (F ω) D = a + ω (S + D) := by
    change a + ω S + (ω (S + D) - ω S) = a + ω (S + D)
    ring
  have hEq (ω : Path) :
      H (F ω) = (hitBy a (S + D))ᶜ.indicator
        (fun ω ↦ f (G ω) * Real.exp (-(a + ω (S + D)))) ω := by
    by_cases h : ω ∈ (hitBy a (S + D))ᶜ
    · exact (indicator_of_mem ((hF ω).2 h) _).trans
        (by rw [indicator_of_mem h, hEnd])
    · rw [show H (F ω) = 0 from indicator_of_notMem (mt (hF ω).1 h) _,
        indicator_of_notMem h]
  have hAT : MeasurableSet (hitBy a (S + D))ᶜ :=
    (isClosed_hit isCompact_Icc a).measurableSet.compl
  have hAS : MeasurableSet (hitBy a S)ᶜ :=
    (isClosed_hit isCompact_Icc a).measurableSet.compl
  rw [← integral_indicator hAT,
    ← integral_congr_ae (Eventually.of_forall hEq),
    ← integral_map mF.aemeasurable mH.aestronglyMeasurable, hprod,
    integral_prod H ((integrable_const ‖f‖).mono' mH.aestronglyMeasurable
      (Eventually.of_forall hH))]
  have mInner : AEStronglyMeasurable (fun p : E ↦ ∫ y, H (p, y) ∂W) (W.map G) :=
    mH.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  rw [integral_map mG.aemeasurable mInner,
    ← integral_indicator hAS]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω ↦ ?_
  by_cases hw : ω ∈ (hitBy a S)ᶜ
  · have hg : G ω ∈ A := (hA ω).2 hw
    have hpos := (not_hitBy a S ω).1 hw S le_rfl
    have hI (y : Path) : H (G ω, y) = (hitBy (a + ω S) D)ᶜ.indicator
        (fun y ↦ f (G ω) * Real.exp (-(a + ω S + y D))) y := by
      have hm : (G ω, y) ∈ (A ×ˢ univ) ∩ B ↔ y ∈ (hitBy (a + ω S) D)ᶜ := by
        simp only [mem_inter_iff, mem_prod, hg, mem_univ, true_and, B, mem_preimage,
          not_hitBy, zero_add]
        rfl
      by_cases hy : y ∈ (hitBy (a + ω S) D)ᶜ
      · rw [show H (G ω, y) = _ from indicator_of_mem (hm.2 hy) _,
          indicator_of_mem hy] <;> rfl
      · rw [show H (G ω, y) = 0 from indicator_of_notMem (mt hm.1 hy) _,
          indicator_of_notMem hy]
    change (∫ y, H (G ω, y) ∂W) = _
    have hAD : MeasurableSet (hitBy (a + ω S) D)ᶜ :=
      (isClosed_hit isCompact_Icc _).measurableSet.compl
    rw [integral_congr_ae (Eventually.of_forall hI), integral_indicator hAD,
      integral_const_mul, killed_exp_integral W hW hpos hD, indicator_of_mem hw]
  · rw [indicator_of_notMem hw]
    have hz (y : Path) : H (G ω, y) = 0 :=
      indicator_of_notMem (fun h ↦ hw ((hA ω).1 h.1.1)) _
    simp [hz]

private theorem measurable_normalizedSurvival (D : ℝ) :
    Measurable (fun a ↦ normalizedSurvival a D) := by
  have h : Continuous (fun p : ℝ × ℝ ↦ scaledKernel p.1 D p.2) := by
    unfold scaledKernel
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem survivalNorm_ratio_tendsto (S : ℝ≥0) :
    Tendsto (fun T : ℝ≥0 ↦ survivalNorm T / survivalNorm (T - S)) atTop (𝓝 1) := by
  have ht : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.2 tendsto_id
  have hd : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ) - (S : ℝ)) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-(S : ℝ)) ht
  have hratio : Tendsto (fun T : ℝ≥0 ↦ 1 + (S : ℝ) / ((T : ℝ) - (S : ℝ)))
      atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp hd).const_mul
      (S : ℝ)).const_add (1 : ℝ)
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hratio).mul hratio
  simp only [Real.sqrt_one, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop S] with T hT
  have hs : (S : ℝ) < (T : ℝ) := NNReal.coe_lt_coe.2 hT
  have hts : 0 < (T : ℝ) - (S : ℝ) := sub_pos.2 hs
  have hval : 1 + (S : ℝ) / ((T : ℝ) - (S : ℝ)) = (T : ℝ) / ((T : ℝ) - (S : ℝ)) := by
    field_simp
    <;> ring
  simp only [Function.comp_apply]
  rw [hval, survivalNorm, survivalNorm, NNReal.coe_sub hT.le, mul_div_mul_comm,
    ← Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi * (T : ℝ))]
  rw [show (2 * Real.pi * (T : ℝ)) / (2 * Real.pi * ((T : ℝ) - (S : ℝ))) =
    (T : ℝ) / ((T : ℝ) - (S : ℝ)) by
      field_simp [Real.pi_ne_zero, hts.ne']]

private theorem normalizedSurvival_tendsto_shift (a : ℝ) (ha : 0 ≤ a) (S : ℝ≥0) :
    Tendsto (fun T : ℝ≥0 ↦ normalizedSurvival a (T - S : ℝ≥0)) atTop (𝓝 (2 * a)) := by
  have ht : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.2 tendsto_id
  have hd : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ) - (S : ℝ)) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-(S : ℝ)) ht
  apply ((scaledKernel_tendsto a ha).comp hd).congr'
  filter_upwards [eventually_ge_atTop S] with T hT
  change normalizedSurvival a ((T : ℝ) - (S : ℝ)) =
    normalizedSurvival a ((T - S : ℝ≥0) : ℝ)
  rw [NNReal.coe_sub hT]

private theorem normalized_weighted_survival_tendsto
    (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    (a : ℝ) (S : ℝ≥0)
    (f : ContinuousMap (Icc (0 : ℝ≥0) S) ℝ →ᵇ ℝ) :
    Tendsto (fun T : ℝ≥0 ↦ survivalNorm T * ∫ ω in (hitBy a T)ᶜ,
      f (initialSegment S ω) * Real.exp (-(a + ω T)) ∂W)
      atTop (𝓝 (∫ ω in (hitBy a S)ᶜ, f (initialSegment S ω) * (2 * (a + ω S)) ∂W)) := by
  let k := fun ω : Path ↦ a + ω S
  let g := fun ω : Path ↦ f (initialSegment S ω)
  have mk : Measurable k := measurable_const.add (continuous_eval_const S).measurable
  have mg : Measurable g := f.continuous.measurable.comp (measurable_initialSegment S)
  have hk : Integrable k W := integrable_const _ |>.add (hW.integrable_eval S)
  have hA : MeasurableSet (hitBy a S)ᶜ := (isClosed_hit isCompact_Icc a).measurableSet.compl
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := W.restrict (hitBy a S)ᶜ)
    (F := fun T : ℝ≥0 ↦ fun ω ↦ g ω * normalizedSurvival (k ω) (T - S : ℝ≥0))
    (f := fun ω ↦ g ω * (2 * k ω)) (fun ω ↦ (2 * ‖f‖) * |k ω|)
    (Eventually.of_forall fun T ↦ (mg.mul
      ((measurable_normalizedSurvival _).comp mk)).aestronglyMeasurable)
    (by
      filter_upwards [eventually_gt_atTop S] with T hT
      filter_upwards [ae_restrict_mem hA] with ω hw
      have hpos : 0 < k ω := (not_hitBy a S ω).1 hw S le_rfl
      obtain ⟨hl, hu⟩ := normalizedSurvival_bounds (k ω) hpos.le
        (NNReal.coe_pos.2 (tsub_pos_of_lt hT))
      rw [norm_mul, Real.norm_eq_abs (normalizedSurvival _ _), abs_of_nonneg hl,
        abs_of_nonneg hpos.le]
      calc
        _ ≤ ‖f‖ * (2 * k ω) := mul_le_mul (f.norm_coe_le_norm _) hu hl (norm_nonneg _)
        _ = _ := by ring)
    ((hk.abs.const_mul _).integrableOn)
    (by
      filter_upwards [ae_restrict_mem hA] with ω hw
      exact (normalizedSurvival_tendsto_shift (k ω)
        ((not_hitBy a S ω).1 hw S le_rfl).le S).const_mul (g ω))
  have h := (survivalNorm_ratio_tendsto S).mul hlim
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop S] with T hT
  have he : S + (T - S) = T := add_tsub_cancel_of_le hT.le
  have heq := weighted_survival_split W hW a S (tsub_pos_of_lt hT) f
  rw [he] at heq
  simp only [Function.comp_apply, heq, ← mul_div_assoc, integral_div]
  ring

private theorem weighted_survival_ratio_tendsto
    (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    {a : ℝ} (ha : 0 < a) (S : ℝ≥0)
    (f : ContinuousMap (Icc (0 : ℝ≥0) S) ℝ →ᵇ ℝ) :
    Tendsto (fun T : ℝ≥0 ↦
      (∫ ω in (hitBy a T)ᶜ, f (initialSegment S ω) * Real.exp (-(a + ω T)) ∂W) /
      (∫ ω in (hitBy a T)ᶜ, Real.exp (-(a + ω T)) ∂W))
      atTop (𝓝 (∫ ω in (hitBy a S)ᶜ, f (initialSegment S ω) * ((a + ω S) / a) ∂W)) := by
  have hh := (normalized_weighted_survival_tendsto W hW a S f).div
    (by simpa using normalizedSurvival_tendsto_shift a ha.le 0 : Tendsto
      (fun T : ℝ≥0 ↦ normalizedSurvival a T) atTop (𝓝 (2 * a)))
    (by positivity : (2 * a) ≠ 0)
  have hr : (∫ ω in (hitBy a S)ᶜ, f (initialSegment S ω) * (2 * (a + ω S)) ∂W) /
      (2 * a) = ∫ ω in (hitBy a S)ᶜ, f (initialSegment S ω) * ((a + ω S) / a) ∂W := by
    rw [← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω ↦ by ring
  rw [hr] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
  rw [killed_exp_integral W hW ha hT]
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private def gapToPath (x : ℝ) (w : Path) : Path :=
  ⟨fun t ↦ x + (t : ℝ) - w t, by fun_prop⟩

private theorem measurable_gapToPath (x : ℝ) : Measurable (gapToPath x) := by
  letI : PolishSpace Path := ⟨⟩
  exact continuousMap_measurable fun t ↦ measurable_const.sub (continuous_eval_const t).measurable

private theorem measurable_addDrift (c : ℝ) : Measurable (addDrift c) := by
  letI : PolishSpace Path := ⟨⟩
  exact continuousMap_measurable fun t ↦ (continuous_eval_const t).measurable.add measurable_const

private def gapSegment (x : ℝ) (S : ℝ≥0) :
    C(ContinuousMap (Icc (0 : ℝ≥0) S) ℝ, ContinuousMap (Icc (0 : ℝ≥0) S) ℝ) :=
  ⟨fun w ↦ ⟨fun t ↦ x + (t : ℝ≥0) - w t, by fun_prop⟩, by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (show Continuous (fun p : ContinuousMap (Icc (0 : ℝ≥0) S) ℝ ×
      Icc (0 : ℝ≥0) S ↦ x + (p.2 : ℝ≥0)) by fun_prop).sub continuous_eval⟩

private def restrictSegment {S T : ℝ≥0} (h : S ≤ T) (w : ContinuousMap (Icc 0 T) ℝ) :
    ContinuousMap (Icc (0 : ℝ≥0) S) ℝ :=
  w.comp ⟨fun t ↦ ⟨t.1, t.2.1, t.2.2.trans h⟩,
    continuous_subtype_val.subtype_mk _⟩

private theorem continuous_restrictSegment {S T : ℝ≥0} (h : S ≤ T) :
    Continuous (restrictSegment h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (show Continuous (fun q : ContinuousMap (Icc (0 : ℝ≥0) T) ℝ × Icc 0 T ↦
    q.1 q.2) from continuous_eval).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd |>.subtype_mk _))

private theorem barrier_preimage_gapToPath (x : ℝ) (T : ℝ≥0) :
    gapToPath x ⁻¹' belowBarrierUntil (x + 1) 1 T = (hitBy 1 T)ᶜ := by
  ext ω
  rw [not_hitBy]
  change (∀ t : ℝ≥0, t ≤ T → x + (t : ℝ) - ω t < x + 1 + 1 * (t : ℝ)) ↔ _
  simp only [one_mul]
  constructor <;> intro h t ht <;> specialize h t ht <;> linarith

private theorem measurableSet_barrier (r v : ℝ) (T : ℝ≥0) :
    MeasurableSet (belowBarrierUntil r v T) := by
  let a : Path → Path := fun ω ↦ ⟨fun t ↦ r + v * (t : ℝ) - ω t, by fun_prop⟩
  have ma : Measurable a := by
    letI : PolishSpace Path := ⟨⟩
    exact continuousMap_measurable fun t ↦ measurable_const.sub (continuous_eval_const t).measurable
  convert ma (isClosed_hit (K := Icc (0 : ℝ≥0) T) isCompact_Icc 0).measurableSet.compl using 1
  ext ω
  change _ ↔ a ω ∈ (hitBy 0 T)ᶜ
  rw [not_hitBy]
  simp [belowBarrierUntil, a, sub_pos]

private theorem weighted_drift_barrier_integral
    (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    (x : ℝ) {S T : ℝ≥0} (hST : S ≤ T) (hT : 0 < T)
    (f : ContinuousMap (Icc (0 : ℝ≥0) S) ℝ →ᵇ ℝ) :
    (∫ ω in belowBarrierUntil (x + 1) 1 T, f (initialSegment S ω)
        ∂(W.map (gapToPath x ∘ addDrift (-1)))) =
      Real.exp (1 - (T : ℝ) / 2) * ∫ ω in (hitBy 1 T)ᶜ,
        f (initialSegment S (gapToPath x ω)) * Real.exp (-(1 + ω T)) ∂W := by
  let A := belowBarrierUntil (x + 1) 1 T
  let fT := fun w : ContinuousMap (Icc (0 : ℝ≥0) T) ℝ ↦
    f (gapSegment x S (restrictSegment hST w))
  let B := (hit (univ : Set (Icc (0 : ℝ≥0) T)) 1)ᶜ
  let m := fun ω : Path ↦ driftWeight (-1) T (ω T)
  have hA : MeasurableSet A := measurableSet_barrier _ _ _
  have hB : MeasurableSet B := (isClosed_hit isCompact_univ 1).measurableSet.compl
  have hm : Measurable m :=
    (measurable_driftWeight (-1) T).comp (continuous_eval_const T).measurable
  have hmap : W.map (initialSegment T ∘ addDrift (-1)) =
      (W.withDensity m).map (initialSegment T) := drift_segment_density W hW (-1) hT
  have hpre : initialSegment T ⁻¹' B = (hitBy 1 T)ᶜ := by
    ext ω
    simp only [B, mem_preimage, mem_compl_iff, hitBy, hit, mem_setOf_eq, mem_univ, true_and]
    exact not_congr ⟨fun ⟨t, ht⟩ ↦ ⟨t, t.property, ht⟩,
      fun ⟨t, ht, hval⟩ ↦ ⟨⟨t, ht⟩, hval⟩⟩
  have hfte : ∀ ω : Path, fT (initialSegment T ω) = f (initialSegment S (gapToPath x ω)) :=
    fun _ ↦ rfl
  have mfT : Measurable fT :=
    f.continuous.measurable.comp ((gapSegment x S).continuous.comp
      (continuous_restrictSegment hST)).measurable
  have hnorm (ω : Path) :
      (m ω).toReal = Real.exp (1 - (T : ℝ) / 2) * Real.exp (-(1 + ω T)) := by
    change (ENNReal.ofReal (Real.exp ((-1) * ω T - (-1 : ℝ) ^ 2 * T / 2))).toReal = _
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = ∫ w in B, fT w ∂(W.map (initialSegment T ∘ addDrift (-1))) := by
      have mfS : Measurable (fun ω : Path ↦ f (initialSegment S ω)) :=
        f.continuous.measurable.comp (measurable_initialSegment S)
      change (∫ ω in A, f (initialSegment S ω) ∂(W.map (gapToPath x ∘ addDrift (-1)))) = _
      rw [setIntegral_map hA mfS.aestronglyMeasurable
        ((measurable_gapToPath x).comp (measurable_addDrift (-1))).aemeasurable,
        setIntegral_map hB mfT.aestronglyMeasurable
          ((measurable_initialSegment T).comp (measurable_addDrift (-1))).aemeasurable]
      have he : (gapToPath x ∘ addDrift (-1)) ⁻¹' A =
          (initialSegment T ∘ addDrift (-1)) ⁻¹' B := by
        change addDrift (-1) ⁻¹' (gapToPath x ⁻¹' A) =
          addDrift (-1) ⁻¹' (initialSegment T ⁻¹' B)
        rw [show A = belowBarrierUntil (x + 1) 1 T from rfl,
          barrier_preimage_gapToPath, hpre]
      rw [he] <;> rfl
    _ = ∫ ω in (hitBy 1 T)ᶜ, (m ω).toReal • fT (initialSegment T ω) ∂W := by
      rw [hmap, setIntegral_map hB mfT.aestronglyMeasurable
        (measurable_initialSegment T).aemeasurable, hpre,
        setIntegral_withDensity_eq_setIntegral_toReal_smul hm
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _
          (show MeasurableSet (hitBy 1 T)ᶜ from
            (isClosed_hit isCompact_Icc 1).measurableSet.compl)]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun ω ↦ by
        dsimp only
        rw [hnorm, hfte, smul_eq_mul]
        ring

private theorem drift_barrier_tendsto (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    (x : ℝ) (S : ℝ≥0) (f : ContinuousMap (Icc (0 : ℝ≥0) S) ℝ →ᵇ ℝ) :
    let P := W.map (gapToPath x ∘ addDrift (-1))
    Tendsto (fun T : ℝ≥0 ↦
      (∫ ω in belowBarrierUntil (x + 1) 1 T, f (initialSegment S ω) ∂P) /
      (P (belowBarrierUntil (x + 1) 1 T)).toReal) atTop
      (𝓝 (∫ ω in (hitBy 1 S)ᶜ, f (initialSegment S (gapToPath x ω)) * (1 + ω S) ∂W)) := by
  let P := W.map (gapToPath x ∘ addDrift (-1))
  let g := f.compContinuous (gapSegment x S)
  have h := weighted_survival_ratio_tendsto W hW (a := 1) (by norm_num) S g
  simp only [div_one] at h
  change Tendsto _ atTop (𝓝 (∫ ω in (hitBy 1 S)ᶜ, g (initialSegment S ω) * (1 + ω S) ∂W))
  apply h.congr'
  filter_upwards [eventually_gt_atTop S] with T hT
  let A := belowBarrierUntil (x + 1) 1 T
  have mA : MeasurableSet A := measurableSet_barrier _ _ _
  have ht0 : 0 < T := (bot_le : 0 ≤ S).trans_lt hT
  have hn := weighted_drift_barrier_integral W hW x hT.le ht0 f
  have hd := weighted_drift_barrier_integral W hW x hT.le ht0
    (1 : ContinuousMap (Icc (0 : ℝ≥0) S) ℝ →ᵇ ℝ)
  change (∫ ω in A, f (initialSegment S ω) ∂P) = _ at hn
  have hd' : (P A).toReal = Real.exp (1 - (T : ℝ) / 2) *
      ∫ ω in (hitBy 1 T)ᶜ, Real.exp (-(1 + ω T)) ∂W := by
    simpa only [P, integral_const, BoundedContinuousFunction.coe_one, Pi.one_apply,
      one_mul, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply MeasurableSet.univ,
      univ_inter] using hd
  change _ = (∫ ω in A, f (initialSegment S ω) ∂P) / (P A).toReal
  rw [hn, hd', mul_div_mul_left _ _ (Real.exp_ne_zero _)] <;> rfl

open Preorder

private abbrev Prefix (A : Type*) (n : ℕ) := Finset.Iic n → A

private def splitPrefix {A : Type*} (n : ℕ) (z : Prefix A (n + 1)) : Prefix A n × A :=
  (frestrictLe₂ (π := fun _ : ℕ ↦ A) n.le_succ z,
    z ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩)

private theorem splitPrefix_embedding {A : Type*} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] (n : ℕ) : MeasurableEmbedding (splitPrefix (A := A) n) := by
  apply Continuous.measurableEmbedding
  · exact (continuous_pi fun i ↦ continuous_apply
      (⟨i.1, Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.2).trans n.le_succ)⟩ :
        Finset.Iic (n + 1))).prodMk (continuous_apply _)
  · intro f g h
    funext i
    by_cases hi : i.1 ≤ n
    · exact congr_fun (congrArg Prod.fst h) ⟨i.1, Finset.mem_Iic.2 hi⟩
    · have he : i.1 = n + 1 := by
        have := Finset.mem_Iic.1 i.2
        omega
      have he' : i = ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩ := Subtype.ext he
      rw [he']
      exact congrArg Prod.snd h

set_option maxHeartbeats 1200000 in
private theorem prefix_extension {A : Type*} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] (p : ∀ n, Measure (Prefix A n))
    [∀ n, IsProbabilityMeasure (p n)]
    (hp : ∀ n, (p (n + 1)).map (frestrictLe₂ (π := fun _ : ℕ ↦ A) n.le_succ) = p n) :
    ∃ W : Measure (ℕ → A), IsProbabilityMeasure W ∧
      ∀ n, W.map (frestrictLe (π := fun _ : ℕ ↦ A) n) = p n := by
  let split n := (p (n + 1)).map (splitPrefix (A := A) n)
  letI (n : ℕ) : IsProbabilityMeasure (split n) :=
    Measure.isProbabilityMeasure_map (splitPrefix_embedding n).measurable.aemeasurable
  let κ n := (split n).condKernel
  letI (n : ℕ) : IsMarkovKernel (κ n) :=
    Measure.instIsMarkovKernelCondKernel _
  let m := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) ↦ A)
  let μ : Measure A := (p 0).map m
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map m.measurable.aemeasurable
  let W := Kernel.trajMeasure (X := fun _ ↦ A) μ κ
  have hμ : μ.map m.symm = p 0 := by
    calc
      _ = (p 0).map (m.symm ∘ m) := Measure.map_map m.symm.measurable m.measurable
      _ = _ := by rw [m.symm_comp_self, Measure.map_id]
  have hW : IsProbabilityMeasure W :=
    inferInstanceAs (IsProbabilityMeasure (Kernel.trajMeasure (X := fun _ ↦ A) μ κ))
  refine ⟨W, hW, fun n ↦ ?_⟩
  induction n with
  | zero =>
    change (Kernel.traj (X := fun _ ↦ A) κ 0 ∘ₘ (μ.map m.symm)).map
      (frestrictLe (π := fun _ : ℕ ↦ A) 0) = _
    rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp, hμ]
  | succ n ih =>
    have hsplit : (split n).fst = p n := by
      change ((p (n + 1)).map (splitPrefix (A := A) n)).map Prod.fst = _
      rw [Measure.map_map measurable_fst (splitPrefix_embedding n).measurable]
      exact hp n
    have hpart := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ A) (μ₀ := μ) (κ := κ) (a := n)
    change (W.map (frestrictLe (π := fun _ : ℕ ↦ A) n)) ⊗ₘ κ n =
      W.map (fun z ↦ (frestrictLe (π := fun _ : ℕ ↦ A) n z, z (n + 1))) at hpart
    have heq : (fun z : ℕ → A ↦ (frestrictLe n z, z (n + 1))) =
        splitPrefix (A := A) n ∘ frestrictLe (π := fun _ : ℕ ↦ A) (n + 1) := rfl
    rw [heq, ← Measure.map_map (splitPrefix_embedding n).measurable
      (measurable_frestrictLe _), ih, ← hsplit] at hpart
    change (split n).fst ⊗ₘ (split n).condKernel =
      (W.map (frestrictLe (π := fun _ : ℕ ↦ A) (n + 1))).map (splitPrefix (A := A) n) at hpart
    rw [(split n).disintegrate (split n).condKernel] at hpart
    exact (splitPrefix_embedding n).map_injective hpart.symm

private noncomputable def countableBrownianFamily (t : ℕ → ℝ≥0) (I : Finset ℕ) :
    Measure (I → ℝ) :=
  (projectiveFamily (I.image t)).map (fun z i ↦ z ⟨t i, Finset.mem_image_of_mem _ i.2⟩)

private instance (t : ℕ → ℝ≥0) (I : Finset ℕ) :
    IsProbabilityMeasure (countableBrownianFamily t I) :=
  Measure.isProbabilityMeasure_map
    (measurable_pi_lambda _ (fun _ ↦ measurable_pi_apply _)).aemeasurable

private theorem projective_countableBrownianFamily (t : ℕ → ℝ≥0) :
    IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) (countableBrownianFamily t) := by
  intro J I hIJ
  have h := isProjectiveMeasureFamily_projectiveFamily (J.image t) (I.image t)
    (Finset.image_subset_image hIJ)
  unfold countableBrownianFamily
  let F (K : Finset ℕ) : ((K.image t) → ℝ) → (K → ℝ) :=
    fun z i ↦ z ⟨t i, Finset.mem_image_of_mem _ i.2⟩
  have mF (K : Finset ℕ) : Measurable (F K) :=
    measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _
  change (projectiveFamily (I.image t)).map (F I) =
    ((projectiveFamily (J.image t)).map (F J)).map
      (Finset.restrict₂ (π := fun _ : ℕ ↦ ℝ) hIJ)
  rw [h, Measure.map_map (mF I) (Finset.measurable_restrict₂ _)]
  rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℕ ↦ ℝ) hIJ) (mF J)]
  rfl

private theorem exists_countableBrownian (t : ℕ → ℝ≥0) :
    ∃ W : Measure (ℕ → ℝ), IsProbabilityMeasure W ∧
      IsProjectiveLimit W (countableBrownianFamily t) := by
  have hp := projective_countableBrownianFamily t
  obtain ⟨W, hW, h⟩ := prefix_extension (fun n ↦ countableBrownianFamily t (Finset.Iic n))
    (fun n ↦ (hp _ _ (Finset.Iic_subset_Iic.2 n.le_succ)).symm)
  exact ⟨W, hW, (isProjectiveLimit_nat_iff hp W).2 h⟩

private theorem countableBrownian_increment {t : ℕ → ℝ≥0}
    {W : Measure (ℕ → ℝ)} (hW : IsProjectiveLimit W (countableBrownianFamily t))
    (i j : ℕ) :
    HasLaw (fun ω ↦ ω i - ω j) (gaussianReal 0 (nndist (t i : ℝ) (t j : ℝ))) W := by
  classical
  let I : Finset ℕ := {i, j}
  let F : (I → ℝ) → ℝ := fun z ↦ z ⟨i, by simp [I]⟩ - z ⟨j, by simp [I]⟩
  let G : ((I.image t) → ℝ) → (I → ℝ) :=
    fun z k ↦ z ⟨t k, Finset.mem_image_of_mem _ k.2⟩
  have mF : Measurable F := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have mG : Measurable G := measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _
  have mh : Measurable (fun ω : ℕ → ℝ ↦ ω i - ω j) :=
    (measurable_pi_apply i).sub (measurable_pi_apply j)
  refine ⟨mh.aemeasurable, ?_⟩
  change W.map (F ∘ I.restrict) = _
  rw [← Measure.map_map mF (Finset.measurable_restrict I), hW I]
  change ((projectiveFamily (I.image t)).map G).map F = _
  rw [Measure.map_map mF mG]
  exact (measurePreserving_eval_sub_eval_projectiveFamily (I.image t)
    ⟨t i, Finset.mem_image_of_mem _ (by simp [I])⟩
    ⟨t j, Finset.mem_image_of_mem _ (by simp [I])⟩).map_eq

private theorem countableBrownian_same_time {t : ℕ → ℝ≥0}
    {W : Measure (ℕ → ℝ)} (hW : IsProjectiveLimit W (countableBrownianFamily t))
    {i j : ℕ} (hij : t i = t j) : ∀ᵐ ω ∂W, ω i = ω j := by
  have h := countableBrownian_increment hW i j
  rw [hij, nndist_self, gaussianReal_zero_var] at h
  filter_upwards [h.ae_eq_of_dirac] with ω hω
  exact sub_eq_zero.mp hω

private noncomputable def fourthGaussianMoment : ℝ≥0∞ :=
  ∫⁻ z : ℝ, ‖z‖ₑ ^ (4 : ℕ) ∂gaussianReal 0 1

private theorem fourthGaussianMoment_ne_top : fourthGaussianMoment ≠ ∞ := by
  have h : eLpNorm id (4 : ℝ≥0∞) (gaussianReal 0 1) < ∞ := by
    exact_mod_cast (memLp_id_gaussianReal (μ := 0) (v := 1) 4).eLpNorm_lt_top
  have h' := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) h
  apply ne_of_lt
  simpa only [fourthGaussianMoment, ENNReal.toReal_ofNat,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast, id_eq] using h'

private theorem gaussian_fourth_integral (v : ℝ≥0) :
    (∫⁻ z : ℝ, ‖z‖ₑ ^ (4 : ℕ) ∂gaussianReal 0 v) =
      (v : ℝ≥0∞) ^ 2 * fourthGaussianMoment := by
  let c : ℝ := Real.sqrt v
  have hsq : c ^ 2 = (v : ℝ) := Real.sq_sqrt v.property
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hn : ‖c‖ₑ ^ (2 : ℕ) = (v : ℝ≥0∞) := by
    rw [Real.enorm_eq_ofReal hc, ← ENNReal.ofReal_pow hc, hsq, ENNReal.ofReal_coe_nnreal]
  have hm : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact Subtype.ext hsq
  rw [← hm, lintegral_map (by fun_prop) (by fun_prop)]
  change _ = (v : ℝ≥0∞) ^ 2 * ∫⁻ z : ℝ, ‖z‖ₑ ^ (4 : ℕ) ∂gaussianReal 0 1
  rw [← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro z
  rw [enorm_mul, mul_pow, ← hn]
  ring

private theorem gaussian_fourth_tail (v : ℝ≥0) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) (hε' : ε ≠ ∞) :
    gaussianReal 0 v {z : ℝ | ε ≤ ‖z‖ₑ} ≤
      ε⁻¹ ^ (4 : ℕ) * ((v : ℝ≥0∞) ^ 2 * fourthGaussianMoment) := by
  have h := mul_meas_ge_le_lintegral (μ := gaussianReal 0 v)
    (f := fun z : ℝ ↦ ‖z‖ₑ ^ (4 : ℕ)) (by fun_prop) (ε ^ (4 : ℕ))
  have hs : {z : ℝ | ε ^ (4 : ℕ) ≤ ‖z‖ₑ ^ (4 : ℕ)} =
      {z : ℝ | ε ≤ ‖z‖ₑ} := by
    ext z
    simp only [mem_setOf_eq]
    simpa only [ENNReal.rpow_natCast] using
      (ENNReal.rpow_le_rpow_iff (x := ε) (y := ‖z‖ₑ) (by norm_num : (0 : ℝ) < (4 : ℕ)))
  rw [hs, gaussian_fourth_integral] at h
  have hpow : ε ^ (4 : ℕ) ≠ 0 := pow_ne_zero _ hε
  have hpow' : ε ^ (4 : ℕ) ≠ ∞ := ENNReal.pow_ne_top hε'
  rw [← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl hpow) (Or.inl hpow')]
  simpa only [mul_comm] using h

private noncomputable def dyadicTime (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / 2 ^ n

private theorem dyadic_increment_var (n k : ℕ) :
    nndist (dyadicTime n (k + 1) : ℝ) (dyadicTime n k : ℝ) = (2⁻¹ : ℝ≥0) ^ n := by
  apply Subtype.ext
  change dist (dyadicTime n (k + 1) : ℝ) (dyadicTime n k : ℝ) = _
  simp only [Real.dist_eq, dyadicTime, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat, Nat.cast_succ, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one]
  rw [← sub_div, show (k : ℝ) + 1 - k = 1 by ring, abs_of_nonneg (by positivity)]
  simp [one_div, inv_pow]

private noncomputable def modulusBase : ℝ≥0 := 9 / 10

private theorem dyadic_modulus {W : Measure (ℕ → ℝ)}
    (hW : IsProjectiveLimit W (countableBrownianFamily
      (fun i ↦ dyadicTime (Nat.unpair i).1 (Nat.unpair i).2))) (m : ℕ) :
    ∀ᵐ ω ∂W, ∀ᶠ n : ℕ in atTop, ∀ k < m * 2 ^ n,
      ‖ω (Nat.pair n (k + 1)) - ω (Nat.pair n k)‖ₑ ≤ (modulusBase : ℝ≥0∞) ^ n := by
  let bad (n k : ℕ) : Set (ℕ → ℝ) := {ω |
    (modulusBase : ℝ≥0∞) ^ n ≤ ‖ω (Nat.pair n (k + 1)) - ω (Nat.pair n k)‖ₑ}
  let U n := ⋃ k ∈ Finset.range (m * 2 ^ n), bad n k
  have hbad (n k : ℕ) : W (bad n k) ≤
      fourthGaussianMoment * ((modulusBase : ℝ≥0∞)⁻¹ ^ 4 * (2 : ℝ≥0∞)⁻¹ ^ 2) ^ n := by
    let X : (ℕ → ℝ) → ℝ := fun ω ↦ ω (Nat.pair n (k + 1)) - ω (Nat.pair n k)
    have mX : Measurable X := (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hX := countableBrownian_increment hW (Nat.pair n (k + 1)) (Nat.pair n k)
    have hm : W.map X = gaussianReal 0 ((2⁻¹ : ℝ≥0) ^ n) := by
      simpa only [X, Nat.unpair_pair, dyadic_increment_var] using hX.map_eq
    have E : MeasurableSet {z : ℝ | (modulusBase : ℝ≥0∞) ^ n ≤ ‖z‖ₑ} := by
      exact measurableSet_le measurable_const (by fun_prop)
    have h := gaussian_fourth_tail ((2⁻¹ : ℝ≥0) ^ n)
      (ε := (modulusBase : ℝ≥0∞) ^ n)
      (pow_ne_zero _ (by norm_num [modulusBase])) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    rw [← hm, Measure.map_apply mX E] at h
    change W (bad n k) ≤ _ at h
    have he : (((2⁻¹ : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ ^ n := by
      rw [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num)]
      rfl
    rw [he, ENNReal.inv_pow, ← pow_mul, (Nat.mul_comm n 4), pow_mul,
      ← pow_mul ((2 : ℝ≥0∞)⁻¹), (Nat.mul_comm n 2), pow_mul] at h
    rw [mul_pow]
    convert h using 1 <;> ring
  have hn : (∑' n, W (U n)) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∑' n : ℕ, (m : ℝ≥0∞) * fourthGaussianMoment *
          (2 * ((modulusBase : ℝ≥0∞)⁻¹ ^ 4 * (2 : ℝ≥0∞)⁻¹ ^ 2)) ^ n := by
        apply ENNReal.tsum_le_tsum
        intro n
        refine (measure_biUnion_finset_le _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ hbad n k).trans_eq ?_)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat, mul_pow]
        ring
      _ < ∞ := by
        rw [ENNReal.tsum_mul_left]
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (by simp) fourthGaussianMoment_ne_top.lt_top)
          (tsum_geometric_lt_top.mpr (by
            have he : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := rfl
            have hm₀ : modulusBase ≠ 0 := div_ne_zero (by norm_num) (by norm_num)
            rw [he, ← ENNReal.coe_inv hm₀, ← ENNReal.coe_inv (two_ne_zero : (2 : ℝ≥0) ≠ 0),
              ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
              ← ENNReal.coe_one, ENNReal.coe_lt_coe]
            change (2 : ℝ≥0) * (modulusBase⁻¹ ^ 4 * (2 : ℝ≥0)⁻¹ ^ 2) < 1
            rw [← NNReal.coe_lt_coe]
            norm_num [modulusBase]))
  filter_upwards [ae_eventually_notMem hn] with ω hω
  filter_upwards [hω] with n hn k hk
  exact le_of_lt (lt_of_not_ge fun h ↦ hn (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, h⟩))



private noncomputable def linearPiece (z : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (1 - (x - k)) * z k + (x - k) * z (k + 1)

private noncomputable def linearInterpolate (z : ℕ → ℝ) (t : ℝ≥0) : ℝ :=
  linearPiece z ⌊(t : ℝ)⌋₊ t

private theorem linearInterpolate_eq {z : ℕ → ℝ} {t : ℝ≥0} {k : ℕ}
    (hl : (k : ℝ) ≤ t) (hu : (t : ℝ) ≤ k + 1) :
    linearInterpolate z t = linearPiece z k t := by
  obtain h | h := hu.lt_or_eq
  · unfold linearInterpolate
    exact congrArg (fun j : ℕ ↦ linearPiece z j t) ((Nat.floor_eq_iff t.property).2 ⟨hl, h⟩)
  · have hf : ⌊(t : ℝ)⌋₊ = k + 1 := by
      rw [h, ← Nat.cast_succ, Nat.floor_natCast]
    rw [linearInterpolate, hf, linearPiece, linearPiece, h, Nat.cast_succ]
    ring

private theorem continuous_linearInterpolate (z : ℕ → ℝ) :
    Continuous (linearInterpolate z) := by
  let A (k : ℕ) := Icc (k : ℝ≥0) (k + 1)
  have hloc : LocallyFinite A := by
    intro t
    obtain ⟨m, hm⟩ := exists_nat_gt (t : ℝ)
    refine ⟨Iio (m : ℝ≥0), Iio_mem_nhds hm, (finite_le_nat m).subset ?_⟩
    intro k hk
    obtain ⟨u, ⟨hul, _⟩, hu⟩ := hk
    exact Nat.cast_le.mp (hul.trans hu.le)
  have hcover : ⋃ k, A k = univ := by
    apply eq_univ_of_forall
    intro t
    refine mem_iUnion.mpr ⟨⌊(t : ℝ)⌋₊, ?_⟩
    exact ⟨Nat.floor_le t.property, (Nat.lt_floor_add_one (t : ℝ)).le⟩
  refine hloc.continuous hcover (fun _ ↦ isClosed_Icc) (fun k ↦ ?_)
  have hc : Continuous (fun t : ℝ≥0 ↦ linearPiece z k t) := by
    unfold linearPiece
    fun_prop
  exact hc.continuousOn.congr fun y hy ↦ linearInterpolate_eq hy.1 hy.2

private noncomputable def dyadicInterpolate (z : ℕ → ℝ) (n : ℕ) (t : ℝ≥0) : ℝ :=
  linearInterpolate z (2 ^ n * t)

private theorem continuous_dyadicInterpolate (z : ℕ → ℝ) (n : ℕ) :
    Continuous (dyadicInterpolate z n) :=
  (continuous_linearInterpolate z).comp (continuous_const.mul continuous_id)

private theorem dyadicInterpolate_at_grid (z : ℕ → ℝ) (n k : ℕ) :
    dyadicInterpolate z n ((k : ℝ≥0) / 2 ^ n) = z k := by
  unfold dyadicInterpolate
  rw [mul_div_cancel₀, linearInterpolate_eq (k := k) (by simp) (by simp)]
  · simp [linearPiece]
  · positivity

private theorem linearInterpolate_refine (z w : ℕ → ℝ)
    (hrefine : ∀ k, w (2 * k) = z k) {t : ℝ≥0} {k : ℕ}
    (hl : (k : ℝ) ≤ t) (hu : (t : ℝ) ≤ k + 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd₁ : |w (2 * k + 1) - w (2 * k)| ≤ δ)
    (hd₂ : |w (2 * (k + 1)) - w (2 * k + 1)| ≤ δ) :
    |linearInterpolate w (2 * t) - linearInterpolate z t| ≤ δ := by
  have hsum : |(w (2 * k + 1) - w (2 * k)) +
      (w (2 * k + 1) - w (2 * (k + 1)))| ≤ 2 * δ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (w (2 * k + 1)) (w (2 * (k + 1)))]
    linarith
  have hc : ∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 →
      |a * ((w (2 * k + 1) - w (2 * k)) +
        (w (2 * k + 1) - w (2 * (k + 1))))| ≤ δ := by
    intro a ha₀ ha
    rw [abs_mul, abs_of_nonneg ha₀]
    calc
      _ ≤ (1 / 2) * (2 * δ) := mul_le_mul ha hsum (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  rw [linearInterpolate_eq hl hu]
  by_cases hm : (t : ℝ) ≤ k + 1 / 2
  · rw [linearInterpolate_eq (k := 2 * k) (by push_cast; linarith)
      (by push_cast; linarith)]
    convert hc ((t : ℝ) - k) (by linarith) (by linarith) using 2
    simp only [linearPiece, Nat.cast_mul, Nat.cast_ofNat, NNReal.coe_mul, NNReal.coe_ofNat,
      hrefine]
    ring
  · rw [linearInterpolate_eq (k := 2 * k + 1) (by push_cast; linarith)
      (by push_cast; linarith)]
    convert hc ((k : ℝ) + 1 - t) (by linarith) (by linarith) using 2
    simp only [linearPiece, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      NNReal.coe_mul, NNReal.coe_ofNat, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hrefine]
    ring

private theorem continuous_limit_of_geometric_steps
    (f : ℕ → ℝ≥0 → ℝ) (hf : ∀ n, Continuous (f n)) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq : q < 1)
    (h : ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ≥0, t < m →
      dist (f n t) (f (n + 1) t) ≤ q ^ n) :
    ∃ w : Path, ∀ t, Tendsto (fun n ↦ f n t) atTop (𝓝 (w t)) := by
  let F := fun t : ℝ≥0 ↦ limUnder atTop (fun n ↦ f n t)
  have summ (N : ℕ) : Summable (fun n : ℕ ↦ q ^ (n + N)) :=
    (summable_geometric_of_lt_one hq₀ hq).comp_injective (add_left_injective N)
  have conv (t : ℝ≥0) : Tendsto (fun n ↦ f n t) atTop (𝓝 (F t)) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (t : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h m)
    have hs : CauchySeq (fun n : ℕ ↦ f (n + N) t) := by
      refine cauchySeq_of_dist_le_of_summable _ (fun n ↦ ?_) (summ N)
      simpa only [Nat.succ_eq_add_one, Nat.add_right_comm] using hN (n + N) (by omega) t hm
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hs
    exact tendsto_nhds_limUnder ⟨a, (tendsto_add_atTop_iff_nat N).1 ha⟩
  have hcont (m : ℕ) : ContinuousOn F (Iio (m : ℝ≥0)) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h m)
    have hu : TendstoUniformlyOn (fun n : ℕ ↦ f (n + N)) F atTop (Iio (m : ℝ≥0)) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hl : Tendsto (fun n : ℕ ↦ q ^ (n + N) * (1 - q)⁻¹) atTop (𝓝 0) := by
        have hq' := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq
        simpa using (hq'.comp (tendsto_add_atTop_nat N)).mul_const (1 - q)⁻¹
      filter_upwards [hl.eventually_lt_const hε] with n hn t ht
      have hd := dist_le_tsum_of_dist_le_of_tendsto
        (f := fun j : ℕ ↦ f (j + N) t) (fun j ↦ q ^ (j + N))
        (fun j ↦ by
          simpa only [Nat.succ_eq_add_one, Nat.add_right_comm] using hN (j + N) (by omega) t ht)
        (summ N) ((tendsto_add_atTop_iff_nat N).2 (conv t)) n
      have hsum : (∑' j : ℕ, q ^ (n + j + N)) = q ^ (n + N) * (1 - q)⁻¹ := by
        calc
          _ = ∑' j : ℕ, q ^ (n + N) * q ^ j :=
            tsum_congr fun j ↦ by rw [Nat.add_right_comm n j N, pow_add]
          _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq]
      rw [hsum] at hd
      exact (by simpa only [dist_comm] using hd.trans_lt hn)
    exact hu.continuousOn (Eventually.of_forall fun n ↦ (hf (n + N)).continuousOn).frequently
  have cF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨m, hm⟩ := exists_nat_gt (t : ℝ)
    exact (hcont m t hm).continuousAt (Iio_mem_nhds hm)
  exact ⟨⟨F, cF⟩, conv⟩


private noncomputable def gridTime (i : ℕ) : ℝ≥0 :=
  dyadicTime (Nat.unpair i).1 (Nat.unpair i).2

private theorem gridTime_pair (n k : ℕ) : gridTime (Nat.pair n k) = dyadicTime n k := by
  simp [gridTime]

private theorem dyadicTime_refine (n k m : ℕ) :
    dyadicTime (n + m) (k * 2 ^ m) = dyadicTime n k := by
  simp only [dyadicTime, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  have hn : (2 : ℝ≥0) ^ n ≠ 0 := by positivity
  have hm : (2 : ℝ≥0) ^ m ≠ 0 := by positivity
  field_simp

private noncomputable def gridIndex (n : ℕ) (t : ℝ≥0) : ℕ :=
  Nat.pair n ⌊((2 ^ n * t : ℝ≥0) : ℝ)⌋₊

private theorem dist_gridIndex (n : ℕ) (t : ℝ≥0) :
    dist (gridTime (gridIndex n t) : ℝ) t ≤ (2⁻¹ : ℝ) ^ n := by
  let u : ℝ := (2 : ℝ) ^ n * (t : ℝ)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpow : 0 < (2 : ℝ) ^ n := by positivity
  have hl := Nat.floor_le hu
  have hh := (Nat.lt_floor_add_one u).le
  change dist (gridTime (Nat.pair n ⌊((2 ^ n * t : ℝ≥0) : ℝ)⌋₊) : ℝ) t ≤ _
  rw [gridTime_pair]
  simp only [dyadicTime, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_ofNat]
  change dist ((⌊u⌋₊ : ℝ) / 2 ^ n) t ≤ _
  have hle : (⌊u⌋₊ : ℝ) / 2 ^ n ≤ t := (div_le_iff₀ hpow).2 (by simpa [u, mul_comm] using hl)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, inv_pow]
  rw [← mul_one ((2 : ℝ) ^ n)⁻¹]
  apply (le_inv_mul_iff₀ hpow).2
  calc
    (2 : ℝ) ^ n * ((t : ℝ) - (⌊u⌋₊ : ℝ) / 2 ^ n) = u - (⌊u⌋₊ : ℝ) := by
      dsimp [u]
      field_simp
    _ ≤ 1 := by linarith

private theorem tendsto_gridIndex (t : ℝ≥0) :
    Tendsto (fun n ↦ gridTime (gridIndex n t)) atTop (𝓝 t) := by
  apply (Metric.tendsto_atTop.2 ?_)
  intro ε hε
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2⁻¹ : ℝ)) (by norm_num : (2⁻¹ : ℝ) < 1)
  exact eventually_atTop.1 ((h.eventually_lt_const hε).mono fun n hn ↦
    (dist_gridIndex n t).trans_lt hn)

private noncomputable def gridEval (w : Path) (i : ℕ) : ℝ := w (gridTime i)

private theorem gridEval_embedding : MeasurableEmbedding gridEval := by
  letI : PolishSpace Path := ⟨⟩
  apply Continuous.measurableEmbedding
  · exact continuous_pi fun i ↦ continuous_eval_const (gridTime i)
  · intro f g h
    ext t
    refine tendsto_nhds_unique (f.continuous.continuousAt.tendsto.comp (tendsto_gridIndex t)) ?_
    exact (g.continuous.continuousAt.tendsto.comp (tendsto_gridIndex t)).congr fun n ↦
      (congr_fun h (gridIndex n t)).symm

private theorem grid_interpolation_steps (z : ℕ → ℝ)
    (hr : ∀ n k m : ℕ, z (Nat.pair (n + m) (k * 2 ^ m)) = z (Nat.pair n k))
    (m : ℕ) (hm : ∀ᶠ n : ℕ in atTop, ∀ k < m * 2 ^ n,
      ‖z (Nat.pair n (k + 1)) - z (Nat.pair n k)‖ₑ ≤ (modulusBase : ℝ≥0∞) ^ n) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ≥0, t < m →
      dist (dyadicInterpolate (fun k ↦ z (Nat.pair n k)) n t)
        (dyadicInterpolate (fun k ↦ z (Nat.pair (n + 1) k)) (n + 1) t) ≤
        (modulusBase : ℝ) ^ n := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ k < m * 2 ^ (n + 1),
      ‖z (Nat.pair (n + 1) (k + 1)) - z (Nat.pair (n + 1) k)‖ₑ ≤
        (modulusBase : ℝ≥0∞) ^ (n + 1) :=
    (tendsto_add_atTop_nat 1).eventually hm
  filter_upwards [hh] with n hn t ht
  let u : ℝ≥0 := 2 ^ n * t
  let k := ⌊(u : ℝ)⌋₊
  have hl : (k : ℝ) ≤ (u : ℝ) := Nat.floor_le u.property
  have hu : (u : ℝ) ≤ k + 1 := (Nat.lt_floor_add_one _).le
  have hlt : (u : ℝ) < (((m * 2 ^ n : ℕ) : ℝ)) := by
    have hp : 0 < (2 : ℝ) ^ n := by positivity
    push_cast
    simpa [u, mul_comm] using mul_lt_mul_of_pos_left (show (t : ℝ) < (m : ℝ) from ht) hp
  have hk : k < m * 2 ^ n := by exact_mod_cast hl.trans_lt hlt
  have hk₁ : 2 * k < m * 2 ^ (n + 1) := by rw [pow_succ, ← mul_assoc]; omega
  have hk₂ : 2 * k + 1 < m * 2 ^ (n + 1) := by rw [pow_succ, ← mul_assoc]; omega
  have hbound (j : ℕ) (hj : j < m * 2 ^ (n + 1)) :
      |z (Nat.pair (n + 1) (j + 1)) - z (Nat.pair (n + 1) j)| ≤
        (modulusBase : ℝ) ^ (n + 1) := by
    have h := hn j hj
    change ((‖_‖₊ : ℝ≥0) : ℝ≥0∞) ≤ _ at h
    rw [← ENNReal.coe_pow, ENNReal.coe_le_coe] at h
    have hh := NNReal.coe_le_coe.mpr h
    simpa only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_pow] using hh
  have hstep := linearInterpolate_refine
    (fun k ↦ z (Nat.pair n k)) (fun k ↦ z (Nat.pair (n + 1) k))
    (fun j ↦ by simpa [Nat.mul_comm] using hr n j 1) hl hu (by positivity)
    (hbound (2 * k) hk₁)
    (by simpa only [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] using hbound (2 * k + 1) hk₂)
  rw [dist_comm, Real.dist_eq]
  change |linearInterpolate _ (2 ^ (n + 1) * t) - linearInterpolate _ u| ≤ _
  rw [show (2 : ℝ≥0) ^ (n + 1) * t = 2 * u by rw [pow_succ]; dsimp [u]; ring]
  exact hstep.trans (by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num [modulusBase]))

private theorem exists_gridPath {W : Measure (ℕ → ℝ)}
    (hW : IsProjectiveLimit W (countableBrownianFamily gridTime)) :
    ∀ᵐ z ∂W, ∃ w : Path, gridEval w = z := by
  have hrefine : ∀ᵐ z ∂W, ∀ n k m : ℕ,
      z (Nat.pair (n + m) (k * 2 ^ m)) = z (Nat.pair n k) := by
    simp only [ae_all_iff]
    intro n k m
    apply countableBrownian_same_time hW
    simp only [gridTime_pair, dyadicTime_refine]
  have hmod : ∀ᵐ z ∂W, ∀ m, ∀ᶠ n : ℕ in atTop, ∀ k < m * 2 ^ n,
      ‖z (Nat.pair n (k + 1)) - z (Nat.pair n k)‖ₑ ≤ (modulusBase : ℝ≥0∞) ^ n :=
    ae_all_iff.2 fun m ↦ dyadic_modulus hW m
  filter_upwards [hrefine, hmod] with z hr hm
  let f (n : ℕ) := dyadicInterpolate (fun k ↦ z (Nat.pair n k)) n
  obtain ⟨w, hw⟩ := continuous_limit_of_geometric_steps f
    (fun n ↦ continuous_dyadicInterpolate _ n) (q := (modulusBase : ℝ))
    (by positivity) (by norm_num [modulusBase]) (fun m ↦ grid_interpolation_steps z hr m (hm m))
  refine ⟨w, funext fun i ↦ ?_⟩
  obtain ⟨n, k, rfl⟩ : ∃ n k : ℕ, Nat.pair n k = i :=
    ⟨(Nat.unpair i).1, (Nat.unpair i).2, Nat.pair_unpair i⟩
  have h := (tendsto_add_atTop_iff_nat n).2 (hw (dyadicTime n k))
  have he (m : ℕ) : f (m + n) (dyadicTime n k) = z (Nat.pair n k) := by
    rw [Nat.add_comm m n, ← dyadicTime_refine n k m]
    exact (dyadicInterpolate_at_grid _ _ _).trans (hr n k m)
  simpa only [gridEval, gridTime_pair] using tendsto_nhds_unique h
    (tendsto_const_nhds.congr (fun m ↦ (he m).symm))

private theorem measurableGridPath : ∃ F : (ℕ → ℝ) → Path, Measurable F ∧
    F ∘ gridEval = id := by
  letI : PolishSpace Path := ⟨⟩
  exact gridEval_embedding.exists_measurable_extend (g := id) measurable_id (fun _ ↦ inferInstance)

private theorem countableBrownian_finite {β : Type*} [Fintype β] {t : ℕ → ℝ≥0}
    {W : Measure (ℕ → ℝ)} (hW : IsProjectiveLimit W (countableBrownianFamily t))
    (j : β → ℕ) (I : Finset ℝ≥0) (v : β → I) (hv : ∀ b, t (j b) = (v b : ℝ≥0)) :
    W.map (fun z b ↦ z (j b)) = (projectiveFamily I).map (fun z b ↦ z (v b)) := by
  classical
  let J : Finset ℕ := Finset.univ.image j
  have hj (b : β) : j b ∈ J := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hs : J.image t ⊆ I := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hk
    exact hv b ▸ (v b).2
  let H : (J → ℝ) → (β → ℝ) := fun z b ↦ z ⟨j b, hj b⟩
  let K : ((J.image t) → ℝ) → (J → ℝ) := fun z k ↦
    z ⟨t k, Finset.mem_image_of_mem _ k.2⟩
  have mH : Measurable H := measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _
  have mK : Measurable K := measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _
  change W.map (H ∘ J.restrict) = _
  rw [← Measure.map_map mH (Finset.measurable_restrict J), hW J]
  change ((projectiveFamily (J.image t)).map K).map H = _
  rw [Measure.map_map mH mK, isProjectiveMeasureFamily_projectiveFamily I (J.image t) hs,
    Measure.map_map (mH.comp mK) (Finset.measurable_restrict₂ _)]
  congr 1
  ext z b
  exact congrArg z (Subtype.ext (hv b))

private theorem countableBrownian_reindex {t : ℕ → ℝ≥0} {W : Measure (ℕ → ℝ)}
    (hW : IsProjectiveLimit W (countableBrownianFamily t)) (j : ℕ → ℕ) :
    IsProjectiveLimit (W.map (fun z n ↦ z (j n))) (countableBrownianFamily (t ∘ j)) := by
  intro I
  have hm : Measurable (fun (z : ℕ → ℝ) (n : ℕ) ↦ z (j n)) :=
    measurable_pi_lambda _ fun n ↦ measurable_pi_apply (j n)
  rw [Measure.map_map (Finset.measurable_restrict I) hm]
  exact countableBrownian_finite hW (fun i : I ↦ j i) (I.image (t ∘ j))
    (fun i ↦ ⟨t (j i), Finset.mem_image_of_mem _ i.2⟩) (fun _ ↦ rfl)

private theorem gaussian_geometric_tail {v : ℝ≥0} (n : ℕ) (hv : v ≤ (2⁻¹ : ℝ≥0) ^ n) :
    gaussianReal 0 v {z : ℝ | (modulusBase : ℝ≥0∞) ^ n ≤ ‖z‖ₑ} ≤
      fourthGaussianMoment * ((modulusBase : ℝ≥0∞)⁻¹ ^ 4 * (2 : ℝ≥0∞)⁻¹ ^ 2) ^ n := by
  have h := gaussian_fourth_tail v (ε := (modulusBase : ℝ≥0∞) ^ n)
    (pow_ne_zero _ (by norm_num [modulusBase])) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have he : (((2⁻¹ : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ ^ n := by
    rw [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num)]
    rfl
  have hve : (v : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    rw [← he, ENNReal.coe_le_coe]
    exact hv
  refine h.trans ?_
  calc
    _ ≤ ((modulusBase : ℝ≥0∞) ^ n)⁻¹ ^ 4 *
        (((2 : ℝ≥0∞)⁻¹ ^ n) ^ 2 * fourthGaussianMoment) := by gcongr
    _ = _ := by
      rw [mul_pow, ENNReal.inv_pow, ← pow_mul, (Nat.mul_comm n 4), pow_mul,
        ← pow_mul ((2 : ℝ≥0∞)⁻¹), (Nat.mul_comm n 2), pow_mul]
      ring

private theorem grid_approx_ae_tendsto {t : ℕ → ℝ≥0} {W : Measure (ℕ → ℝ)}
    (hW : IsProjectiveLimit W (countableBrownianFamily t)) (j : ℕ → ℕ)
    (hj : ∀ n, t (j n) = gridTime n) (i : ℕ) :
    ∀ᵐ z ∂W, Tendsto (fun n ↦ z (j (gridIndex n (t i)))) atTop (𝓝 (z i)) := by
  let X (n : ℕ) (z : ℕ → ℝ) : ℝ := z (j (gridIndex n (t i))) - z i
  have mX (n : ℕ) : Measurable (X n) := (measurable_pi_apply _).sub (measurable_pi_apply _)
  let E (n : ℕ) : Set ℝ := {z | (modulusBase : ℝ≥0∞) ^ n ≤ ‖z‖ₑ}
  let U (n : ℕ) := X n ⁻¹' E n
  have hU (n : ℕ) : W (U n) ≤
      fourthGaussianMoment * ((modulusBase : ℝ≥0∞)⁻¹ ^ 4 * (2 : ℝ≥0∞)⁻¹ ^ 2) ^ n := by
    have h := countableBrownian_increment hW (j (gridIndex n (t i))) i
    have hv : nndist (t (j (gridIndex n (t i))) : ℝ) (t i : ℝ) ≤ (2⁻¹ : ℝ≥0) ^ n := by
      rw [hj, ← NNReal.coe_le_coe]
      simpa only [coe_nndist, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat] using dist_gridIndex n (t i)
    have hm : MeasurableSet (E n) := measurableSet_le measurable_const (by fun_prop)
    rw [← Measure.map_apply (mX n) hm, h.map_eq]
    exact gaussian_geometric_tail n hv
  have hs : (∑' n, W (U n)) ≠ ∞ := by
    apply ne_of_lt
    apply (ENNReal.tsum_le_tsum hU).trans_lt
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top fourthGaussianMoment_ne_top.lt_top (tsum_geometric_lt_top.mpr ?_)
    have hm₀ : modulusBase ≠ 0 := div_ne_zero (by norm_num) (by norm_num)
    rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_inv hm₀,
      ← ENNReal.coe_inv (two_ne_zero : (2 : ℝ≥0) ≠ 0), ← ENNReal.coe_pow, ← ENNReal.coe_pow,
      ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    norm_num [modulusBase]
  filter_upwards [ae_eventually_notMem hs] with z hz
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (modulusBase : ℝ)) (by norm_num [modulusBase] : (modulusBase : ℝ) < 1)
  apply eventually_atTop.1
  filter_upwards [hz, hpow.eventually_lt_const hε] with n hn hεn
  have hh : ‖X n z‖ₑ < (modulusBase : ℝ≥0∞) ^ n := lt_of_not_ge hn
  change ((‖X n z‖₊ : ℝ≥0) : ℝ≥0∞) < _ at hh
  rw [← ENNReal.coe_pow, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hh
  simpa only [Real.dist_eq, X] using (show |X n z| < ε from
    (by simpa only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_pow] using hh :
      |X n z| < (modulusBase : ℝ) ^ n).trans hεn)

private theorem exists_wiener :
    ∃ W : Measure Path, IsProbabilityMeasure W ∧
      IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W := by
  classical
  obtain ⟨D, hDprob, hD⟩ := exists_countableBrownian gridTime
  letI : IsProbabilityMeasure D := hDprob
  obtain ⟨F, mF, hF⟩ := measurableGridPath
  refine ⟨D.map F, Measure.isProbabilityMeasure_map mF.aemeasurable, ⟨fun I ↦ ?_⟩⟩
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let s (n : ℕ) : ℝ≥0 := if h : n < Fintype.card I then (e.symm ⟨n, h⟩ : I).1 else 0
  let t (n : ℕ) : ℝ≥0 := if n % 2 = 0 then gridTime (n / 2) else s (n / 2)
  let j (n : ℕ) := n * 2
  let k (u : I) := (e u : ℕ) * 2 + 1
  have hj (n : ℕ) : t (j n) = gridTime n := by simp [t, j]
  have hk (u : I) : t (k u) = (u : ℝ≥0) := by
    have hm : ((e u : ℕ) * 2 + 1) % 2 = 1 := by omega
    have hd : ((e u : ℕ) * 2 + 1) / 2 = (e u : ℕ) := by omega
    simp only [t, k, hm, hd, one_ne_zero, if_false, s, (e u).isLt, dite_true]
    exact congrArg Subtype.val (e.symm_apply_apply u)
  obtain ⟨V, hVprob, hV⟩ := exists_countableBrownian t
  let R (z : ℕ → ℝ) : ℕ → ℝ := fun n ↦ z (j n)
  have mR : Measurable R := measurable_pi_lambda _ fun n ↦ measurable_pi_apply (j n)
  have hVR : V.map R = D := by
    have he : t ∘ j = gridTime := funext hj
    have h := countableBrownian_reindex hV j
    rw [he] at h
    exact h.unique hD
  have hgrid : ∀ᵐ z ∂V, gridEval (F (R z)) = R z := by
    have h := exists_gridPath hD
    have hh : ∀ᵐ z ∂D, gridEval (F z) = z := by
      filter_upwards [h] with z hz
      obtain ⟨w, rfl⟩ := hz
      exact congrArg gridEval (congr_fun hF w)
    have mE : MeasurableSet {z | gridEval (F z) = z} :=
      measurableSet_eq_fun (gridEval_embedding.measurable.comp mF) measurable_id
    rw [← hVR] at hh
    exact (ae_map_iff mR.aemeasurable mE).1 hh
  let E (w : Path) : I → ℝ := fun u ↦ w u
  have mE : Measurable E := measurable_pi_lambda _ fun u ↦ (continuous_eval_const (u : ℝ≥0)).measurable
  refine ⟨mE.aemeasurable, ?_⟩
  change (D.map F).map E = _
  rw [← hVR, Measure.map_map mF mR, Measure.map_map mE (mF.comp mR)]
  have hcoord : E ∘ F ∘ R =ᵐ[V] (fun z u ↦ z (k u)) := by
    have hconv : ∀ᵐ z ∂V, ∀ u : I,
        Tendsto (fun n ↦ z (j (gridIndex n (t (k u))))) atTop (𝓝 (z (k u))) :=
      ae_all_iff.2 fun u ↦ grid_approx_ae_tendsto hV j hj (k u)
    filter_upwards [hgrid, hconv] with z hz hconv
    funext u
    have h := (F (R z)).continuous.continuousAt.tendsto.comp (tendsto_gridIndex (t (k u)))
    have hu := hconv u
    rw [hk u] at h hu
    change (F (R z)) u = _
    exact tendsto_nhds_unique h (hu.congr fun n ↦ (congr_fun hz _).symm)
  rw [Measure.map_congr hcoord]
  simpa using countableBrownian_finite hV k I id hk

private noncomputable def pathClamp (S : ℝ≥0) (ω : Path) : Path :=
  ⟨fun t ↦ ω (min t S), ω.continuous.comp (continuous_id.min continuous_const)⟩

private theorem continuous_pathClamp (S : ℝ≥0) : Continuous (pathClamp S) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (show Continuous (fun p : Path × ℝ≥0 ↦ p.1 p.2) from continuous_eval).comp
    (continuous_fst.prodMk (continuous_snd.min continuous_const))

private theorem pathClamp_comp {S T : ℝ≥0} (h : S ≤ T) :
    pathClamp S ∘ pathClamp T = pathClamp S := by
  funext ω
  ext t
  change ω (min (min t S) T) = ω (min t S)
  rw [min_assoc, min_eq_left h]

private def extendSegment (S : ℝ≥0) (w : ContinuousMap (Icc (0 : ℝ≥0) S) ℝ) : Path :=
  w.comp ⟨fun t ↦ ⟨min t S, bot_le, min_le_right _ _⟩,
    (continuous_id.min continuous_const).subtype_mk _⟩

private theorem continuous_extendSegment (S : ℝ≥0) : Continuous (extendSegment S) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (show Continuous (fun p : ContinuousMap (Icc (0 : ℝ≥0) S) ℝ × Icc 0 S ↦
    p.1 p.2) from continuous_eval).comp
    (continuous_fst.prodMk ((continuous_snd.min continuous_const).subtype_mk _))

private noncomputable def gapLaw (W : Measure Path) (S : ℝ≥0) : Measure Path :=
  (W.restrict (hitBy 1 S)ᶜ).withDensity (fun ω ↦ ENNReal.ofReal (1 + ω S))

private theorem integral_gapLaw (W : Measure Path) (S : ℝ≥0) (g : Path → ℝ) :
    (∫ ω, g ω ∂gapLaw W S) = ∫ ω in (hitBy 1 S)ᶜ, g ω * (1 + ω S) ∂W := by
  have hm : Measurable (fun ω : Path ↦ ENNReal.ofReal ((1 : ℝ) + ω S)) :=
    (measurable_const.add (continuous_eval_const S).measurable).ennreal_ofReal
  rw [gapLaw, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun (isClosed_hit isCompact_Icc 1).measurableSet.compl
  intro ω hω
  have h := (not_hitBy 1 S ω).1 hω S le_rfl
  change (ENNReal.ofReal (1 + ω S)).toReal • g ω = g ω * (1 + ω S)
  rw [ENNReal.toReal_ofReal h.le, smul_eq_mul, mul_comm]

private theorem gapLaw_isProbability (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W) (S : ℝ≥0) :
    IsProbabilityMeasure (gapLaw W S) := by
  have hpos : ∀ᶠ T : ℝ≥0 in atTop,
      (∫ ω in (hitBy 1 T)ᶜ, Real.exp (-(1 + ω T)) ∂W) ≠ 0 := by
    have h := normalizedSurvival_tendsto_shift 1 (by norm_num) 0
    have he : ∀ᶠ T : ℝ≥0 in atTop, 0 < normalizedSurvival 1 (T - 0 : ℝ≥0) :=
      h (Ioi_mem_nhds (by norm_num : 0 < 2 * (1 : ℝ)))
    filter_upwards [he, eventually_gt_atTop (0 : ℝ≥0)] with T hT ht
    rw [killed_exp_integral W hW (by norm_num) ht]
    exact (div_pos (by simpa only [tsub_zero] using hT) (survivalNorm_pos ht)).ne'
  have hlim := weighted_survival_ratio_tendsto W hW (a := 1) (by norm_num) S
    (1 : ContinuousMap (Icc (0 : ℝ≥0) S) ℝ →ᵇ ℝ)
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, one_mul, div_one] at hlim
  have hc := tendsto_const_nhds (x := (1 : ℝ))
    |>.congr' (show (fun _ : ℝ≥0 ↦ (1 : ℝ)) =ᶠ[atTop] _ from
      hpos.mono fun T hT ↦ (div_self hT).symm)
  have hmass := tendsto_nhds_unique hlim hc
  have hi : Integrable (fun ω : Path ↦ (1 : ℝ) + ω S) (W.restrict (hitBy 1 S)ᶜ) :=
    ((integrable_const (1 : ℝ)).add (hW.integrable_eval S)).integrableOn
  have hp : ∀ᵐ ω ∂(W.restrict (hitBy 1 S)ᶜ), 0 ≤ (1 : ℝ) + ω S := by
    filter_upwards [ae_restrict_mem (isClosed_hit isCompact_Icc (1 : ℝ)).measurableSet.compl]
      with ω hω
    exact ((not_hitBy 1 S ω).1 hω S le_rfl).le
  refine ⟨?_⟩
  rw [gapLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hp, hmass, ENNReal.ofReal_one]

private theorem gapLaw_clamp_consistent (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    {S T : ℝ≥0} (hST : S ≤ T) :
    (gapLaw W T).map (pathClamp S) = (gapLaw W S).map (pathClamp S) := by
  letI : PolishSpace Path := ⟨⟩
  letI : IsProbabilityMeasure (gapLaw W S) := gapLaw_isProbability W hW S
  letI : IsProbabilityMeasure (gapLaw W T) := gapLaw_isProbability W hW T
  let m := (continuous_pathClamp S).measurable
  letI : IsProbabilityMeasure ((gapLaw W S).map (pathClamp S)) :=
    Measure.isProbabilityMeasure_map m.aemeasurable
  letI : IsProbabilityMeasure ((gapLaw W T).map (pathClamp S)) :=
    Measure.isProbabilityMeasure_map m.aemeasurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let gS := f.compContinuous (⟨extendSegment S, continuous_extendSegment S⟩ :
    C(ContinuousMap (Icc (0 : ℝ≥0) S) ℝ, Path))
  let gT := gS.compContinuous (⟨restrictSegment hST, continuous_restrictSegment hST⟩ :
    C(ContinuousMap (Icc (0 : ℝ≥0) T) ℝ, ContinuousMap (Icc (0 : ℝ≥0) S) ℝ))
  have hS := weighted_survival_ratio_tendsto W hW (a := 1) (by norm_num) S gS
  have hT := weighted_survival_ratio_tendsto W hW (a := 1) (by norm_num) T gT
  change Tendsto (fun N : ℝ≥0 ↦
    (∫ ω in (hitBy 1 N)ᶜ, f (pathClamp S ω) * Real.exp (-(1 + ω N)) ∂W) /
      (∫ ω in (hitBy 1 N)ᶜ, Real.exp (-(1 + ω N)) ∂W)) atTop _ at hS hT
  rw [integral_map m.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map m.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_gapLaw, integral_gapLaw]
  have he := tendsto_nhds_unique hT hS
  simp only [div_one] at he
  exact he

private noncomputable def clampSequence (ω : Path) (n : ℕ) : Path :=
  pathClamp (n : ℝ≥0) ω

private theorem clampSequence_embedding : MeasurableEmbedding clampSequence := by
  letI : PolishSpace Path := ⟨⟩
  apply Continuous.measurableEmbedding
  · exact continuous_pi fun n ↦ continuous_pathClamp n
  · intro f g h
    ext t
    obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
    have he := ContinuousMap.congr_fun (congr_fun h n) t
    change f (min t (n : ℝ≥0)) = g (min t (n : ℝ≥0)) at he
    rwa [min_eq_left (show t ≤ (n : ℝ≥0) from hn.le)] at he

private theorem exists_clampSequence_path (z : ℕ → Path)
    (hz : ∀ m n : ℕ, m ≤ n → pathClamp (m : ℝ≥0) (z n) = z m) :
    ∃ ω : Path, clampSequence ω = z := by
  let f (t : ℝ≥0) := z ⌈(t : ℝ)⌉₊ t
  have hf (n : ℕ) (t : ℝ≥0) (ht : t ≤ (n : ℝ≥0)) : f t = z n t := by
    have hc : ⌈(t : ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr ht
    have he := ContinuousMap.congr_fun (hz _ n hc) t
    change z n (min t (⌈(t : ℝ)⌉₊ : ℝ≥0)) = f t at he
    rw [min_eq_left (show t ≤ (⌈(t : ℝ)⌉₊ : ℝ≥0) from Nat.le_ceil _)] at he
    exact he.symm
  have hcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
    have hN : f =ᶠ[𝓝 t] z n := by
      filter_upwards [Iio_mem_nhds (show t < (n : ℝ≥0) from hn)] with u hu
      exact hf n u hu.le
    exact (z n).continuous.continuousAt.congr hN.symm
  refine ⟨⟨f, hcont⟩, funext fun n ↦ ?_⟩
  ext t
  change f (min t (n : ℝ≥0)) = z n t
  rw [hf n _ (min_le_right _ _)]
  exact ContinuousMap.congr_fun (hz n n le_rfl) t

private theorem exists_gap_process (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W) :
    ∃ Q : Measure Path, IsProbabilityMeasure Q ∧
      ∀ n : ℕ, Q.map (pathClamp (n : ℝ≥0)) = (gapLaw W n).map (pathClamp (n : ℝ≥0)) := by
  letI : PolishSpace Path := ⟨⟩
  let F (n : ℕ) (ω : Path) : Prefix Path n := fun i ↦ pathClamp (i.1 : ℝ≥0) ω
  have mF (n : ℕ) : Measurable (F n) :=
    measurable_pi_lambda _ fun i ↦ (continuous_pathClamp (i.1 : ℝ≥0)).measurable
  let p (n : ℕ) := (gapLaw W n).map (F n)
  letI (n : ℕ) : IsProbabilityMeasure (gapLaw W n) := gapLaw_isProbability W hW n
  letI (n : ℕ) : IsProbabilityMeasure (p n) := Measure.isProbabilityMeasure_map (mF n).aemeasurable
  have hp (n : ℕ) :
      (p (n + 1)).map (frestrictLe₂ (π := fun _ : ℕ ↦ Path) n.le_succ) = p n := by
    have hf : F n ∘ pathClamp (n : ℝ≥0) = F n := by
      funext ω i
      exact congr_fun (pathClamp_comp (Nat.cast_le.mpr (Finset.mem_Iic.1 i.2))) ω
    change ((gapLaw W ((n + 1 : ℕ) : ℝ≥0)).map (F (n + 1))).map
      (frestrictLe₂ (π := fun _ : ℕ ↦ Path) n.le_succ) =
      (gapLaw W n).map (F n)
    rw [Measure.map_map (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ Path) n.le_succ) (mF (n + 1))]
    change (gapLaw W ((n + 1 : ℕ) : ℝ≥0)).map (F n) = (gapLaw W n).map (F n)
    rw [← hf, ← Measure.map_map (mF n) (continuous_pathClamp _).measurable,
      ← Measure.map_map (mF n) (continuous_pathClamp _).measurable,
      gapLaw_clamp_consistent W hW (Nat.cast_le.mpr n.le_succ)]
  obtain ⟨U, hU, h⟩ := prefix_extension p hp
  obtain ⟨G, mG, hG⟩ := clampSequence_embedding.exists_measurable_extend
    (g := id) measurable_id (fun _ ↦ inferInstance)
  letI : IsProbabilityMeasure U := hU
  have hc : ∀ᵐ z ∂U, ∀ m n : ℕ, m ≤ n → pathClamp (m : ℝ≥0) (z n) = z m := by
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    intro n
    by_cases hmn : m ≤ n
    · let E : Set (Prefix Path n) :=
        {z | pathClamp (m : ℝ≥0) (z ⟨n, Finset.mem_Iic.2 le_rfl⟩) =
          z ⟨m, Finset.mem_Iic.2 hmn⟩}
      have mE : MeasurableSet E := measurableSet_eq_fun
        ((continuous_pathClamp _).measurable.comp (measurable_pi_apply _)) (measurable_pi_apply _)
      have ha : ∀ᵐ ω ∂(gapLaw W n), F n ω ∈ E := Eventually.of_forall fun ω ↦
        congr_fun (pathClamp_comp (Nat.cast_le.mpr hmn)) ω
      have hb : ∀ᵐ z ∂p n, z ∈ E := (ae_map_iff (mF n).aemeasurable mE).2 ha
      rw [← h n] at hb
      have hh := (ae_map_iff (measurable_frestrictLe n).aemeasurable mE).1 hb
      refine hh.mono fun z hz _ ↦ ?_
      exact hz
    · exact Eventually.of_forall fun _ hc ↦ (hmn hc).elim
  have hg : clampSequence ∘ G =ᵐ[U] id := hc.mono fun z hz ↦ by
    obtain ⟨ω, rfl⟩ := exists_clampSequence_path z hz
    exact congrArg clampSequence (congr_fun hG ω)
  refine ⟨U.map G, Measure.isProbabilityMeasure_map mG.aemeasurable, fun n ↦ ?_⟩
  let ev : Prefix Path n → Path := fun z ↦ z ⟨n, Finset.mem_Iic.2 le_rfl⟩
  have mev : Measurable ev := measurable_pi_apply _
  rw [Measure.map_map (continuous_pathClamp _).measurable mG]
  have hn : pathClamp (n : ℝ≥0) ∘ G =ᵐ[U] ev ∘ frestrictLe (π := fun _ ↦ Path) n :=
    hg.mono fun z hz ↦ congr_fun hz n
  rw [Measure.map_congr hn, ← Measure.map_map mev (measurable_frestrictLe n), h n,
    Measure.map_map mev (mF n)]
  rfl


private noncomputable def upperHit (a : ℝ) (S : ℝ≥0) : Set Path :=
  (fun ω : Path ↦ -ω) ⁻¹' hitBy a S

private theorem measurable_neg_path : Measurable (fun ω : Path ↦ -ω) := by
  letI : PolishSpace Path := ⟨⟩
  exact continuousMap_measurable fun t ↦ (continuous_eval_const t).measurable.neg

private theorem measurableSet_upperHit (a : ℝ) (S : ℝ≥0) : MeasurableSet (upperHit a S) :=
  measurable_neg_path (isClosed_hit isCompact_Icc a).measurableSet

private theorem mem_upperHit {a : ℝ} {S : ℝ≥0} {ω : Path} :
    ω ∈ upperHit a S ↔ ∃ t : ℝ≥0, t ≤ S ∧ a ≤ ω t := by
  change (∃ t ∈ Icc (0 : ℝ≥0) S, -ω t ≤ -a) ↔ _
  simp only [mem_Icc, zero_le, true_and, neg_le_neg_iff]

private theorem hitBy_measure_le (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    {a : ℝ} (ha : 0 < a) (S : ℝ≥0) :
    W (hitBy a S) ≤ 2 * W {ω | ω S ≤ -a} := by
  let A := hitBy a S
  let C : Set Path := {ω | ω S ≤ -a}
  let D : Set Path := {ω | -2 * a - ω S ≤ -a}
  let U := W.restrict A
  have mZ : Measurable (fun ω : Path ↦ ω S) := (continuous_eval_const S).measurable
  have mR : Measurable (fun ω : Path ↦ -2 * a - ω S) := measurable_const.sub mZ
  have hD : U D = U C := by
    have he := congrArg (fun μ : Measure ℝ ↦ μ (Iic (-a))) (reflect_hit_endpoint W hW a ha S)
    rw [Measure.map_apply mZ measurableSet_Iic, Measure.map_apply mR measurableSet_Iic] at he
    exact he.symm
  have huv : C ∪ D = univ := by
    apply eq_univ_of_forall
    intro ω
    by_cases h : ω S ≤ -a
    · exact Or.inl h
    · exact Or.inr (by change -2 * a - ω S ≤ -a; linarith)
  calc
    W A = U univ := by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    _ ≤ U C + U D := by rw [← huv]; exact measure_union_le C D
    _ ≤ 2 * W C := by
      rw [hD, two_mul]
      exact add_le_add (Measure.restrict_le_self C) (Measure.restrict_le_self C)

private theorem upperHit_measure_le (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    {a : ℝ} (ha : 0 < a) (S : ℝ≥0) :
    W (upperHit a S) ≤ 2 * W {ω | a ≤ ω S} := by
  let V := W.map (fun ω : Path ↦ -ω)
  letI : IsProbabilityMeasure V := Measure.isProbabilityMeasure_map measurable_neg_path.aemeasurable
  have hV : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) V := by
    constructor
    intro I
    let E (ω : Path) (t : I) : ℝ := ω t
    have mE : Measurable E := measurable_pi_lambda _ fun t ↦
      (continuous_eval_const (t : ℝ≥0)).measurable
    refine ⟨mE.aemeasurable, ?_⟩
    change (W.map (fun ω : Path ↦ -ω)).map E = _
    rw [Measure.map_map mE measurable_neg_path]
    exact (hW.neg.hasLaw I).map_eq
  have h := hitBy_measure_le V hV ha S
  dsimp only [V] at h
  have mC : MeasurableSet {ω : Path | ω S ≤ -a} :=
    measurableSet_le (continuous_eval_const S).measurable measurable_const
  have mA : MeasurableSet (hitBy a S) := (isClosed_hit isCompact_Icc a).measurableSet
  rw [Measure.map_apply measurable_neg_path mA, Measure.map_apply measurable_neg_path mC] at h
  have he : (fun ω : Path ↦ -ω) ⁻¹' {ω : Path | ω S ≤ -a} = {ω | a ≤ ω S} := by
    ext ω
    change -ω S ≤ -a ↔ a ≤ ω S
    exact neg_le_neg_iff
  rw [he] at h
  exact h

private theorem brownian_exp_lintegral (W : Measure Path)
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    {S : ℝ≥0} (hS : 0 < S) (c d : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (c * ω S + d)) ∂W) =
      ENNReal.ofReal (Real.exp (c ^ 2 * (S : ℝ) / 2 + d)) := by
  have hG : (∫⁻ z, driftWeight c S z ∂gaussianReal 0 S) = 1 := by
    rw [← Measure.restrict_univ (μ := gaussianReal 0 S),
      ← withDensity_apply (driftWeight c S) MeasurableSet.univ,
      gaussian_driftWeight c hS, measure_univ]
  have hmap := (hW.hasLaw_eval S).map_eq
  have mE : Measurable (fun ω : Path ↦ ω S) := (continuous_eval_const S).measurable
  rw [← lintegral_map (f := fun z : ℝ ↦ ENNReal.ofReal (Real.exp (c * z + d)))
    (by fun_prop) mE, hmap]
  calc
    _ = ENNReal.ofReal (Real.exp (c ^ 2 * (S : ℝ) / 2 + d)) *
        ∫⁻ z, driftWeight c S z ∂gaussianReal 0 S := by
      rw [← lintegral_const_mul _ (measurable_driftWeight c S)]
      apply lintegral_congr
      intro z
      rw [driftWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    _ = _ := by rw [hG, mul_one]

private theorem gaussian_path_upper_tail (W : Measure Path)
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    {S : ℝ≥0} (hS : 0 < S) :
    W {ω | (S : ℝ) / 2 ≤ ω S} ≤ ENNReal.ofReal (Real.exp (-(S : ℝ) / 8)) := by
  let C : Set Path := {ω | (S : ℝ) / 2 ≤ ω S}
  have mC : MeasurableSet C := measurableSet_le measurable_const (continuous_eval_const S).measurable
  calc
    W C = ∫⁻ ω, C.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂W := by
      rw [lintegral_indicator_const mC, one_mul]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ω S - (S : ℝ) / 4)) ∂W := by
      apply lintegral_mono
      intro ω
      by_cases hw : ω ∈ C
      · rw [indicator_of_mem hw, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        apply Real.one_le_exp_iff.mpr
        change (S : ℝ) / 2 ≤ ω S at hw
        linarith
      · simp [indicator_of_notMem hw]
    _ = _ := by
      calc
        _ = ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) ^ 2 * (S : ℝ) / 2 + (-(S : ℝ) / 4))) := by
          simpa only [sub_eq_add_neg, neg_div] using
            brownian_exp_lintegral W hW hS (1 / 2) (-(S : ℝ) / 4)
        _ = _ := by congr 2; ring

private theorem gapLaw_upperHit_le (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    {S : ℝ≥0} (hS : 0 < S) :
    gapLaw W S (upperHit ((S : ℝ) / 2) S) ≤ ENNReal.ofReal (39 * Real.exp (-(S : ℝ) / 16)) := by
  let U := upperHit ((S : ℝ) / 2) S
  let A := (hitBy 1 S)ᶜ
  let m (ω : Path) := ENNReal.ofReal (1 + ω S)
  let b (ω : Path) := ENNReal.ofReal (5 * Real.exp ((1 / 2 : ℝ) * ω S - (S : ℝ) / 4))
  have mb : Measurable (fun ω : Path ↦ ENNReal.ofReal
      (Real.exp ((1 / 2 : ℝ) * ω S - (S : ℝ) / 4))) :=
    ((measurable_const.mul (continuous_eval_const S).measurable).sub measurable_const).exp.ennreal_ofReal
  have mU : MeasurableSet U := measurableSet_upperHit _ _
  have hhit : W U ≤ 2 * ENNReal.ofReal (Real.exp (-(S : ℝ) / 8)) := by
    apply (upperHit_measure_le W hW (show 0 < (S : ℝ) / 2 by positivity) S).trans
    gcongr
    exact gaussian_path_upper_tail W hW hS
  have hbound (ω : Path) : m ω ≤ ENNReal.ofReal (1 + (S : ℝ)) + b ω := by
    by_cases h : ω S ≤ (S : ℝ)
    · exact le_add_right (ENNReal.ofReal_le_ofReal (add_le_add_right h 1))
    · push_neg at h
      have h₁ := Real.add_one_le_exp (ω S / 4)
      have h₂ := Real.exp_le_exp.mpr
        (show ω S / 4 ≤ (1 / 2 : ℝ) * ω S - (S : ℝ) / 4 by linarith)
      have hb : 1 + ω S ≤ 5 * Real.exp ((1 / 2 : ℝ) * ω S - (S : ℝ) / 4) := by
        linarith [Real.exp_pos ((1 / 2 : ℝ) * ω S - (S : ℝ) / 4)]
      exact le_add_left (ENNReal.ofReal_le_ofReal hb)
  have hbint : (∫⁻ ω, b ω ∂W) = 5 * ENNReal.ofReal (Real.exp (-(S : ℝ) / 8)) := by
    simp only [b, ENNReal.ofReal_mul (by norm_num : 0 ≤ (5 : ℝ)), ENNReal.ofReal_ofNat]
    rw [lintegral_const_mul _ mb]
    congr 1
    calc
      _ = ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) ^ 2 * (S : ℝ) / 2 + (-(S : ℝ) / 4))) := by
        simpa only [sub_eq_add_neg, neg_div] using
          brownian_exp_lintegral W hW hS (1 / 2) (-(S : ℝ) / 4)
      _ = _ := by congr 2; ring
  change (W.restrict A).withDensity m U ≤ _
  rw [withDensity_apply m mU]
  calc
    _ ≤ ∫⁻ ω, m ω ∂W.restrict U := lintegral_mono' (Measure.restrict_mono Subset.rfl
      (Measure.restrict_le_self : W.restrict A ≤ W)) (le_refl _)
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (1 + (S : ℝ)) + b ω) ∂W.restrict U := lintegral_mono hbound
    _ = ENNReal.ofReal (1 + (S : ℝ)) * W U + ∫⁻ ω, b ω ∂W.restrict U := by
      rw [lintegral_add_left measurable_const b, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal (1 + (S : ℝ)) * (2 * ENNReal.ofReal (Real.exp (-(S : ℝ) / 8))) +
          5 * ENNReal.ofReal (Real.exp (-(S : ℝ) / 8)) := by
      rw [← hbint]
      exact add_le_add (by gcongr) (lintegral_mono' Measure.restrict_le_self (le_refl _))
    _ = ENNReal.ofReal ((2 * (1 + (S : ℝ)) + 5) * Real.exp (-(S : ℝ) / 8)) := by
      have h : 0 ≤ 1 + (S : ℝ) := by positivity
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (1 + (S : ℝ)) + 5),
        ENNReal.ofReal_add (by positivity : 0 ≤ 2 * (1 + (S : ℝ))) (by norm_num : 0 ≤ (5 : ℝ)),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      simp only [ENNReal.ofReal_ofNat]
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hpoly : 2 * (1 + (S : ℝ)) + 5 ≤ 39 * Real.exp ((S : ℝ) / 16) := by
        linarith [Real.add_one_le_exp ((S : ℝ) / 16), S.property]
      calc
        _ ≤ (39 * Real.exp ((S : ℝ) / 16)) * Real.exp (-(S : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem exact_gapLaw_clamp (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    (Q : Measure Path)
    (hQ : ∀ n : ℕ, Q.map (pathClamp (n : ℝ≥0)) = (gapLaw W n).map (pathClamp (n : ℝ≥0)))
    (S : ℝ≥0) :
    Q.map (pathClamp S) = (gapLaw W S).map (pathClamp S) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (S : ℝ)
  have hSn : S ≤ (n : ℝ≥0) := hn.le
  have h (M : Measure Path) : (M.map (pathClamp (n : ℝ≥0))).map (pathClamp S) =
      M.map (pathClamp S) := by
    rw [Measure.map_map (continuous_pathClamp _).measurable (continuous_pathClamp _).measurable,
      pathClamp_comp hSn]
  rw [← h Q, hQ n, h, gapLaw_clamp_consistent W hW hSn]

private theorem gapLaw_conditioned (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    (Q : Measure Path)
    (hQ : ∀ n : ℕ, Q.map (pathClamp (n : ℝ≥0)) = (gapLaw W n).map (pathClamp (n : ℝ≥0)))
    (x : ℝ) :
    isConditionedBelow (W.map (gapToPath x ∘ addDrift (-1)))
      (Q.map (gapToPath x)) (x + 1) 1 := by
  intro S f
  have mf : Measurable (fun ω : Path ↦ f (initialSegment S ω)) :=
    f.continuous.measurable.comp (measurable_initialSegment S)
  let g (ω : Path) := f (initialSegment S (gapToPath x ω))
  have mg : Measurable g := mf.comp (measurable_gapToPath x)
  have hg : g ∘ pathClamp S = g := by
    funext ω
    apply congrArg f
    ext t
    change x + (t.1 : ℝ) - ω (min t.1 S) = x + (t.1 : ℝ) - ω t.1
    rw [min_eq_left t.2.2]
  have h (M : Measure Path) :
      (∫ ω, g ω ∂(M.map (pathClamp S))) = ∫ ω, g ω ∂M := by
    rw [integral_map (continuous_pathClamp S).measurable.aemeasurable mg.aestronglyMeasurable]
    change (∫ ω, (g ∘ pathClamp S) ω ∂M) = _
    rw [hg]
  rw [integral_map (measurable_gapToPath x).aemeasurable mf.aestronglyMeasurable]
  change Tendsto _ atTop (𝓝 (∫ ω, g ω ∂Q))
  rw [← h Q, exact_gapLaw_clamp W hW Q hQ, h, integral_gapLaw]
  exact drift_barrier_tendsto W hW x S f

private def linearUpperBound (n : ℕ) : Set Path :=
  {ω | ∀ t : ℝ≥0, ω t ≤ (n : ℝ) + (t : ℝ)}

private theorem isClosed_linearUpperBound (n : ℕ) : IsClosed (linearUpperBound n) := by
  rw [show linearUpperBound n = ⋂ t : ℝ≥0, {ω : Path | ω t ≤ (n : ℝ) + (t : ℝ)} by
    ext ω
    simp [linearUpperBound]]
  exact isClosed_iInter fun t ↦ isClosed_le (continuous_eval_const t) continuous_const

private theorem gap_process_ae_linearUpperBound (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    (Q : Measure Path)
    (hQ : ∀ n : ℕ, Q.map (pathClamp (n : ℝ≥0)) = (gapLaw W n).map (pathClamp (n : ℝ≥0))) :
    ∀ᵐ ω ∂Q, ∃ n, ω ∈ linearUpperBound n := by
  let S (n : ℕ) : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)
  let U (n : ℕ) := upperHit ((S n : ℝ) / 2) (S n)
  have hU (n : ℕ) : Q (U n) ≤ ENNReal.ofReal (39 * Real.exp (-(S n : ℝ) / 16)) := by
    have mU : MeasurableSet (U n) := measurableSet_upperHit _ _
    have hpre : pathClamp (S n) ⁻¹' U n = U n := by
      ext ω
      change pathClamp (S n) ω ∈ U n ↔ ω ∈ U n
      simp only [U, mem_upperHit]
      exact exists_congr fun t ↦ and_congr_right fun ht ↦ by
        change _ ≤ ω (min t (S n)) ↔ _
        rw [min_eq_left ht]
    have he := congrArg (fun M : Measure Path ↦ M (U n)) (hQ (n + 1))
    change (Q.map (pathClamp (S n))) (U n) =
      ((gapLaw W (S n)).map (pathClamp (S n))) (U n) at he
    rw [Measure.map_apply (continuous_pathClamp _).measurable mU,
      Measure.map_apply (continuous_pathClamp _).measurable mU, hpre] at he
    rw [he]
    exact gapLaw_upperHit_le W hW (by dsimp [S]; positivity)
  have hs : (∑' n, Q (U n)) ≠ ∞ := by
    have hp : Real.exp (-(1 : ℝ) / 16) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hm : Summable (fun n : ℕ ↦ Real.exp (-(1 : ℝ) / 16) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_nonneg _) hp
    have he (n : ℕ) : 39 * Real.exp (-(S n : ℝ) / 16) =
        (39 * Real.exp (-(1 : ℝ) / 16)) * Real.exp (-(1 : ℝ) / 16) ^ n := by
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      simp only [S, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
      ring
    apply ne_of_lt ((ENNReal.tsum_le_tsum hU).trans_lt ?_)
    simp_rw [he]
    exact (hm.mul_left _).tsum_ofReal_lt_top
  filter_upwards [ae_eventually_notMem hs] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  have hb : BddAbove (ω '' Icc (0 : ℝ≥0) (S N)) :=
    (isCompact_Icc.image ω.continuous).bddAbove
  obtain ⟨M, hM⟩ := hb
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨n, fun t ↦ ?_⟩
  change ω t ≤ (n : ℝ) + (t : ℝ)
  by_cases h : t ≤ S N
  · have hh := hM (show ω t ∈ ω '' Icc (0 : ℝ≥0) (S N) from ⟨t, ⟨bot_le, h⟩, rfl⟩)
    linarith [t.property]
  · let k := ⌊(t : ℝ)⌋₊
    have hk₁ : (k : ℝ) ≤ (t : ℝ) := Nat.floor_le t.property
    have hk₂ : (t : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hS (j : ℕ) : (S j : ℝ) = (j : ℝ) + 1 := by simp [S]
    have hreal : (S N : ℝ) < (t : ℝ) := lt_of_not_ge h
    rw [hS] at hreal
    have hk : N ≤ k := by
      by_contra! hk
      have hc : (k : ℝ) < (N : ℝ) := by exact_mod_cast hk
      linarith
    have ht : t ≤ S k := by
      change (t : ℝ) ≤ (S k : ℝ)
      rw [hS]
      exact hk₂.le
    have hw : ω t < (S k : ℝ) / 2 := lt_of_not_ge fun hh ↦
      hN k hk (mem_upperHit.mpr ⟨t, ht, hh⟩)
    rw [hS] at hw
    linarith [show (0 : ℝ) ≤ n by positivity, show (0 : ℝ) ≤ N by positivity]

private theorem gap_process_positive_line (W : Measure Path) [IsProbabilityMeasure W]
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W)
    (Q : Measure Path) [IsProbabilityMeasure Q]
    (hQ : ∀ n : ℕ, Q.map (pathClamp (n : ℝ≥0)) = (gapLaw W n).map (pathClamp (n : ℝ≥0))) :
    ∃ n, Q (linearUpperBound n) ≠ 0 := by
  by_contra! h
  have hz : Q (⋃ n, linearUpperBound n) = 0 := measure_iUnion_null h
  have hfull : Q (⋃ n, linearUpperBound n) = 1 := by
    have hA : ∀ᵐ ω ∂Q, ω ∈ ⋃ n, linearUpperBound n := by
      simpa only [Set.mem_iUnion] using gap_process_ae_linearUpperBound W hW Q hQ
    rw [← measure_univ (μ := Q)]
    exact (ae_mem_iff_measure_eq ((MeasurableSet.iUnion fun n ↦
      (isClosed_linearUpperBound n).measurableSet).nullMeasurableSet)).mp hA
  exact zero_ne_one (hz.symm.trans hfull)

private def uniformlyPositivePaths : Set Path := {ω | ∀ t : ℝ≥0, 1 ≤ ω t}

private theorem positive_exitTime_top {ω : Path} (h : ω ∈ uniformlyPositivePaths) :
    firstExitTime ω = ∞ := by
  unfold firstExitTime
  apply top_unique
  refine le_iInf fun t ↦ le_iInf fun _ ↦ le_iInf fun ht ↦ ?_
  exact False.elim (not_le_of_gt (zero_lt_one.trans_le (h t)) ht)

private theorem gap_exit_integral (Q : Measure Path)
    (n : ℕ) (hn : Q (linearUpperBound n) ≠ 0) :
    (∫⁻ ω, firstExitTime ω ∂(Q.map (gapToPath ((n : ℝ) + 1)))) = ∞ := by
  let E := uniformlyPositivePaths
  have hE : MeasurableSet E := by
    rw [show E = ⋂ t : ℝ≥0, {ω : Path | 1 ≤ ω t} by ext; simp [E, uniformlyPositivePaths]]
    exact (isClosed_iInter fun t ↦ isClosed_le continuous_const
      (continuous_eval_const t)).measurableSet
  let F := gapToPath ((n : ℝ) + 1)
  let V := Q.map F
  have hs : linearUpperBound n ⊆ F ⁻¹' E := by
    intro ω hω t
    change 1 ≤ (n : ℝ) + 1 + (t : ℝ) - ω t
    linarith [hω t]
  have hV : V E ≠ 0 := by
    have hm : Q (linearUpperBound n) ≤ V E := by
      rw [show V = Q.map F from rfl, Measure.map_apply (measurable_gapToPath _) hE]
      exact measure_mono hs
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hn) hm)
  change (∫⁻ ω, firstExitTime ω ∂V) = ∞
  apply top_unique
  calc
    ∞ = ∞ * V E := (ENNReal.top_mul hV).symm
    _ = ∫⁻ ω, E.indicator (fun _ ↦ ∞) ω ∂V := (lintegral_indicator_const hE _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro ω
      by_cases hw : ω ∈ E
      · rw [Set.indicator_of_mem hw, positive_exitTime_top hw]
      · simp [Set.indicator_of_notMem hw]

private theorem drift_brownian (W : Measure Path)
    (hW : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t) W) (x : ℝ) :
    IsPreBrownianReal (fun (t : ℝ≥0) (ω : Path) ↦ ω t - x - 2 * (t : ℝ))
      (W.map (gapToPath x ∘ addDrift (-1))) := by
  constructor
  intro I
  let g := fun ω : Path ↦ I.restrict (fun t : ℝ≥0 ↦ ω t - x - 2 * (t : ℝ))
  have hg : Measurable g := by
    apply measurable_pi_lambda
    intro t
    exact (((continuous_eval_const (t : ℝ≥0)).measurable.sub measurable_const).sub
      measurable_const)
  refine ⟨hg.aemeasurable, ?_⟩
  change (W.map (gapToPath x ∘ addDrift (-1))).map g = _
  rw [Measure.map_map hg ((measurable_gapToPath x).comp (measurable_addDrift (-1)))]
  convert (hW.neg.hasLaw I).map_eq using 2
  ext ω t
  change x + (t : ℝ) - (ω t + (-1 : ℝ) * (t : ℝ)) - x - 2 * (t : ℝ) = -ω t
  ring

end OMA.S_mo_450361

open OMA.S_mo_450361

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450361.main) := by
  intro h
  obtain ⟨W, hWprob, hW⟩ := exists_wiener
  letI : IsProbabilityMeasure W := hWprob
  obtain ⟨V, hVprob, hV⟩ := exists_gap_process W hW
  letI : IsProbabilityMeasure V := hVprob
  obtain ⟨n, hn⟩ := gap_process_positive_line W hW V hV
  let x : ℝ := (n : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hxR : x < x + 1 := by linarith
  let P := W.map (gapToPath x ∘ addDrift (-1))
  let Q := V.map (gapToPath x)
  have hP : IsProbabilityMeasure P :=
    Measure.isProbabilityMeasure_map
      ((measurable_gapToPath x).comp (measurable_addDrift (-1))).aemeasurable
  have hQ : IsProbabilityMeasure Q :=
    Measure.isProbabilityMeasure_map (measurable_gapToPath x).aemeasurable
  have hfin := h x (x + 1) 2 1 hx hxR (by norm_num) (by norm_num) P Q hP hQ
    (drift_brownian W hW x) (gapLaw_conditioned W hW V hV x)
  exact (ne_of_lt hfin) (gap_exit_integral V n hn)
