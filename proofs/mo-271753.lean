import OMAStatements.S_mo_271753

/-
Crux: There exists a HandleDecomposition E of dimension 3 on
OnePoint (EuclideanSpace ℝ (Fin 2)) × AddCircle (4 : ℝ) such that for every
p in E.stage 1, at least one of these two statements holds.
* p.1 is a finite point of norm at most 1 and p.2 has a representative in [-1,1].
* p.1 is either infinity or a finite point of norm at least 2, and p.2 has a
  representative in [1,3].

The handle order is 0, 2, 1, 3. The first two handles partition the sphere
times the first arc into two disks times that arc. Over the second arc,
the 1-handle is a smaller cap on the side of the 2-handle. The 3-handle
fills the complementary disk times the second arc.
-/

open Set Function Topology Metric Filter
open OMA.S_mo_271753

noncomputable section

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Q := AddCircle (4 : ℝ)
private abbrev S := OnePoint (Rn 2)

private instance periodPositive : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩

private def q (x : ℝ) : Q := x

private theorem continuous_q : Continuous q := AddCircle.continuous_mk' _

private def arc (a : ℝ) : Set Q := q '' Icc (a - 1) (a + 1)

private def cap (r : ℝ) : Set S := (↑) '' closedBall (0 : Rn 2) r

private def outerCap (r : ℝ) : Set S := ((↑) '' ball (0 : Rn 2) r)ᶜ

private theorem no_circle_lift (s : C(Q, ℝ)) (hs : ∀ x, q (s x) = x) : False := by
  let d (x : ℝ) : ℝ := s (q x) - x
  have hd (x : ℝ) : d x ∈ AddSubgroup.zmultiples (4 : ℝ) := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q (s (q x) - x) = 0
    rw [show q (s (q x) - x) = q (s (q x)) - q x from
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (4 : ℝ))).map_sub _ _, hs, sub_self]
  let D : ℝ → AddSubgroup.zmultiples (4 : ℝ) := fun x => ⟨d x, hd x⟩
  have hD : Continuous D :=
    ((s.continuous.comp continuous_q).sub continuous_id).subtype_mk _
  have he := congrArg Subtype.val ((isPreconnected_range hD).subsingleton (mem_range_self 0) (mem_range_self 4))
  have hq : q 4 = q 0 := by
    change ((4 : ℝ) : Q) = ((0 : ℝ) : Q)
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  change s (q 0) - 0 = s (q 4) - 4 at he
  rw [hq] at he
  linarith

private theorem circle_lift_of_homotopic {k : C(Q, Q)}
    (hk : k.Homotopic (ContinuousMap.id Q))
    (s : C(Q, ℝ)) (hs : ∀ x, q (s x) = k x) : False := by
  obtain ⟨H⟩ := hk
  let cov : IsCoveringMap q := AddCircle.isCoveringMap_coe (4 : ℝ)
  have h0 (x : Q) : H (0, x) = q (s x) := by rw [H.apply_zero, hs]
  let L := cov.liftHomotopy H.toContinuousMap s h0
  apply no_circle_lift (L.comp ((ContinuousMap.const Q 1).prodMk (ContinuousMap.id Q)))
  intro x
  calc
    q (L (1, x)) = H (1, x) := congrFun (cov.liftHomotopy_lifts _ _ _) (1, x)
    _ = x := H.apply_one x

private theorem arc_embed (a : ℝ) :
    IsEmbedding (fun x : Icc (a - 1) (a + 1) => q x) := by
  letI : CompactSpace (Icc (a - 1) (a + 1)) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply IsClosedEmbedding.isEmbedding
  apply (continuous_q.comp continuous_subtype_val).isClosedEmbedding
  intro x y h
  apply Subtype.ext
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (4 : ℝ))
      (a := a - 2) (x := x.val) (y := y.val) ?_ ?_).mp h
  · exact ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
  · exact ⟨by linarith [y.property.1], by linarith [y.property.2]⟩

private theorem range_arc (a : ℝ) : range (fun x : Icc (a - 1) (a + 1) => q x) = arc a :=
  range_restrict _ _

private def openArc (a : ℝ) : Set Q := q '' Ioo (a - 1) (a + 1)

private theorem q_period (x : ℝ) : q (x + 4) = q x := by
  change ((x + 4 : ℝ) : Q) = (x : Q)
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

private theorem arcs_cover : arc 0 ∪ arc 2 = univ := by
  unfold arc
  rw [← image_union]
  have h : Icc ((0 : ℝ) - 1) (0 + 1) ∪ Icc (2 - 1) (2 + 1) =
      Icc (-1 : ℝ) (-1 + 4) := by
    ext t
    simp only [mem_union, mem_Icc]
    constructor <;> intro ht
    · rcases ht with ht | ht <;> constructor <;> linarith
    · rcases le_or_gt t 1 with h | h
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
  rw [h]
  exact AddCircle.coe_image_Icc_eq 4 (-1)

private theorem q_mem_arc0_mem_arc2 {t : ℝ} (ht : t ∈ Icc (2 - 1 : ℝ) (2 + 1)) :
    q t ∈ arc 0 ↔ t = 2 - 1 ∨ t = 2 + 1 := by
  constructor
  · rintro ⟨x, hx, hxt⟩
    by_cases h : t = 3
    · exact Or.inr (by linarith)
    · have e : x = t :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (4 : ℝ)) (a := -1)
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [ht.1], by linarith [lt_of_le_of_ne (show t ≤ 3 by linarith [ht.2]) h]⟩).mp hxt
      exact Or.inl (by linarith [ht.1, hx.2])
  · rintro (rfl | rfl)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨-1, by norm_num, by
        convert (q_period (-1)).symm using 2 <;> norm_num⟩

private theorem arc0_compl : arc 0 = (openArc 2)ᶜ := by
  ext x
  constructor
  · rintro hx ⟨t, ht, rfl⟩
    rcases (q_mem_arc0_mem_arc2 (Ioo_subset_Icc_self ht)).mp hx with h | h
    · exact ht.1.ne' h
    · exact ht.2.ne h
  · intro hx
    have h : x ∈ arc 0 ∪ arc 2 := by rw [arcs_cover]; trivial
    rcases h with h | ⟨t, ht, rfl⟩
    · exact h
    · by_cases hi : t ∈ Ioo (2 - 1 : ℝ) (2 + 1)
      · exact (hx ⟨t, hi, rfl⟩).elim
      · apply (q_mem_arc0_mem_arc2 ht).2
        simp only [mem_Ioo, not_and_or, not_lt] at hi
        exact hi.imp (fun hl => le_antisymm hl ht.1) (fun hu => le_antisymm ht.2 hu)

private def coeDisk (x : Disk 2) : S := (x.val : S)

private theorem coeDisk_embed : IsEmbedding coeDisk :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal

private theorem coeDisk_range : range coeDisk = cap 1 := range_restrict _ _

open EuclideanGeometry in
private def inverseCapMap (r : ℝ) (x : Rn 2) : S := by
  classical
  exact Function.update (fun t : Rn 2 => ((inversion (0 : Rn 2) (Real.sqrt r) t : Rn 2) : S)) 0 OnePoint.infty x

open EuclideanGeometry in
private theorem inverseCapMap_continuous {r : ℝ} (hr : 0 < r) :
    Continuous (inverseCapMap r) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    classical
    unfold inverseCapMap
    rw [continuousAt_update_same]
    apply OnePoint.tendsto_coe_infty.comp
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inversion_nhdsNE_center_cobounded (Real.sqrt_pos.2 hr).ne'
  · classical
    unfold inverseCapMap
    apply (continuousAt_update_of_ne hx).2
    exact OnePoint.continuous_coe.continuousAt.comp
      (continuousAt_const.inversion continuousAt_const continuousAt_id hx)

open EuclideanGeometry in
private theorem inverseCapMap_injective {r : ℝ} (hr : 0 < r) :
    Injective (inverseCapMap r) := by
  intro x y h
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · simp [hx, hy]
  · simp [inverseCapMap, hx, hy] at h
  · simp [inverseCapMap, hx, hy] at h
  · exact inversion_injective 0 (Real.sqrt_pos.2 hr).ne'
      (OnePoint.coe_injective (by simpa [inverseCapMap, hx, hy] using h))

private theorem inverseCapMap_embed {r : ℝ} (hr : 0 < r) :
    IsEmbedding (fun x : Disk 2 => inverseCapMap r x.val) := by
  letI : CompactSpace (Disk 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ((inverseCapMap_continuous hr).comp continuous_subtype_val).isClosedEmbedding
    ((inverseCapMap_injective hr).comp Subtype.val_injective) |>.isEmbedding

open EuclideanGeometry in
private theorem inverseCapMap_range {r : ℝ} (hr : 0 < r) :
    range (fun x : Disk 2 => inverseCapMap r x.val) = outerCap r := by
  have hroot : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  ext z
  induction z using OnePoint.rec with
  | infty =>
    simp only [mem_range, outerCap, mem_compl_iff, mem_image, not_exists]
    constructor
    · rintro _ x ⟨_, h⟩
      exact OnePoint.coe_ne_infty _ h
    · intro _
      exact ⟨⟨0, by simp⟩, by simp [inverseCapMap]⟩
  | coe y =>
    have hmem : (↑y : S) ∈ outerCap r ↔ r ≤ ‖y‖ := by
      simp [outerCap, OnePoint.coe_eq_coe, mem_ball_zero_iff]
    rw [hmem]
    constructor
    · rintro ⟨x, h⟩
      have hx : x.val ≠ 0 := by
        intro hx
        simp [inverseCapMap, hx] at h
      have hi : inversion 0 (Real.sqrt r) x.val = y :=
        OnePoint.coe_injective (by simpa [inverseCapMap, hx] using h)
      rw [← hi, ← dist_zero_right, dist_inversion_center, hroot]
      have hmul := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp x.property) hr.le
      exact (le_div_iff₀ (dist_pos.mpr hx)).2 (by simpa [dist_zero_right] using hmul)
    · intro hy
      have hy0 : y ≠ 0 := norm_pos_iff.mp (hr.trans_le hy)
      let x := inversion 0 (Real.sqrt r) y
      have hxmem : x ∈ closedBall (0 : Rn 2) 1 := by
        rw [mem_closedBall, show x = inversion 0 (Real.sqrt r) y from rfl,
          dist_inversion_center, hroot, (div_le_one (dist_pos.mpr hy0)), dist_zero_right]
        exact hy
      have hx : x ≠ 0 := (inversion_eq_center (Real.sqrt_pos.2 hr).ne').not.mpr hy0
      exact ⟨⟨x, hxmem⟩, by
        simp [inverseCapMap, hx, x, inversion_inversion _ (Real.sqrt_pos.2 hr).ne']⟩

private theorem cap_outer_cover (r : ℝ) : cap r ∪ outerCap r = univ := by
  ext z
  simp only [mem_union, mem_univ, iff_true]
  by_cases h : z ∈ (↑) '' ball (0 : Rn 2) r
  · exact Or.inl (image_mono ball_subset_closedBall h)
  · exact Or.inr h

private theorem cap_outer_inter {r : ℝ} (hr : 0 ≤ r) :
    cap r ∩ outerCap r = (↑) '' sphere (0 : Rn 2) r := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ?_, rfl⟩
    exact le_antisymm hx (le_of_not_gt fun h => hy ⟨x, h, rfl⟩)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.le, rfl⟩, ?_⟩
    rintro ⟨y, hy, he⟩
    have : y = x := OnePoint.coe_injective he
    subst y
    exact hy.ne hx

open EuclideanGeometry in
private theorem inverseCapMap_sphere (r : ℝ) (hr : 0 < r) (x : Disk 2) :
    inverseCapMap r x.val ∈ cap r ↔ x.val ∈ sphere (0 : Rn 2) 1 := by
  by_cases hx : x.val = 0
  · simp [inverseCapMap, hx, cap, show (1 : ℝ) ≠ 0 by norm_num]
  · have hd : 0 < dist x.val 0 := dist_pos.mpr hx
    simp only [inverseCapMap, Function.update_of_ne hx, cap, mem_image,
      OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall, Metric.mem_sphere,
      dist_inversion_center, Real.sq_sqrt hr.le, div_le_iff₀ hd]
    have hxle : dist x.val 0 ≤ 1 := x.property
    constructor
    · intro h
      exact le_antisymm hxle (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hxle)])
    · intro h
      simp [h]

private abbrev Half (n : ℕ) [NeZero n] := EuclideanHalfSpace n

private theorem charts_of_cover {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X H, x ∈ e.source) :
    Nonempty (ChartedSpace H X) := by
  choose e he using h
  exact ⟨⟨range e, e, he, fun x => mem_range_self x⟩⟩

private theorem chart_through {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace H] [ChartedSpace H X] {f : X → Y} (hf : IsOpenEmbedding f) (x : X) :
    ∃ e : OpenPartialHomeomorph Y H, f x ∈ e.source := by
  letI : Nonempty X := ⟨x⟩
  let e := hf.toOpenPartialHomeomorph f
  refine ⟨e.symm.trans (chartAt H x), ?_⟩
  have ht : f x ∈ e.target := by
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact mem_range_self x
  exact ⟨ht, by simpa [e, hf.toOpenPartialHomeomorph_left_inv] using mem_chart_source H x⟩

private theorem charts_of_openEmbedding {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace H] [ChartedSpace H Y] {f : X → Y} (hf : IsOpenEmbedding f) :
    Nonempty (ChartedSpace H X) := by
  apply charts_of_cover
  intro x
  letI : Nonempty X := ⟨x⟩
  let e := hf.toOpenPartialHomeomorph f
  refine ⟨e.trans (chartAt H (f x)), ?_⟩
  exact ⟨by simp [e], by simpa [e] using mem_chart_source H (f x)⟩

private def halfProd (k : ℕ) : Half (1 + k) ≃ₜ Half 1 × Rn k := by
  let L : Rn (1 + k) ≃L[ℝ] Rn 1 × Rn k := EuclideanSpace.finAddEquivProd
  let P : Set (Rn 1 × Rn k) := {x : Rn 1 | 0 ≤ x 0} ×ˢ univ
  exact (L.toHomeomorph.subtype (q := (· ∈ P)) (fun x => by
    change (0 ≤ x 0) ↔ (0 ≤ (L x).1 0) ∧ (L x).2 ∈ univ
    simp
    rfl)).trans ((Homeomorph.Set.prod _ _).trans
      ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ _)))

private def lineCoord : Rn 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

private theorem line_norm (x : Rn 1) : ‖x‖ = |lineCoord x| := by
  rw [EuclideanSpace.norm_eq]
  simp [lineCoord, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private def halfLine (a : ℝ) : Icc (a - 1) (a + 1) ≃ₜ Disk 1 := by
  let h := (Homeomorph.addRight (-a)).trans lineCoord.symm.toHomeomorph
  exact h.subtype (fun x => by
    rw [mem_closedBall_zero_iff]
    change x ∈ Icc (a - 1) (a + 1) ↔ ‖lineCoord.symm (x + -a)‖ ≤ 1
    rw [line_norm, lineCoord.apply_symm_apply, abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith)

private theorem halfLine_boundary (a : ℝ) (x : Disk 1) :
    x.val ∈ sphere (0 : Rn 1) 1 ↔
      ((halfLine a).symm x).val = a - 1 ∨ ((halfLine a).symm x).val = a + 1 := by
  have hx : ((halfLine a).symm x).val = lineCoord x.val + a := by
    simp [halfLine, Homeomorph.addRight, sub_eq_add_neg]
  rw [hx]
  rw [mem_sphere_zero_iff_norm, line_norm, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
  constructor <;> rintro (h | h)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

private def rightRay (a : ℝ) : Ici a ≃ₜ Half 1 :=
  ((Homeomorph.addRight (-a)).trans lineCoord.symm.toHomeomorph).subtype (fun x => by
    change (a ≤ x) ↔ 0 ≤ (lineCoord.symm (x + -a)) 0
    change (a ≤ x) ↔ 0 ≤ lineCoord (lineCoord.symm (x + -a))
    rw [lineCoord.apply_symm_apply, ← sub_eq_add_neg, sub_nonneg])

private theorem euclidean_half_charts (k : ℕ) : Nonempty (ChartedSpace (Half (1 + k)) (Rn (1 + k))) := by
  let L : Rn (1 + k) ≃L[ℝ] Rn 1 × Rn k := EuclideanSpace.finAddEquivProd
  let f : ℝ → Ici (0 : ℝ) := fun x => ⟨Real.exp x, (Real.exp_pos x).le⟩
  have hp : Real.exp ⁻¹' Ici (0 : ℝ) = univ := eq_univ_of_forall (fun x => (Real.exp_pos x).le)
  have hf : IsOpenEmbedding f :=
    (Real.isOpenEmbedding_exp.restrictPreimage (Ici (0 : ℝ))).comp
      (((Homeomorph.setCongr hp).trans (Homeomorph.Set.univ ℝ)).symm.isOpenEmbedding)
  exact charts_of_openEmbedding ((halfProd k).symm.isOpenEmbedding.comp
    (((rightRay 0).isOpenEmbedding.comp hf).prodMap (Homeomorph.refl _).isOpenEmbedding) |>.comp
      (((lineCoord.toHomeomorph).prodCongr (Homeomorph.refl _)).isOpenEmbedding.comp L.toHomeomorph.isOpenEmbedding))

private def sphereEquiv : S ≃ₜ sphere (0 : Rn 3) 1 :=
  onePointEquivSphereOfFinrankEq (by simp)

private instance : SecondCountableTopology S :=
  sphereEquiv.secondCountableTopology

private def sCharts : ChartedSpace (Rn 2) S := sphereEquiv.symm.chartedSpace

private def qCharts : ChartedSpace ℝ Q :=
  (AddCircle.isLocalHomeomorph_coe (4 : ℝ)).chartedSpace QuotientAddGroup.mk_surjective

private theorem circleCharts : Nonempty (ChartedSpace (Half 1) Q) := by
  obtain ⟨c⟩ := euclidean_half_charts 0
  letI := c
  letI : ChartedSpace (Rn 1) ℝ := lineCoord.toHomeomorph.chartedSpace
  letI := qCharts
  letI : ChartedSpace (Rn 1) Q := ChartedSpace.comp (Rn 1) ℝ Q
  exact ⟨ChartedSpace.comp (Half 1) (Rn 1) Q⟩

private abbrev diskPoint : Disk 0 := ⟨0, by simp⟩

private instance : Unique (Disk 0) :=
  ⟨⟨diskPoint⟩, fun _ => Subsingleton.elim _ _⟩

private theorem zero_face {n : ℕ} {X : Type*} [TopologicalSpace X]
    (h : Handle n X) (hi : h.index = 0) : h.attachingFace = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨p, hp, _⟩
  obtain ⟨i, hi', f, hf⟩ := h
  change i = 0 at hi
  subst i
  change p.1.val ∈ sphere (0 : Rn 0) 1 at hp
  rw [Subsingleton.elim p.1.val 0] at hp
  simpa using hp

private def arcParam (a : ℝ) (x : Disk 1) : Q := q ((halfLine a).symm x).val

private theorem arcParam_embed (a : ℝ) : IsEmbedding (arcParam a) :=
  (arc_embed a).comp (halfLine a).symm.isEmbedding

private theorem arcParam_range (a : ℝ) : range (arcParam a) = arc a := by
  unfold arcParam
  change range ((fun x : Icc (a - 1) (a + 1) => q x) ∘ (halfLine a).symm) = _
  rw [(halfLine a).symm.surjective.range_comp]
  exact range_arc a

private def circleZero : Handle 1 Q :=
  ⟨0, by decide, fun x => arcParam 0 x.2,
    (arcParam_embed 0).comp ((Homeomorph.prodComm (Disk 0) (Disk 1)).trans (Homeomorph.prodUnique (Disk 1) (Disk 0))).isEmbedding⟩

private def circleOne : Handle 1 Q :=
  ⟨1, by decide, fun x => arcParam 2 x.1,
    (arcParam_embed 2).comp (Homeomorph.prodUnique (Disk 1) (Disk 0)).isEmbedding⟩

private theorem prefix_zero {n k : ℕ} {X : Type*} [TopologicalSpace X]
    (h : Fin k → Handle n X) : handlePrefix h 0 = ∅ := by
  simp [handlePrefix]

private theorem prefix_succ {n k : ℕ} {X : Type*} [TopologicalSpace X]
    (h : Fin k → Handle n X) (i : Fin k) :
    handlePrefix h (i.val + 1) = handlePrefix h i.val ∪ (h i).body := by
  ext x
  simp only [handlePrefix, mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, hj, hx⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | he
    · exact Or.inl ⟨j, hlt, hx⟩
    · exact Or.inr ((Fin.ext he : j = i) ▸ hx)
  · rintro (⟨j, hj, hx⟩ | hx)
    · exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩
    · exact ⟨i, Nat.lt_succ_self _, hx⟩

private theorem prefixCharts {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    (h : Nonempty (ChartedSpace (Half n) X)) : HasManifoldCharts n X := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact h

private theorem circle_decomposition : Nonempty (HandleDecomposition 1 Q) := by
  let h : Fin 2 → Handle 1 Q := ![circleZero, circleOne]
  have h0 : handlePrefix h 0 = ∅ := prefix_zero h
  have h1 : handlePrefix h 1 = arc 0 := by
    have hh := prefix_succ h (0 : Fin 2)
    change handlePrefix h 1 = handlePrefix h 0 ∪ circleZero.body at hh
    rw [hh, h0, empty_union]
    change range (arcParam 0 ∘ Prod.snd) = arc 0
    exact (show Surjective (Prod.snd : Disk 0 × Disk 1 → Disk 1) from
      fun x => ⟨(diskPoint, x), rfl⟩).range_comp (arcParam 0) |>.trans (arcParam_range 0)
  have h2 : handlePrefix h 2 = univ := by
    have hh := prefix_succ h (1 : Fin 2)
    change handlePrefix h 2 = handlePrefix h 1 ∪ circleOne.body at hh
    rw [hh, h1]
    have hb : circleOne.body = arc 2 := by
      change range (arcParam 2 ∘ Prod.fst) = arc 2
      exact (show Surjective (Prod.fst : Disk 1 × Disk 0 → Disk 1) from
        fun x => ⟨(x, diskPoint), rfl⟩).range_comp (arcParam 2) |>.trans (arcParam_range 2)
    rw [hb, arcs_cover]
  refine ⟨⟨2, h, ?_, ?_, h2⟩⟩
  · intro j hj
    interval_cases j
    · rw [h0]
      exact prefixCharts ⟨ChartedSpace.empty _ _⟩
    · rw [h1]
      letI : Fact ((0 : ℝ) - 1 < 0 + 1) := ⟨by norm_num⟩
      let e := (arc_embed 0).toHomeomorph.trans (Homeomorph.setCongr (range_arc 0))
      exact prefixCharts ⟨e.chartedSpace⟩
    · rw [h2]
      obtain ⟨c⟩ := circleCharts
      letI := c
      exact prefixCharts ⟨(Homeomorph.Set.univ Q).symm.chartedSpace⟩
  · intro j
    fin_cases j
    · change circleZero.body ∩ handlePrefix h 0 = circleZero.attachingFace
      rw [h0, inter_empty, zero_face _ rfl]
    · change circleOne.body ∩ handlePrefix h 1 = circleOne.attachingFace
      rw [h1]
      ext y
      change (y ∈ range (fun x : Disk 1 × Disk 0 => arcParam 2 x.1) ∧ y ∈ arc 0) ↔
        y ∈ (fun x : Disk 1 × Disk 0 => arcParam 2 x.1) '' {x | x.1.val ∈ sphere (0 : Rn 1) 1}
      constructor
      · rintro ⟨⟨p, rfl⟩, hp⟩
        exact ⟨p, (halfLine_boundary 2 p.1).2
          ((q_mem_arc0_mem_arc2 ((halfLine 2).symm p.1).property).1 hp), rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨mem_range_self p, (q_mem_arc0_mem_arc2 ((halfLine 2).symm p.1).property).2
          ((halfLine_boundary 2 p.1).1 hp)⟩

private def splitThree : Rn 3 ≃L[ℝ] Rn 2 × ℝ :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (m := 1) (n := 2)).trans
    ((ContinuousLinearEquiv.refl ℝ (Rn 2)).prodCongr lineCoord)

private structure Cylinder (r a : ℝ) where
  chart : OpenPartialHomeomorph (Rn 3) (S × Q)
  source_disk : Disk 3 ⊆ chart.source
  image_disk : chart '' Disk 3 = cap r ×ˢ arc a
  image_ball : chart '' ball (0 : Rn 3) 1 = ((↑) '' ball (0 : Rn 2) r) ×ˢ openArc a

private theorem cylinder_exists (r a : ℝ) (hr : 0 < r) : Nonempty (Cylinder r a) := by
  let L := splitThree
  let C : Set (Rn 2 × ℝ) := closedBall 0 r ×ˢ Icc (a - 1) (a + 1)
  let C' : Set (Rn 2 × ℝ) := ball 0 r ×ˢ Ioo (a - 1) (a + 1)
  let T := L ⁻¹' C
  have hc : Convex ℝ T := ((convex_closedBall _ _).prod (convex_Icc _ _)).linear_preimage L.toLinearMap
  have hcompact : IsCompact T :=
    L.toHomeomorph.isCompact_preimage.mpr (IsCompact.prod (isCompact_closedBall _ _) isCompact_Icc)
  have hint : interior T = L ⁻¹' C' := by
    change interior (L.toHomeomorph ⁻¹' C) = _
    rw [← L.toHomeomorph.preimage_interior]
    simp only [C, C', interior_prod_eq, interior_closedBall _ hr.ne', interior_Icc]
    rfl
  have hne : (interior T).Nonempty := by
    refine ⟨L.symm (0, a), ?_⟩
    rw [hint, mem_preimage, L.apply_symm_apply]
    exact ⟨mem_ball_self hr, by constructor <;> linarith⟩
  obtain ⟨e, heo, hec, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hcompact.isBounded
  rw [hcompact.isClosed.closure_eq] at hec
  let e' := e.symm.trans L.toHomeomorph
  have hinv (A : Set (Rn 3)) : e.symm '' (e '' A) = A := by
    rw [← image_comp, e.symm_comp_self, image_id]
  have hci : e' '' Disk 3 = C := by
    change (L ∘ e.symm) '' closedBall 0 1 = C
    rw [image_comp, ← hec, hinv]
    exact L.surjective.image_preimage C
  have hoi : e' '' ball (0 : Rn 3) 1 = C' := by
    change (L ∘ e.symm) '' ball (0 : Rn 3) 1 = C'
    rw [image_comp, ← heo, hinv, hint]
    exact L.surjective.image_preimage C'
  let eS := (OnePoint.isOpenEmbedding_coe (X := Rn 2)).toOpenPartialHomeomorph
  let eQ := AddCircle.openPartialHomeomorphCoe (4 : ℝ) (a - 2)
  let ep := eS.prod eQ
  refine ⟨⟨e'.transOpenPartialHomeomorph ep, ?_, ?_, ?_⟩⟩
  · intro x hx
    have hh : e' x ∈ C := hci ▸ mem_image_of_mem e' hx
    change e' x ∈ ep.source
    change (e' x).1 ∈ univ ∧ (e' x).2 ∈ Ioo (a - 2) (a - 2 + 4)
    exact ⟨mem_univ _, by
      obtain ⟨_, hlo, hhi⟩ := hh
      constructor <;> linarith⟩
  · change (Prod.map (fun x : Rn 2 => (x : S)) q ∘ e') '' Disk 3 = _
    rw [image_comp, hci]
    exact prodMap_image_prod _ _ _ _
  · change (Prod.map (fun x : Rn 2 => (x : S)) q ∘ e') '' ball (0 : Rn 3) 1 = _
    rw [image_comp, hoi]
    exact prodMap_image_prod _ _ _ _

private def Cylinder.diskMap {r a : ℝ} (c : Cylinder r a) (x : Disk 3) : S × Q :=
  c.chart x.val

private theorem Cylinder.diskMap_embed {r a : ℝ} (c : Cylinder r a) :
    IsEmbedding c.diskMap :=
  c.chart.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion c.source_disk)

private theorem Cylinder.diskMap_range {r a : ℝ} (c : Cylinder r a) :
    range c.diskMap = cap r ×ˢ arc a :=
  (range_restrict _ _).trans c.image_disk

private def prodDiskZero (k : ℕ) : Disk k × Disk 0 ≃ₜ Disk k :=
  Homeomorph.prodUnique (Disk k) (Disk 0)

private def targetZero (c : Cylinder 1 0) : Handle 3 (S × Q) :=
  ⟨0, by decide, fun p => c.diskMap p.2,
    c.diskMap_embed.comp ((Homeomorph.prodComm (Disk 0) (Disk 3)).trans (prodDiskZero 3)).isEmbedding⟩

private def outerParam (r : ℝ) (x : Disk 2) : S := inverseCapMap r x.val

private def targetTwo : Handle 3 (S × Q) :=
  ⟨2, by decide, Prod.map (outerParam 1) (arcParam 0),
    (inverseCapMap_embed (by norm_num : (0 : ℝ) < 1)).prodMap (arcParam_embed 0)⟩

private def targetOne : Handle 3 (S × Q) :=
  ⟨1, by decide, (Prod.map (outerParam 2) (arcParam 2)) ∘ Prod.swap,
    ((inverseCapMap_embed (by norm_num : (0 : ℝ) < 2)).prodMap (arcParam_embed 2)).comp
      (Homeomorph.prodComm (Disk 1) (Disk 2)).isEmbedding⟩

private def targetThree (c : Cylinder 2 2) : Handle 3 (S × Q) :=
  ⟨3, le_rfl, fun p => c.diskMap p.1, c.diskMap_embed.comp (prodDiskZero 3).isEmbedding⟩

private theorem targetZero_body (c : Cylinder 1 0) : (targetZero c).body = cap 1 ×ˢ arc 0 := by
  change range (c.diskMap ∘ Prod.snd) = _
  exact ((show Surjective (Prod.snd : Disk 0 × Disk 3 → Disk 3) from
    fun x => ⟨(diskPoint, x), rfl⟩).range_comp c.diskMap).trans c.diskMap_range

private theorem outerParam_range {r : ℝ} (hr : 0 < r) : range (outerParam r) = outerCap r :=
  inverseCapMap_range hr

private theorem targetTwo_body : targetTwo.body = outerCap 1 ×ˢ arc 0 := by
  change range (Prod.map (outerParam 1) (arcParam 0)) = _
  rw [range_prodMap, outerParam_range (by norm_num), arcParam_range]

private theorem targetOne_body : targetOne.body = outerCap 2 ×ˢ arc 2 := by
  change range (Prod.map (outerParam 2) (arcParam 2) ∘ Prod.swap) = _
  rw [Prod.swap_surjective.range_comp, range_prodMap, outerParam_range (by norm_num), arcParam_range]

private theorem targetThree_body (c : Cylinder 2 2) : (targetThree c).body = cap 2 ×ˢ arc 2 := by
  change range (c.diskMap ∘ Prod.fst) = _
  exact ((show Surjective (Prod.fst : Disk 3 × Disk 0 → Disk 3) from
    fun x => ⟨(x, diskPoint), rfl⟩).range_comp c.diskMap).trans c.diskMap_range

private theorem product_half_charts {k : ℕ} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace (Rn k) X] [ChartedSpace (Half 1) Y] :
    Nonempty (ChartedSpace (Half (1 + k)) (X × Y)) := by
  let e : Half (1 + k) ≃ₜ ModelProd (Rn k) (Half 1) :=
    (halfProd k).trans (Homeomorph.prodComm _ _)
  letI : ChartedSpace (Half (1 + k)) (ModelProd (Rn k) (Half 1)) := e.chartedSpace
  exact ⟨ChartedSpace.comp (Half (1 + k)) (ModelProd (Rn k) (Half 1)) (X × Y)⟩

private theorem ambient_charts : Nonempty (ChartedSpace (Half 3) (S × Q)) := by
  obtain ⟨c⟩ := circleCharts
  letI := c
  letI := sCharts
  exact product_half_charts (k := 2) (X := S) (Y := Q)

private theorem arc_charts (a : ℝ) : Nonempty (ChartedSpace (Half 1) (arc a)) := by
  letI : Fact (a - 1 < a + 1) := ⟨by linarith⟩
  let e := (arc_embed a).toHomeomorph.trans (Homeomorph.setCongr (range_arc a))
  exact ⟨e.chartedSpace⟩

private theorem band_charts : Nonempty (ChartedSpace (Half 3) ((univ : Set S) ×ˢ arc 0)) := by
  obtain ⟨c⟩ := arc_charts 0
  letI := c
  letI := sCharts
  obtain ⟨d⟩ := product_half_charts (k := 2) (X := S) (Y := arc 0)
  letI := d
  let e := ((Homeomorph.Set.univ S).symm.prodCongr (Homeomorph.refl (arc 0))).trans
    (Homeomorph.Set.prod (univ : Set S) (arc 0)).symm
  exact ⟨e.chartedSpace⟩

private def radial (t : Set ℝ) (ht : t ⊆ Ioi 0) :
    (sphere (0 : Rn 3) 1 × t) ≃ₜ {x : Rn 3 | ‖x‖ ∈ t} := by
  let pol := homeomorphUnitSphereProd (Rn 3)
  let i : sphere (0 : Rn 3) 1 × t → sphere (0 : Rn 3) 1 × Ioi (0 : ℝ) :=
    Prod.map id (Set.inclusion ht)
  let f : sphere (0 : Rn 3) 1 × t → Rn 3 := Subtype.val ∘ pol.symm ∘ i
  have hi : IsEmbedding i := IsEmbedding.id.prodMap (IsEmbedding.inclusion ht)
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp (pol.symm.isEmbedding.comp hi)
  have hrange : range f = {x : Rn 3 | ‖x‖ ∈ t} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have h := congrArg (fun z : sphere (0 : Rn 3) 1 × Ioi (0 : ℝ) => z.2.val)
        (pol.apply_symm_apply (i y))
      change ‖f y‖ ∈ t
      change ‖(pol.symm (i y)).val‖ / 1 = y.2.val at h
      have heq : ‖f y‖ = y.2.val := by simpa only [f, Function.comp_apply, div_one] using h
      exact heq.symm ▸ y.2.property
    · intro hx
      have hn : 0 < ‖x‖ := ht hx
      let x' : ({0}ᶜ : Set (Rn 3)) := ⟨x, by simpa using (norm_pos_iff.mp hn)⟩
      refine ⟨((pol x').1, ⟨‖x‖, hx⟩), ?_⟩
      have he : i ((pol x').1, ⟨‖x‖, hx⟩) = pol x' := by
        refine Prod.ext rfl ?_
        apply Subtype.ext
        change ‖x‖ = ‖x‖ / 1
        rw [div_one]
      change (pol.symm (i _)).val = x
      rw [he, pol.symm_apply_apply]
  exact hf.toHomeomorph.trans (Homeomorph.setCongr hrange)

private theorem exterior_charts :
    Nonempty (ChartedSpace (Half 3) ↥((ball (0 : Rn 3) 1)ᶜ)) := by
  letI : ChartedSpace (Half 1) (Ici (1 : ℝ)) := (rightRay 1).symm.chartedSpace
  obtain ⟨c⟩ := product_half_charts (k := 2) (X := sphere (0 : Rn 3) 1) (Y := Ici (1 : ℝ))
  letI := c
  have he : {x : Rn 3 | ‖x‖ ∈ Ici (1 : ℝ)} = (ball (0 : Rn 3) 1)ᶜ := by
    ext x
    simp [mem_ball, not_lt]
  have ht : Ici (1 : ℝ) ⊆ Ioi 0 := fun x hx =>
    show 0 < x from lt_of_lt_of_le zero_lt_one (show 1 ≤ x from hx)
  exact ⟨((radial (Ici (1 : ℝ)) ht).trans
    (Homeomorph.setCongr he)).chartedSpace⟩

private theorem open_inclusion {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hUV : U ⊆ V) : IsOpenEmbedding (Set.inclusion hUV) := by
  refine ⟨IsEmbedding.inclusion hUV, ?_⟩
  rw [Set.range_inclusion]
  exact hU.preimage continuous_subtype_val

private theorem disk_charts : Nonempty (ChartedSpace (Half 3) (Disk 3)) := by
  obtain ⟨ce⟩ := euclidean_half_charts 2
  letI := ce
  let t := Ioc (0 : ℝ) 1
  have ht : t ⊆ Icc (0 : ℝ) 1 := fun _ hx => ⟨hx.1.le, hx.2⟩
  let it := Set.inclusion ht
  have hite : IsOpenEmbedding it := by
    refine ⟨IsEmbedding.inclusion ht, ?_⟩
    change IsOpen (range (Set.inclusion ht))
    rw [Set.range_inclusion]
    convert (isOpen_lt continuous_const (continuous_subtype_val :
      Continuous (Subtype.val : Icc (0 : ℝ) 1 → ℝ))) using 1
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.property.2⟩⟩
  letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨ct⟩ := charts_of_openEmbedding (H := Half 1) hite
  letI := ct
  obtain ⟨cp⟩ := product_half_charts (k := 2) (X := sphere (0 : Rn 3) 1) (Y := t)
  letI := cp
  let P : Set (Rn 3) := {x | ‖x‖ ∈ t}
  letI : ChartedSpace (Half 3) P := (radial t (fun _ hx => hx.1)).chartedSpace
  let B := ball (0 : Rn 3) 1
  have hB : B ⊆ Disk 3 := ball_subset_closedBall
  have hP : P ⊆ Disk 3 := fun x hx => by simpa [dist_zero_right] using hx.2
  have hBe := open_inclusion isOpen_ball hB
  obtain ⟨cb⟩ := charts_of_openEmbedding (H := Half 3) (isOpen_ball (x := (0 : Rn 3)) (ε := 1)).isOpenEmbedding_subtypeVal
  letI : ChartedSpace (Half 3) B := cb
  have hPe : IsOpenEmbedding (Set.inclusion hP) := by
    refine ⟨IsEmbedding.inclusion hP, ?_⟩
    rw [Set.range_inclusion]
    convert (isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val :
      Continuous (Subtype.val : Disk 3 → Rn 3)))) using 1
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property⟩⟩
  apply charts_of_cover
  intro x
  by_cases h : x.val ∈ B
  · exact chart_through hBe ⟨x.val, h⟩
  · have hp : x.val ∈ P := ⟨by
      have hb : 1 ≤ ‖x.val‖ := by simpa [B, mem_ball, dist_zero_right, not_lt] using h
      linarith, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property⟩
    exact chart_through hPe ⟨x.val, hp⟩

private theorem chart_exterior {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Half 3) X] (e : OpenPartialHomeomorph (Rn 3) X)
    (hd : Disk 3 ⊆ e.source) :
    Nonempty (ChartedSpace (Half 3) ↥((e '' ball (0 : Rn 3) 1)ᶜ)) := by
  let B := ball (0 : Rn 3) 1
  let C : Set X := (e '' B)ᶜ
  let U : Set X := (e '' Disk 3)ᶜ
  have hU : IsOpen U :=
    ((isCompact_closedBall (0 : Rn 3) 1).image_of_continuousOn (e.continuousOn.mono hd)).isClosed.isOpen_compl
  have hUC : U ⊆ C := compl_subset_compl.mpr (image_mono ball_subset_closedBall)
  obtain ⟨cu⟩ := charts_of_openEmbedding (H := Half 3) hU.isOpenEmbedding_subtypeVal
  letI := cu
  obtain ⟨ce⟩ := exterior_charts
  letI := ce
  let f := e.source.domRestrict e
  let j := C.restrictPreimage f
  have hj := e.isOpenEmbedding_restrict.restrictPreimage C
  have heq : f ⁻¹' C = Subtype.val ⁻¹' (Bᶜ : Set (Rn 3)) := by
    ext z
    change (e z.val ∉ e '' B) ↔ z.val ∉ B
    apply not_congr
    constructor
    · rintro ⟨y, hy, he⟩
      exact e.injOn (hd (ball_subset_closedBall hy)) z.property he ▸ hy
    · exact mem_image_of_mem e
  have hg := e.open_source.isOpenEmbedding_subtypeVal.restrictPreimage (Bᶜ : Set (Rn 3))
  obtain ⟨cg⟩ := charts_of_openEmbedding (H := Half 3) hg
  letI := cg
  letI : ChartedSpace (Half 3) (f ⁻¹' C) := (Homeomorph.setCongr heq).symm.chartedSpace
  apply charts_of_cover
  intro x
  by_cases hx : x.val ∈ U
  · exact chart_through (open_inclusion hU hUC) ⟨x.val, hx⟩
  · have hx' : x.val ∈ e '' Disk 3 := by simpa [U] using hx
    obtain ⟨y, hy, hyx⟩ := hx'
    let z : f ⁻¹' C := ⟨⟨y, hd hy⟩, by
      change e y ∈ C
      rw [hyx]
      exact x.property⟩
    have hz : j z = x := Subtype.ext hyx
    exact hz ▸ chart_through hj z

private theorem targetTwo_face :
    targetTwo.body ∩ (cap 1 ×ˢ arc 0) = targetTwo.attachingFace := by
  ext y
  change (y ∈ range (Prod.map (outerParam 1) (arcParam 0)) ∧ y ∈ cap 1 ×ˢ arc 0) ↔
    y ∈ Prod.map (outerParam 1) (arcParam 0) '' {p : Disk 2 × Disk 1 | p.1.val ∈ sphere (0 : Rn 2) 1}
  constructor
  · rintro ⟨⟨p, rfl⟩, hp, _⟩
    exact ⟨p, (inverseCapMap_sphere 1 (by norm_num) p.1).1 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_range_self p, (inverseCapMap_sphere 1 (by norm_num) p.1).2 hp,
      arcParam_range 0 ▸ mem_range_self p.2⟩

private theorem targetOne_face :
    targetOne.body ∩ ((univ : Set S) ×ˢ arc 0) = targetOne.attachingFace := by
  let f : Disk 1 × Disk 2 → S × Q := fun p => (outerParam 2 p.2, arcParam 2 p.1)
  ext y
  change (y ∈ range f ∧ y ∈ (univ : Set S) ×ˢ arc 0) ↔
    y ∈ f '' {p : Disk 1 × Disk 2 | p.1.val ∈ sphere (0 : Rn 1) 1}
  constructor
  · rintro ⟨⟨p, rfl⟩, _, hp⟩
    exact ⟨p, (halfLine_boundary 2 p.1).2
      ((q_mem_arc0_mem_arc2 ((halfLine 2).symm p.1).property).1 hp), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_range_self p, mem_univ _, (q_mem_arc0_mem_arc2 ((halfLine 2).symm p.1).property).2
      ((halfLine_boundary 2 p.1).1 hp)⟩

private theorem targetThree_face (c : Cylinder 2 2) :
    (targetThree c).body ∩ (c.chart '' ball (0 : Rn 3) 1)ᶜ = (targetThree c).attachingFace := by
  have hf : (targetThree c).attachingFace = c.chart '' sphere (0 : Rn 3) 1 := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.val, hp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(⟨x, hx.le⟩, diskPoint), hx, rfl⟩
  rw [hf, ← closedBall_sdiff_ball, (c.chart.injOn.mono c.source_disk).image_sdiff_subset ball_subset_closedBall]
  change (targetThree c).body ∩ (c.chart '' ball (0 : Rn 3) 1)ᶜ =
    (c.chart '' Disk 3) ∩ (c.chart '' ball (0 : Rn 3) 1)ᶜ
  rw [targetThree_body, c.image_disk]

private theorem unordered_target :
    ∃ E : HandleDecomposition 3 (S × Q),
      E.stage 1 ⊆ (cap 1 ×ˢ arc 0) ∪ (outerCap 2 ×ˢ arc 2) := by
  obtain ⟨c₀⟩ := cylinder_exists 1 0 (by norm_num)
  obtain ⟨c₃⟩ := cylinder_exists 2 2 (by norm_num)
  let h : Fin 4 → Handle 3 (S × Q) := ![targetZero c₀, targetTwo, targetOne, targetThree c₃]
  have h0 : handlePrefix h 0 = ∅ := prefix_zero h
  have h1 : handlePrefix h 1 = cap 1 ×ˢ arc 0 := by
    have hh := prefix_succ h (0 : Fin 4)
    change handlePrefix h 1 = handlePrefix h 0 ∪ (targetZero c₀).body at hh
    rw [hh, h0, empty_union, targetZero_body]
  have h2 : handlePrefix h 2 = (univ : Set S) ×ˢ arc 0 := by
    have hh := prefix_succ h (1 : Fin 4)
    change handlePrefix h 2 = handlePrefix h 1 ∪ targetTwo.body at hh
    rw [hh, h1, targetTwo_body, ← union_prod, cap_outer_cover]
  have h3 : handlePrefix h 3 = (c₃.chart '' ball (0 : Rn 3) 1)ᶜ := by
    have hh := prefix_succ h (2 : Fin 4)
    change handlePrefix h 3 = handlePrefix h 2 ∪ targetOne.body at hh
    rw [hh, h2, targetOne_body, c₃.image_ball]
    ext y
    have hy : y.2 ∈ arc 0 ∨ y.2 ∈ arc 2 := by
      rw [← mem_union, arcs_cover]
      exact mem_univ _
    simp only [mem_union, mem_prod, mem_univ, true_and, outerCap, arc0_compl, mem_compl_iff] at hy ⊢
    tauto
  have h4 : handlePrefix h 4 = univ := by
    have hh := prefix_succ h (3 : Fin 4)
    change handlePrefix h 4 = handlePrefix h 3 ∪ (targetThree c₃).body at hh
    rw [hh, h3, targetThree_body, ← c₃.image_disk]
    exact eq_univ_of_forall (fun y => by
      by_cases hy : y ∈ c₃.chart '' ball (0 : Rn 3) 1
      · exact Or.inr (image_mono ball_subset_closedBall hy)
      · exact Or.inl hy)
  let E : HandleDecomposition 3 (S × Q) := {
    count := 4
    handle := h
    charts := by
      intro j hj
      interval_cases j
      · rw [h0]
        exact prefixCharts ⟨ChartedSpace.empty _ _⟩
      · rw [h1]
        obtain ⟨c⟩ := disk_charts
        letI := c
        exact prefixCharts ⟨(c₀.diskMap_embed.toHomeomorph.trans
          (Homeomorph.setCongr c₀.diskMap_range)).chartedSpace⟩
      · rw [h2]
        exact prefixCharts band_charts
      · rw [h3]
        obtain ⟨c⟩ := ambient_charts
        letI := c
        exact prefixCharts (chart_exterior c₃.chart c₃.source_disk)
      · rw [h4]
        obtain ⟨c⟩ := ambient_charts
        letI := c
        exact prefixCharts ⟨(Homeomorph.Set.univ (S × Q)).symm.chartedSpace⟩
    attaches := by
      intro j
      fin_cases j
      · change (targetZero c₀).body ∩ handlePrefix h 0 = (targetZero c₀).attachingFace
        rw [h0, inter_empty, zero_face _ rfl]
      · change targetTwo.body ∩ handlePrefix h 1 = targetTwo.attachingFace
        rw [h1]
        exact targetTwo_face
      · change targetOne.body ∩ handlePrefix h 2 = targetOne.attachingFace
        rw [h2]
        exact targetOne_face
      · change (targetThree c₃).body ∩ handlePrefix h 3 = (targetThree c₃).attachingFace
        rw [h3]
        exact targetThree_face c₃
    covers := h4 }
  refine ⟨E, ?_⟩
  intro y hy
  simp only [HandleDecomposition.stage, mem_iUnion] at hy
  obtain ⟨j, hj, hy⟩ := hy
  change (h j).index ≤ 1 at hj
  change y ∈ (h j).body at hy
  fin_cases j
  · change y ∈ (targetZero c₀).body at hy
    exact Or.inl (targetZero_body c₀ ▸ hy)
  · change 2 ≤ 1 at hj
    omega
  · change y ∈ targetOne.body at hy
    exact Or.inr (targetOne_body ▸ hy)
  · change 3 ≤ 1 at hj
    omega

private theorem no_stage_map {g : C(Q, S × Q)}
    (hg : range g ⊆ (cap 1 ×ˢ arc 0) ∪ (outerCap 2 ×ˢ arc 2))
    (hk : (ContinuousMap.snd.comp g).Homotopic (ContinuousMap.id Q)) : False := by
  have hc : IsClosed (cap 1) :=
    ((isCompact_closedBall (0 : Rn 2) 1).image OnePoint.continuous_coe).isClosed
  have ho : IsClosed (outerCap 2) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl
  have hdis : Disjoint (cap 1) (outerCap 2) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hy
    exact hy ⟨x, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num)), rfl⟩
  have hr : IsPreconnected (range fun x => (g x).1) :=
    isPreconnected_range (continuous_fst.comp g.continuous)
  have hsub : range (fun x => (g x).1) ⊆ cap 1 ∪ outerCap 2 := by
    rintro _ ⟨x, rfl⟩
    rcases hg ⟨x, rfl⟩ with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hside : range (fun x => (g x).1) ⊆ cap 1 ∨
      range (fun x => (g x).1) ⊆ outerCap 2 := by
    exact isPreconnected_iff_subset_of_disjoint_closed.mp hr _ _ hc ho hsub
      (by rw [Set.disjoint_iff_inter_eq_empty.mp hdis, inter_empty])
  have harc : ∃ a : ℝ, ∀ x, (g x).2 ∈ arc a := by
    rcases hside with h | h
    · refine ⟨0, fun x => ?_⟩
      rcases hg ⟨x, rfl⟩ with hx | hx
      · exact hx.2
      · exact (Set.disjoint_left.mp hdis (h ⟨x, rfl⟩) hx.1).elim
    · refine ⟨2, fun x => ?_⟩
      rcases hg ⟨x, rfl⟩ with hx | hx
      · exact (Set.disjoint_left.mp hdis hx.1 (h ⟨x, rfl⟩)).elim
      · exact hx.2
  obtain ⟨a, ha⟩ := harc
  let e := (arc_embed a).toHomeomorph
  let ga : C(Q, range (fun x : Icc (a - 1) (a + 1) => q x)) :=
    ⟨fun x => ⟨(g x).2, (range_arc a).symm ▸ ha x⟩,
      (continuous_snd.comp g.continuous).subtype_mk _⟩
  let s : C(Q, ℝ) := ⟨fun x => (e.symm (ga x)).val,
    continuous_subtype_val.comp (e.symm.continuous.comp ga.continuous)⟩
  apply circle_lift_of_homotopic hk s
  intro x
  exact congrArg Subtype.val (e.apply_symm_apply (ga x))

private def transport {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D : HandleDecomposition n X) (e : X ≃ₜ Y) : HandleDecomposition n Y := by
  let h (j : Fin D.count) : Handle n Y :=
    { index := (D.handle j).index
      index_le := (D.handle j).index_le
      embed := e ∘ (D.handle j).embed
      isEmbedding := e.isEmbedding.comp (D.handle j).isEmbedding }
  have hb (j : Fin D.count) : (h j).body = e '' (D.handle j).body := by
    simp [h, Handle.body, Set.range_comp]
  have hp (i : ℕ) : handlePrefix h i = e '' handlePrefix D.handle i := by
    simp [handlePrefix, hb, image_iUnion]
  refine ⟨D.count, h, ?_, ?_, ?_⟩
  · intro j hj
    have hc := D.charts j hj
    rw [hp]
    let ef := e.image (handlePrefix D.handle j)
    cases n with
    | zero =>
      obtain ⟨c⟩ := hc
      letI := c
      exact ⟨ef.chartedSpace⟩
    | succ n =>
      obtain ⟨c⟩ := hc
      letI := c
      exact ⟨ef.chartedSpace⟩
  · intro j
    rw [hb, hp, ← image_inter e.injective, D.attaches]
    simp [h, Handle.attachingFace, image_image]
  · rw [hp, D.covers, image_univ]
    exact e.surjective.range_eq

private theorem transport_stage {n : ℕ} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (D : HandleDecomposition n X) (e : X ≃ₜ Y) (i : ℕ) :
    (transport D e).stage i = e '' D.stage i := by
  simp [HandleDecomposition.stage, transport, Handle.body, image_iUnion, Set.range_comp]

private def cm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : C(X, Y) := ⟨e, e.continuous⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271753.main) := by
  intro H
  obtain ⟨D⟩ := circle_decomposition
  obtain ⟨E, hE⟩ := unordered_target
  let eM : Q ≃ₜ ULift Q := Homeomorph.ulift.symm
  let eN : (S × Q) ≃ₜ ULift (S × Q) := Homeomorph.ulift.symm
  letI : SecondCountableTopology (ULift Q) := eM.symm.secondCountableTopology
  letI : SecondCountableTopology (ULift (S × Q)) := eN.symm.secondCountableTopology
  let f : C(Q, S × Q) := (ContinuousMap.const Q (OnePoint.infty : S)).prodMk (ContinuousMap.id Q)
  obtain ⟨g', hfg', hg'⟩ := H (transport D eM) (transport E eN)
    ((cm eN).comp (f.comp (cm eM.symm)))
  let g := (cm eN.symm).comp (g'.comp (cm eM))
  have hfg : f.Homotopic g := by
    convert (ContinuousMap.Homotopic.refl (cm eN.symm)).comp
      (hfg'.comp (ContinuousMap.Homotopic.refl (cm eM))) using 1
    apply ContinuousMap.ext
    intro x
    change f x = eN.symm (eN (f (eM.symm (eM x))))
    rw [eM.symm_apply_apply, eN.symm_apply_apply]
  have hg (i : ℕ) : MapsTo g (D.stage i) (E.stage i) := by
    intro x hx
    have h := hg' i (show eM x ∈ (transport D eM).stage i from
      (transport_stage D eM i).symm ▸ mem_image_of_mem eM hx)
    rw [transport_stage] at h
    obtain ⟨y, hy, hy'⟩ := h
    convert hy using 1
    exact eN.symm_apply_eq.mpr hy'.symm
  have hD : D.stage 1 = univ := by
    rw [← D.covers]
    unfold HandleDecomposition.stage handlePrefix
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, _, hj⟩
      exact ⟨j, j.isLt, hj⟩
    · rintro ⟨j, _, hj⟩
      exact ⟨j, (D.handle j).index_le, hj⟩
  apply no_stage_map (g := g)
  · rintro _ ⟨x, rfl⟩
    exact hE (hg 1 (by simp [hD]))
  · have hh := (ContinuousMap.Homotopic.refl (ContinuousMap.snd : C(S × Q, Q))).comp hfg.symm
    exact hh
