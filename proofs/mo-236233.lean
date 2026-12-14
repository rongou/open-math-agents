import OMAStatements.S_mo_236233

-- Crux:
-- ∀ (f : C(UnitSphere 1 × SigmaTwo, Target)) (V : Set Target),
--   IsOpen V → V.Nonempty → ∀ e : (f ⁻¹' V) ≃ₜ V,
--   (∀ x : f ⁻¹' V, (e x).val = f x.val) →
--   integralHomologyThree.map (TopCat.ofHom f) ≠ 0.

open Set Topology Metric OMA.S_mo_236233

private abbrev doubleRelation {X : Type} (B : Set X) : X ⊕ X → X ⊕ X → Prop
  | Sum.inl a, Sum.inr b => a = b ∧ a ∈ B
  | _, _ => False

private def doubleInl {X : Type} (B : Set X) (x : X) : DoubleAlong B :=
  Quot.mk (doubleRelation B) (Sum.inl x)

private def doubleInr {X : Type} (B : Set X) (x : X) : DoubleAlong B :=
  Quot.mk (doubleRelation B) (Sum.inr x)

private theorem double_eq {X : Type} {B : Set X} {x : X} (hx : x ∈ B) :
    doubleInl B x = doubleInr B x :=
  Quot.sound (r := doubleRelation B) ⟨rfl, hx⟩

private def mapDouble {W X Y : Type} [TopologicalSpace W] [LocallyCompactSpace W]
    [TopologicalSpace X] [TopologicalSpace Y] {B : Set X} {D : Set Y}
    (f : C(W × X, Y)) (hf : ∀ w x, x ∈ B → f (w, x) ∈ D) :
    C(W × DoubleAlong B, DoubleAlong D) where
  toFun p := Quot.lift
    (Sum.elim (fun x => doubleInl D (f (p.1, x)))
      (fun x => doubleInr D (f (p.1, x))))
    (by
      intro a b hab
      rcases a with a | a <;> rcases b with b | b <;> try exact False.elim hab
      obtain ⟨rfl, ha⟩ := hab
      exact double_eq (hf p.1 _ ha)) p.2
  continuous_toFun := by
    apply (isQuotientMap_quot_mk (r := doubleRelation B)).continuous_lift_prod_right
    change Continuous (fun p : W × (X ⊕ X) =>
      Sum.elim (fun x => doubleInl D (f (p.1, x)))
        (fun x => doubleInr D (f (p.1, x))) p.2)
    have h : Continuous (fun p : (W × X) ⊕ (W × X) =>
        Sum.elim (fun v => doubleInl D (f v)) (fun v => doubleInr D (f v)) p) :=
      continuous_sum_dom.mpr ⟨
        (continuous_quot_mk.comp continuous_inl).comp f.continuous,
        (continuous_quot_mk.comp continuous_inr).comp f.continuous⟩
    convert h.comp (Homeomorph.prodSumDistrib :
      W × (X ⊕ X) ≃ₜ (W × X) ⊕ (W × X)).continuous using 1
    funext p
    rcases p with ⟨w, a | a⟩ <;> rfl

private theorem chartInverseContinuous {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (e : OpenPartialHomeomorph X E) (he : e.target = univ) : Continuous e.symm := by
  rw [← continuousOn_univ, ← he]
  exact e.continuousOn_symm

private theorem chartInverseOpen {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (e : OpenPartialHomeomorph X E) (he : e.target = univ) : IsOpenMap e.symm := by
  intro s hs
  apply e.symm.isOpen_image_of_subset_source hs
  simp [he]

private noncomputable def collapseChart {X Y E F : Type}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace E] [TopologicalSpace F]
    (a : OpenPartialHomeomorph X E) (ha : a.target = univ)
    (b : OpenPartialHomeomorph Y F) (hb : b.target = univ)
    (p : Y) (hp : b.source = {p}ᶜ) (L : E ≃ₜ F) : C(X, Y) := by
  classical
  refine ⟨a.source.piecewise (b.symm ∘ L ∘ a) (fun _ => p), ?_⟩
  rw [continuous_def]
  intro U hU
  have hpre (V : Set Y) (hV : p ∉ V) :
      (a.source.piecewise (b.symm ∘ L ∘ a) (fun _ => p)) ⁻¹' V =
        a.symm '' (L.symm '' (b '' V)) := by
    ext x
    have hbV : V ⊆ b.source := by
      intro v hv
      rw [hp]
      rintro (rfl : v = p)
      exact hV hv
    by_cases hx : x ∈ a.source
    · rw [mem_preimage, piecewise_eq_of_mem _ _ _ hx]
      change b.symm (L (a x)) ∈ V ↔ x ∈ a.symm '' (L.symm '' (b '' V))
      constructor
      · intro h
        refine ⟨a x, ⟨L (a x), ⟨b.symm (L (a x)), h, b.right_inv (by simp [hb])⟩,
          L.symm_apply_apply _⟩, a.left_inv hx⟩
      · rintro ⟨z, ⟨t, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        rwa [a.right_inv (by simp [ha]), L.apply_symm_apply, b.left_inv (hbV hy)]
    · rw [mem_preimage, piecewise_eq_of_notMem _ _ _ hx]
      refine iff_of_false hV ?_
      rintro ⟨z, _, rfl⟩
      exact hx (a.map_target (by simp [ha]))
  by_cases hpU : p ∈ U
  · have hc : IsCompact (Uᶜ : Set Y) := hU.isClosed_compl.isCompact
    have hs : Uᶜ ⊆ b.source := by
      intro y hy
      rw [hp]
      rintro (rfl : y = p)
      exact hy hpU
    have hK : IsCompact (a.symm '' (L.symm '' (b '' Uᶜ))) :=
      ((hc.image_of_continuousOn (b.continuousOn.mono hs)).image
        L.symm.continuous).image (chartInverseContinuous a ha)
    rw [← isClosed_compl_iff, ← preimage_compl, hpre _ (by simpa)]
    exact hK.isClosed
  · rw [hpre U hpU]
    apply chartInverseOpen a ha
    apply L.symm.isOpenMap
    apply b.isOpen_image_of_subset_source hU
    intro y hy
    rw [hp]
    rintro (rfl : y = p)
    exact hpU hy

private theorem collapseChart_apply {X Y E F : Type}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace E] [TopologicalSpace F]
    (a : OpenPartialHomeomorph X E) (ha : a.target = univ)
    (b : OpenPartialHomeomorph Y F) (hb : b.target = univ)
    (p : Y) (hp : b.source = {p}ᶜ) (L : E ≃ₜ F) {x : X} (hx : x ∈ a.source) :
    collapseChart a ha b hb p hp L x = b.symm (L (a x)) := by
  classical
  simp [collapseChart, Set.piecewise, hx, Function.comp_apply]

private theorem collapseChart_apply_outside {X Y E F : Type}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace E] [TopologicalSpace F]
    (a : OpenPartialHomeomorph X E) (ha : a.target = univ)
    (b : OpenPartialHomeomorph Y F) (hb : b.target = univ)
    (p : Y) (hp : b.source = {p}ᶜ) (L : E ≃ₜ F) {x : X} (hx : x ∉ a.source) :
    collapseChart a ha b hb p hp L x = p := by
  classical
  simp [collapseChart, Set.piecewise, hx]

section Radial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def punctureGauge (p v : E) : ℝ :=
  gauge (closedBall (-p) 1) (v - p)

private theorem center_mem_nhds {p : E} (hp : p ∈ ball 0 1) :
    closedBall (-p) 1 ∈ 𝓝 (0 : E) :=
  Filter.mem_of_superset (isOpen_ball.mem_nhds (by simpa [mem_ball, dist_eq_norm] using hp))
    ball_subset_closedBall

private theorem punctureGauge_lt {p v : E} (hp : p ∈ ball 0 1) :
    punctureGauge p v < 1 ↔ v ∈ ball 0 1 := by
  unfold punctureGauge
  rw [gauge_lt_one_iff_mem_interior (convex_closedBall (-p) 1) (center_mem_nhds hp),
    interior_closedBall _ one_ne_zero]
  simp [mem_ball, dist_eq_norm]

private theorem punctureGauge_eq {p v : E} (hp : p ∈ ball 0 1) :
    punctureGauge p v = 1 ↔ v ∈ sphere 0 1 := by
  unfold punctureGauge
  rw [gauge_eq_one_iff_mem_frontier (convex_closedBall (-p) 1) (center_mem_nhds hp),
    frontier_closedBall _ one_ne_zero]
  simp [mem_sphere, dist_eq_norm]

private theorem punctureGauge_le {p v : E} (hp : p ∈ ball 0 1) :
    punctureGauge p v ≤ 1 ↔ v ∈ closedBall 0 1 := by
  unfold punctureGauge
  rw [gauge_le_one_iff_mem_closure (convex_closedBall (-p) 1) (center_mem_nhds hp),
    isClosed_closedBall.closure_eq]
  simp [mem_closedBall, dist_eq_norm]

private theorem punctureGauge_pos {p v : E} (hp : p ∈ ball 0 1) (hv : v ≠ p) :
    0 < punctureGauge p v := by
  apply (gauge_pos (absorbent_nhds_zero (center_mem_nhds hp)) _).2 (sub_ne_zero.mpr hv)
  apply (NormedSpace.isVonNBounded_closedBall ℝ E (1 + ‖p‖)).subset
  intro x hx
  have h := mem_closedBall_iff_norm.mp hx
  rw [mem_closedBall_zero_iff]
  calc
    ‖x‖ = ‖(x - -p) + -p‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - -p‖ + ‖-p‖ := norm_add_le _ _
    _ ≤ 1 + ‖p‖ := by simpa only [norm_neg] using add_le_add_left h ‖p‖

private noncomputable def radialOut (p v : E) : E :=
  p + (max 1 (punctureGauge p v)⁻¹) • (v - p)

private theorem radialOut_continuous {p : E} (hp : p ∈ ball 0 1) :
    ContinuousOn (radialOut p) {p}ᶜ := by
  have hg : Continuous (punctureGauge p) :=
    (continuous_gauge (convex_closedBall (-p) 1) (center_mem_nhds hp)).comp
      (continuous_id.sub continuous_const)
  have hi := hg.continuousOn.inv₀ (s := ({p}ᶜ : Set E))
      fun v hv => (punctureGauge_pos hp (by simpa using hv)).ne'
  exact continuousOn_const.add ((continuousOn_const.sup hi).smul
    (continuous_id.sub continuous_const).continuousOn)

private theorem radialOut_of_outside {p v : E} (hp : p ∈ ball 0 1)
    (hv : v ∉ ball 0 1) : radialOut p v = v := by
  have hg : 1 ≤ punctureGauge p v := le_of_not_gt (hv ∘ (punctureGauge_lt hp).mp)
  have hi : (punctureGauge p v)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hg
  simp [radialOut, max_eq_left hi]

private theorem radialOut_of_inside {p v : E} (hp : p ∈ ball 0 1)
    (hv : v ≠ p) (hv' : v ∈ closedBall 0 1) : radialOut p v ∈ sphere 0 1 := by
  have hg := punctureGauge_pos hp hv
  have hle := (punctureGauge_le hp).2 hv'
  have hi : 1 ≤ (punctureGauge p v)⁻¹ := one_le_inv₀ hg |>.2 hle
  apply (punctureGauge_eq hp).1
  rw [radialOut, max_eq_right hi]
  change gauge (closedBall (-p) 1) ((p + (punctureGauge p v)⁻¹ • (v - p)) - p) = 1
  rw [add_sub_cancel_left, gauge_smul_of_nonneg (inv_nonneg.mpr hg.le)]
  exact inv_mul_cancel₀ hg.ne'

variable {X : Type} [TopologicalSpace X] [T2Space X] [ProperSpace E]

private abbrev Exterior (e : OpenPartialHomeomorph X E) :=
  {x : X // x ∉ e.symm '' ball 0 1}

private abbrev Rim (e : OpenPartialHomeomorph X E) : Set (Exterior e) :=
  {x | x.val ∈ e.symm '' sphere 0 1}

private theorem mem_chartImage (e : OpenPartialHomeomorph X E) (he : e.target = univ)
    {s : Set E} {x : X} : x ∈ e.symm '' s ↔ x ∈ e.source ∧ e x ∈ s := by
  rw [e.symm_image_eq_source_inter_preimage (by simp [he])]
  rfl

private theorem chartRetraction (e : OpenPartialHomeomorph X E) (he : e.target = univ)
    {p : E} (hp : p ∈ ball 0 1) :
    ∃ r : C({x : X // x ≠ e.symm p}, Exterior e),
      (∀ x, x.val ∈ e.symm '' closedBall 0 1 → r x ∈ Rim e) ∧
      (∀ x, x.val ∉ e.symm '' ball 0 1 → (r x).val = x.val) := by
  classical
  let Y := {x : X // x ≠ e.symm p}
  let U : Set Y := Subtype.val ⁻¹' e.source
  let K : Set X := e.symm '' closedBall 0 1
  let V : Set Y := Subtype.val ⁻¹' Kᶜ
  let R : Y → X := U.piecewise (fun x => e.symm (radialOut p (e x.val))) Subtype.val
  have hec := chartInverseContinuous e he
  have hK : IsClosed K := ((isCompact_closedBall (0 : E) 1).image hec).isClosed
  have hfix : ∀ x : Y, x.val ∉ e.symm '' ball 0 1 → R x = x.val := by
    intro x hx
    by_cases h : x ∈ U
    · have hs : x.val ∈ e.source := h
      have hb : e x.val ∉ ball 0 1 := fun hb => hx ((mem_chartImage e he).2 ⟨hs, hb⟩)
      rw [show R x = e.symm (radialOut p (e x.val)) from piecewise_eq_of_mem _ _ _ h,
        radialOut_of_outside hp hb, e.left_inv hs]
    · exact piecewise_eq_of_notMem _ _ _ h
  have hrim : ∀ x : Y, x.val ∈ K → R x ∈ e.symm '' sphere 0 1 := by
    intro x hx
    have ⟨hs, hb⟩ := (mem_chartImage e he).1 hx
    have hn : e x.val ≠ p := by
      intro h
      exact x.property ((e.left_inv hs).symm.trans (congrArg e.symm h))
    rw [show R x = e.symm (radialOut p (e x.val)) from piecewise_eq_of_mem _ _ _ hs]
    exact mem_image_of_mem _ (radialOut_of_inside hp hn hb)
  have hKU : K ⊆ e.source := fun _ hx => ((mem_chartImage e he).1 hx).1
  have hcov : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x.val ∈ K
    · exact Or.inl (hKU h)
    · exact Or.inr h
  have hRU : ContinuousOn R U := by
    refine ContinuousOn.congr (f := fun x : Y => e.symm (radialOut p (e x.val))) ?_ ?_
    swap
    · intro x hx
      exact piecewise_eq_of_mem _ _ _ hx
    apply hec.comp_continuousOn
    refine (radialOut_continuous hp).comp
      (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx) ?_
    intro x hx
    show e x.val ≠ p
    intro h
    exact x.property ((e.left_inv hx).symm.trans (congrArg e.symm h))
  have hRV : ContinuousOn R V := by
    apply continuous_subtype_val.continuousOn.congr
    intro x hx
    apply hfix x
    exact fun hx' => hx (image_mono ball_subset_closedBall hx')
  have hR : Continuous R := by
    rw [← continuousOn_univ, ← hcov]
    exact hRU.union_of_isOpen hRV (e.open_source.preimage continuous_subtype_val)
      (hK.isOpen_compl.preimage continuous_subtype_val)
  have hR' : ∀ x : Y, R x ∉ e.symm '' ball 0 1 := by
    intro x
    by_cases hx : x.val ∈ K
    · have hs := ((mem_chartImage e he).1 (hrim x hx)).2
      intro hb
      exact (lt_irrefl (1 : ℝ)) (by
        simpa [mem_ball, (mem_sphere.mp hs)] using ((mem_chartImage e he).1 hb).2)
    · have h : x.val ∉ e.symm '' ball 0 1 := fun hx' =>
        hx (image_mono ball_subset_closedBall hx')
      rwa [hfix x h]
  exact ⟨⟨fun x => ⟨R x, hR' x⟩, hR.subtype_mk hR'⟩, hrim, hfix⟩

end Radial

private theorem punchedMap {W X Y E F : Type}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    (a : OpenPartialHomeomorph X E) (b : OpenPartialHomeomorph Y F)
    (hb : b.target = univ) (h : C(W × X, Y)) {p : F} (hp : p ∈ ball 0 1)
    (hclosed : ∀ w x, x ∈ a.symm '' closedBall 0 1 →
      h (w, x) ∈ b.symm '' closedBall 0 1)
    (hcenter : ∀ w x, h (w, x) = b.symm p → x ∈ a.symm '' ball 0 1) :
    ∃ f : C(W × Exterior a, Exterior b),
      (∀ w x, x ∈ Rim a → f (w, x) ∈ Rim b) ∧
      (∀ v, h (v.1, v.2.val) ∉ b.symm '' ball 0 1 → (f v).val = h (v.1, v.2.val)) ∧
      (∀ v, (f v).val ∉ b.symm '' closedBall 0 1 → (f v).val = h (v.1, v.2.val)) := by
  obtain ⟨r, hr, hfix⟩ := chartRetraction b hb hp
  let q : C(W × Exterior a, Y) := h.comp
    ⟨fun v => (v.1, v.2.val), continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)⟩
  have hq : ∀ v, q v ≠ b.symm p := fun v hv => v.2.property (hcenter _ _ hv)
  let g : C(W × Exterior a, {x : Y // x ≠ b.symm p}) :=
    ⟨fun v => ⟨q v, hq v⟩, q.continuous.subtype_mk hq⟩
  refine ⟨r.comp g, ?_, ?_, ?_⟩
  · intro w x hx
    exact hr (g (w, x)) (hclosed w x.val (image_mono sphere_subset_closedBall hx))
  · intro v hv
    exact hfix (g v) hv
  · intro v hv
    apply hfix (g v)
    intro hv'
    exact hv (image_mono sphere_subset_closedBall (hr (g v) (image_mono ball_subset_closedBall hv')))

private abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def pole (n : ℕ) : UnitSphere n :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

private noncomputable def chartAtPole (n : ℕ) (p : UnitSphere n) :
    OpenPartialHomeomorph (UnitSphere n) (Coord n) :=
  letI : Fact (Module.finrank ℝ (Coord (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  stereographic' n p

private theorem chartAtPole_target (n : ℕ) (p : UnitSphere n) :
    (chartAtPole n p).target = univ := by
  letI : Fact (Module.finrank ℝ (Coord (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact stereographic'_target p

private theorem chartAtPole_source (n : ℕ) (p : UnitSphere n) :
    (chartAtPole n p).source = {p}ᶜ := by
  letI : Fact (Module.finrank ℝ (Coord (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact stereographic'_source p

private theorem sphereChart_target (n : ℕ) : (sphereChart n).target = univ :=
  chartAtPole_target n (pole n)

private theorem sphereChart_source (n : ℕ) : (sphereChart n).source = {pole n}ᶜ :=
  chartAtPole_source n (pole n)

private noncomputable def productCoords : (Coord 1 × Coord 1) ≃L[ℝ] Coord 2 := by
  refine ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Coord 1 × Coord 1)
    (F := Coord 2) ?_
  change Module.finrank ℝ (Coord 1 × Coord 1) = Module.finrank ℝ (Coord 2)
  rw [Module.finrank_prod]
  simp [Coord, finrank_euclideanSpace_fin]

private noncomputable def scaleSecond (k : ℝ) (hk : 0 < k) (d : Coord 1) :
    (Coord 1 × Coord 1) ≃ₜ (Coord 1 × Coord 1) where
  toFun v := (v.1, k • (v.2 - d))
  invFun v := (v.1, k⁻¹ • v.2 + d)
  left_inv := by
    intro v
    simp [smul_smul, hk.ne']
  right_inv := by
    intro v
    simp [smul_smul, hk.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem sphereChart_center_mem (n : ℕ) :
    (sphereChart n).symm 0 ∈ (sphereChart n).symm '' ball 0 1 :=
  mem_image_of_mem _ (mem_ball_self zero_lt_one)

private theorem sphereChart_pole_notin (n : ℕ) {s : Set (Coord n)} :
    pole n ∉ (sphereChart n).symm '' s := by
  intro h
  have hs := ((mem_chartImage (sphereChart n) (sphereChart_target n)).1 h).1
  simpa [sphereChart_source] using hs

private theorem productChart_target {X Y E F : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace F]
    {e : OpenPartialHomeomorph X E} {f : OpenPartialHomeomorph Y F}
    (he : e.target = univ) (hf : f.target = univ) : (e.prod f).target = univ := by
  simp [OpenPartialHomeomorph.prod_target, he, hf]

private theorem chartCollapse :
    ∃ (a : OpenPartialHomeomorph (UnitSphere 1 × UnitSphere 1) (Coord 1 × Coord 1))
      (b : OpenPartialHomeomorph (UnitSphere 2) (Coord 2))
      (L : (Coord 1 × Coord 1) ≃ₜ Coord 2)
      (q : UnitSphere 2) (ha : a.target = univ) (hb : b.target = univ)
      (hq : b.source = {q}ᶜ),
      let g := collapseChart a ha b hb q hq L
      (∀ x y, y ∈ (sphereChart 1).symm '' closedBall 0 1 →
        g (x, y) ∈ (sphereChart 2).symm '' ball 0 1) ∧
      (∃ x y, (x, y) ∈ a.source ∧ y ∈ (sphereChart 1).symm '' ball 0 1) ∧
      q ∈ (sphereChart 2).symm '' ball 0 1 := by
  let c := sphereChart 1
  let t := sphereChart 2
  let Cy := c.symm '' closedBall 0 1
  let Dt := t.symm '' ball 0 1
  let y₀ := c.symm 0
  let q := t.symm 0
  let e := chartAtPole 1 y₀
  let b := chartAtPole 2 q
  have he : e.target = univ := chartAtPole_target 1 y₀
  have hb : b.target = univ := chartAtPole_target 2 q
  have hq : b.source = {q}ᶜ := chartAtPole_source 2 q
  have hqD : q ∈ Dt := sphereChart_center_mem 2
  have he' : e.source = {y₀}ᶜ := chartAtPole_source 1 y₀
  have hCy : IsClosed Cy :=
    ((isCompact_closedBall (0 : Coord 1) 1).image
      (chartInverseContinuous c (sphereChart_target 1))).isClosed
  have hDt : IsOpen Dt := chartInverseOpen t (sphereChart_target 2) _ isOpen_ball
  have hpole : pole 1 ∈ e.source := by
    rw [he']
    intro (h : pole 1 = y₀)
    apply sphereChart_pole_notin 1 (s := ball 0 1)
    rw [h]
    exact sphereChart_center_mem 1
  let d := e (pole 1)
  have hd : e.symm d = pole 1 := e.left_inv hpole
  have hdn : e.symm ⁻¹' Cyᶜ ∈ 𝓝 d := by
    apply (hCy.isOpen_compl.preimage (chartInverseContinuous e he)).mem_nhds
    show e.symm d ∉ Cy
    rw [hd]
    exact sphereChart_pole_notin 1
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hdn
  have hbound : ∃ R : ℝ, ∀ w ∈ Dtᶜ, ‖(productCoords.symm (b w)).2‖ ≤ R := by
    have hsub : Dtᶜ ⊆ b.source := by
      rw [hq]
      intro w hw
      intro (h : w = q)
      apply hw
      rwa [h]
    have hcomp : ContinuousOn (fun w => (productCoords.symm (b w)).2) Dtᶜ :=
      (continuous_snd.comp productCoords.symm.continuous).comp_continuousOn
        (b.continuousOn.mono hsub)
    have hc := hDt.isClosed_compl.isCompact.image_of_continuousOn hcomp
    obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
    exact ⟨R, fun w hw => hR _ (mem_image_of_mem _ hw)⟩
  obtain ⟨R, hR⟩ := hbound
  let k := (max 0 R + 1) / δ
  have hk : 0 < k := div_pos (by have := le_max_left (0 : ℝ) R; linarith) hδ
  let a := c.prod e
  let L := (scaleSecond k hk d).trans productCoords.toHomeomorph
  have ha : a.target = univ := productChart_target (sphereChart_target 1) he
  refine ⟨a, b, L, q, ha, hb, hq, ?_, ?_, hqD⟩
  · intro x y hy
    by_cases hs : (x, y) ∈ a.source
    · rw [collapseChart_apply a ha b hb q hq L hs]
      by_contra hnot
      have hy' : y ∈ e.source := hs.2
      have hsmall : δ ≤ ‖e y - d‖ := by
        apply le_of_not_gt
        intro hz
        have hc := hδsub (show e y ∈ ball d δ by simpa [mem_ball, dist_eq_norm] using hz)
        apply hc
        change e.symm (e y) ∈ Cy
        rwa [e.left_inv hy']
      have hbad := hR _ (show b.symm (L (a (x, y))) ∈ Dtᶜ from hnot)
      rw [b.right_inv (by simp [hb])] at hbad
      change ‖(productCoords.symm (productCoords (scaleSecond k hk d (c x, e y)))).2‖ ≤ R at hbad
      rw [productCoords.symm_apply_apply] at hbad
      change ‖k • (e y - d)‖ ≤ R at hbad
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk] at hbad
      have hh := mul_le_mul_of_nonneg_left hsmall hk.le
      have hkd : k * δ = max 0 R + 1 := div_mul_cancel₀ _ hδ.ne'
      rw [hkd] at hh
      have := le_max_right (0 : ℝ) R
      linarith
    · rw [collapseChart_apply_outside a ha b hb q hq L hs]
      exact hqD
  · let v : Coord 1 := EuclideanSpace.single 0 (1 / 2)
    have hv : v ∈ ball 0 1 := by
      norm_num [v, mem_ball, dist_eq_norm]
    have hv0 : v ≠ 0 := by
      intro h
      have hh := congrArg (fun w : Coord 1 => w 0) h
      norm_num [v] at hh
    refine ⟨c.symm 0, c.symm v, ?_, mem_image_of_mem _ hv⟩
    change c.symm 0 ∈ c.source ∧ c.symm v ∈ e.source
    refine ⟨c.map_target (by simp [c, sphereChart_target]), ?_⟩
    rw [he']
    intro (h : c.symm v = c.symm 0)
    apply hv0
    have hh := congrArg c h
    simpa only [c.right_inv (by simp [c, sphereChart_target])] using hh

private theorem collapseChart_inSource {X Y E F : Type}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace E] [TopologicalSpace F]
    (a : OpenPartialHomeomorph X E) (ha : a.target = univ)
    (b : OpenPartialHomeomorph Y F) (hb : b.target = univ)
    (p : Y) (hp : b.source = {p}ᶜ) (L : E ≃ₜ F) {x : X} (hx : x ∈ a.source) :
    collapseChart a ha b hb p hp L x ≠ p := by
  have h : collapseChart a ha b hb p hp L x ∈ b.source :=
    (collapseChart_apply a ha b hb p hp L hx).symm ▸ b.map_target (by simp [hb])
  simpa [hp] using h

private theorem collapseChart_fiber {X Y E F : Type}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace E] [TopologicalSpace F]
    (a : OpenPartialHomeomorph X E) (ha : a.target = univ)
    (b : OpenPartialHomeomorph Y F) (hb : b.target = univ)
    (p : Y) (hp : b.source = {p}ᶜ) (L : E ≃ₜ F) {z : Y} (hz : z ≠ p) :
    ∃! x, collapseChart a ha b hb p hp L x = z := by
  have hzs : z ∈ b.source := by simpa [hp] using hz
  let v := L.symm (b z)
  let x := a.symm v
  have hv : v ∈ a.target := by simp [ha]
  have hx : x ∈ a.source := a.map_target hv
  refine ⟨x, ?_, ?_⟩
  · change collapseChart a ha b hb p hp L x = z
    rw [collapseChart_apply a ha b hb p hp L hx, a.right_inv hv]
    exact (congrArg b.symm (L.apply_symm_apply (b z))).trans (b.left_inv hzs)
  · intro y hy
    change collapseChart a ha b hb p hp L y = z at hy
    have hys : y ∈ a.source := by
      by_contra h
      rw [collapseChart_apply_outside a ha b hb p hp L h] at hy
      exact hz hy.symm
    rw [collapseChart_apply a ha b hb p hp L hys] at hy
    have hxy : L (a y) = b z := (b.right_inv (by simp [hb])).symm.trans (congrArg b hy)
    have hh : a y = v := L.injective (hxy.trans (L.apply_symm_apply (b z)).symm)
    exact (a.left_inv hys).symm.trans (congrArg a.symm hh)

private theorem chartProdImage {X Y E F : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace F]
    (e : OpenPartialHomeomorph X E) (f : OpenPartialHomeomorph Y F)
    (A : Set E) (B : Set F) :
    (e.prod f).symm '' (A ×ˢ B) = (e.symm '' A) ×ˢ (f.symm '' B) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, he⟩
    exact ⟨⟨u, hu, congrArg Prod.fst he⟩, ⟨v, hv, congrArg Prod.snd he⟩⟩
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩

private noncomputable abbrev sigmaChart := (sphereChart 1).prod (sphereChart 1)

private noncomputable abbrev targetChart := (sphereChart 2).prod (sphereChart 1)

private theorem halfMap :
    ∃ (f : C(UnitSphere 1 × Exterior sigmaChart, Exterior targetChart))
      (hf : ∀ w x, x ∈ Rim sigmaChart → f (w, x) ∈ Rim targetChart)
      (V : Set (Exterior targetChart)),
      IsOpen V ∧ V.Nonempty ∧ Disjoint V (Rim targetChart) ∧
      ∀ z ∈ V, ∃! v, f v = z := by
  obtain ⟨a, b, L, q, ha, hb, hq, hdata⟩ := chartCollapse
  dsimp only at hdata
  obtain ⟨hstrip, ⟨u, y, hy, hyball⟩, hqball⟩ := hdata
  let s := sphereChart 1
  let t := sphereChart 2
  let g := collapseChart a ha b hb q hq L
  let z₀ := s.symm 0
  let p₂ := g (u, y)
  let p : Coord 2 × Coord 1 := (t p₂, 0)
  have hp₂ := hstrip u y (image_mono ball_subset_closedBall hyball)
  have hp₂ne : p₂ ≠ q := collapseChart_inSource a ha b hb q hq L hy
  have hs := sphereChart_target 1
  have ht := sphereChart_target 2
  have htp := productChart_target ht hs
  have hp : p ∈ ball 0 1 := by
    change p ∈ ball ((0 : Coord 2), (0 : Coord 1)) 1
    rw [← ball_prod_same]
    exact ⟨((mem_chartImage t ht).1 hp₂).2, mem_ball_self zero_lt_one⟩
  have hpin : targetChart.symm p = (p₂, z₀) := by
    change (t.symm (t p₂), s.symm 0) = (p₂, z₀)
    rw [t.left_inv ((mem_chartImage t ht).1 hp₂).1]
  let h : C(UnitSphere 1 × (UnitSphere 1 × UnitSphere 1), UnitSphere 2 × UnitSphere 1) :=
    ⟨fun v => (g (v.1, v.2.1), v.2.2), (g.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  have hclosed : ∀ w x, x ∈ sigmaChart.symm '' closedBall 0 1 →
      h (w, x) ∈ targetChart.symm '' closedBall 0 1 := by
    intro w x hx
    change x ∈ (s.prod s).symm '' closedBall ((0 : Coord 1), (0 : Coord 1)) 1 at hx
    rw [← closedBall_prod_same, chartProdImage] at hx
    change (g (w, x.1), x.2) ∈ (t.prod s).symm '' closedBall ((0 : Coord 2), (0 : Coord 1)) 1
    rw [← closedBall_prod_same, chartProdImage]
    exact ⟨image_mono ball_subset_closedBall (hstrip w x.1 hx.1), hx.2⟩
  have hcenter : ∀ w x, h (w, x) = targetChart.symm p → x ∈ sigmaChart.symm '' ball 0 1 := by
    intro w x hx
    rw [hpin] at hx
    have hx₁ : g (w, x.1) = p₂ := congrArg Prod.fst hx
    have hx₂ : x.2 = z₀ := congrArg Prod.snd hx
    obtain ⟨v, _, hu⟩ := collapseChart_fiber a ha b hb q hq L hp₂ne
    have hxy : (w, x.1) = (u, y) := (hu _ hx₁).trans (hu _ rfl).symm
    have hxy' : x.1 = y := congrArg Prod.snd hxy
    change x ∈ (s.prod s).symm '' ball ((0 : Coord 1), (0 : Coord 1)) 1
    rw [← ball_prod_same, chartProdImage]
    exact ⟨by rwa [hxy'], by rw [hx₂]; exact sphereChart_center_mem 1⟩
  obtain ⟨f, hf, hfix, hout⟩ := punchedMap sigmaChart targetChart htp h hp hclosed hcenter
  let K := targetChart.symm '' closedBall 0 1
  let V : Set (Exterior targetChart) := {z | z.val ∉ K ∧ z.val.1 ≠ q}
  refine ⟨f, hf, V, ?_, ?_, ?_, ?_⟩
  · have hK : IsClosed K := ((isCompact_closedBall (0 : Coord 2 × Coord 1) 1).image
      (chartInverseContinuous targetChart htp)).isClosed
    exact (hK.isOpen_compl.preimage continuous_subtype_val).inter
      (isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const)
  · have hqne : pole 2 ≠ q := by
      intro hn
      apply sphereChart_pole_notin 2 (s := ball 0 1)
      rwa [hn]
    let z : UnitSphere 2 × UnitSphere 1 := (pole 2, pole 1)
    have hz : z ∉ K := by
      change z ∉ (t.prod s).symm '' closedBall ((0 : Coord 2), (0 : Coord 1)) 1
      rw [← closedBall_prod_same, chartProdImage]
      exact fun hx => sphereChart_pole_notin 2 hx.1
    exact ⟨⟨z, fun hx => hz (image_mono ball_subset_closedBall hx)⟩, hz, hqne⟩
  · exact disjoint_left.mpr (fun z hz hr => hz.1 (image_mono sphere_subset_closedBall hr))
  · intro z hz
    obtain ⟨v, hv, hvu⟩ := collapseChart_fiber a ha b hb q hq L hz.2
    have hh : h (v.1, (v.2, z.val.2)) = z.val := Prod.ext hv rfl
    have hext : (v.2, z.val.2) ∉ sigmaChart.symm '' ball 0 1 := by
      intro hext
      exact hz.1 (hh ▸ hclosed v.1 _ (image_mono ball_subset_closedBall hext))
    let w : UnitSphere 1 × Exterior sigmaChart := (v.1, ⟨(v.2, z.val.2), hext⟩)
    have hfw : f w = z := by
      apply Subtype.ext
      exact (hfix w (by change h (v.1, (v.2, z.val.2)) ∉ _; rw [hh]; exact z.property)).trans hh
    refine ⟨w, hfw, ?_⟩
    intro k hk
    have houtk : (f k).val ∉ K := hk.symm ▸ hz.1
    have hhk : h (k.1, k.2.val) = z.val := (hout k houtk).symm.trans (congrArg Subtype.val hk)
    have huv : (k.1, k.2.val.1) = v := hvu _ (congrArg Prod.fst hhk)
    have hk₁ : k.1 = v.1 := congrArg Prod.fst huv
    have hk₂ : k.2.val.1 = v.2 := congrArg Prod.snd huv
    have hk₃ : k.2.val.2 = z.val.2 := congrArg Prod.snd hhk
    exact Prod.ext hk₁ (Subtype.ext (Prod.ext hk₂ hk₃))

private def doubleFold {X : Type} (B : Set X) : DoubleAlong B → X :=
  Quot.lift (Sum.elim id id) (by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b <;> try exact False.elim hab
    exact hab.1)

private theorem doubleInl_injective {X : Type} (B : Set X) :
    Function.Injective (doubleInl B) :=
  fun _ _ h => congrArg (doubleFold B) h

private noncomputable def doubleMark {X : Type} (B : Set X) : DoubleAlong B → Option X := by
  classical
  refine Quot.lift (Sum.elim (fun x => if x ∈ B then none else some x) (fun _ => none)) ?_
  intro a b hab
  rcases a with a | a <;> rcases b with b | b <;> try exact False.elim hab
  exact if_pos hab.2

private theorem doubleInl_ne_inr {X : Type} {B : Set X} {x y : X} (hx : x ∉ B) :
    doubleInl B x ≠ doubleInr B y := by
  classical
  intro h
  have hm := congrArg (doubleMark B) h
  change (if x ∈ B then none else some x) = none at hm
  simp [hx] at hm

private theorem doubleInl_image_open {X : Type} [TopologicalSpace X]
    {B V : Set X} (hV : IsOpen V) (hb : Disjoint V B) :
    IsOpen (doubleInl B '' V) := by
  apply (isQuotientMap_quot_mk (r := doubleRelation B)).isOpen_preimage.mp
  have hpre : Quot.mk (doubleRelation B) ⁻¹' (doubleInl B '' V) = Sum.inl '' V := by
    ext (x | x)
    · constructor
      · rintro ⟨y, hy, hxy⟩
        have hh : y = x := doubleInl_injective B hxy
        exact ⟨y, hy, congrArg Sum.inl hh⟩
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y, hy, congrArg (Quot.mk (doubleRelation B)) hxy⟩
    · constructor
      · rintro ⟨y, hy, hxy⟩
        exact (doubleInl_ne_inr (disjoint_left.mp hb hy) hxy).elim
      · rintro ⟨y, _, hxy⟩
        cases hxy
  exact hpre.symm ▸ isOpenMap_inl V hV

private theorem double_existsUnique {W X Y : Type}
    [TopologicalSpace W] [LocallyCompactSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    {B : Set X} {D : Set Y} (f : C(W × X, Y))
    (hf : ∀ w x, x ∈ B → f (w, x) ∈ D)
    {y : Y} (hy : y ∉ D) (h : ∃! x, f x = y) :
    ∃! v, mapDouble f hf v = doubleInl D y := by
  obtain ⟨x, hx, hu⟩ := h
  refine ⟨(x.1, doubleInl B x.2), ?_, ?_⟩
  · change doubleInl D (f (x.1, x.2)) = doubleInl D y
    exact congrArg (doubleInl D) hx
  · rintro ⟨w, v⟩ hv
    induction v using Quot.inductionOn with
    | _ a =>
      rcases a with a | a
      · change doubleInl D (f (w, a)) = doubleInl D y at hv
        have hh := hu (w, a) (doubleInl_injective D hv)
        exact congrArg (fun p : W × X => (p.1, doubleInl B p.2)) hh
      · change doubleInr D (f (w, a)) = doubleInl D y at hv
        exact (doubleInl_ne_inr hy hv.symm).elim

private theorem doubleT2 {X : Type} [MetricSpace X] {B : Set X} (hB : IsClosed B) :
    T2Space (DoubleAlong B) := by
  classical
  let d : X → ℝ := if B.Nonempty then fun x => infDist x B else fun _ => 1
  have hd : Continuous d := by
    by_cases hb : B.Nonempty
    · simpa [d, hb] using continuous_infDist_pt B
    · simpa [d, hb] using (continuous_const : Continuous fun _ : X => (1 : ℝ))
  have hd₀ (x : X) : 0 ≤ d x := by
    by_cases hb : B.Nonempty <;> simp [d, hb, infDist_nonneg]
  have hdz (x : X) : d x = 0 ↔ x ∈ B := by
    by_cases hb : B.Nonempty
    · simpa [d, hb] using (hB.mem_iff_infDist_zero hb (x := x)).symm
    · simp [d, hb, not_nonempty_iff_eq_empty.mp hb]
  let k : X ⊕ X → X × ℝ := Sum.elim (fun x => (x, d x)) (fun x => (x, -d x))
  have hk : ∀ a b, doubleRelation B a b → k a = k b := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b <;> try exact False.elim hab
    obtain ⟨rfl, ha⟩ := hab
    change (a, d a) = (a, -d a)
    rw [(hdz a).2 ha, neg_zero]
  let K : DoubleAlong B → X × ℝ := Quot.lift k hk
  have hK : Continuous K := continuous_quot_lift hk (continuous_sum_dom.mpr
    ⟨continuous_id.prodMk hd, continuous_id.prodMk hd.neg⟩)
  apply T2Space.of_injective_continuous (f := K) _ hK
  intro a b hab
  induction a using Quot.inductionOn with
  | _ a =>
    induction b using Quot.inductionOn with
    | _ b =>
      change k a = k b at hab
      have hf := congrArg Prod.fst hab
      have hs := congrArg Prod.snd hab
      rcases a with a | a <;> rcases b with b | b
      · change a = b at hf
        subst b
        rfl
      · change a = b at hf
        subst b
        change d a = -d a at hs
        exact double_eq ((hdz a).1 (by linarith))
      · change a = b at hf
        subst b
        change -d a = d a at hs
        exact (double_eq ((hdz a).1 (by linarith))).symm
      · change a = b at hf
        subst b
        rfl

private theorem exteriorCompact {X E : Type} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] (e : OpenPartialHomeomorph X E) (he : e.target = univ) :
    CompactSpace (Exterior e) :=
  isCompact_iff_compactSpace.mp (chartInverseOpen e he _ isOpen_ball).isClosed_compl.isCompact

private theorem rimClosed {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [ProperSpace E]
    (e : OpenPartialHomeomorph X E) (he : e.target = univ) :
    IsClosed (Rim e) :=
  ((isCompact_sphere (0 : E) 1).image (chartInverseContinuous e he)).isClosed.preimage
    continuous_subtype_val

private theorem sheetHomeomorph {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X, Y)) (V : Set Y)
    (hsheet : ∀ z ∈ V, ∃! x, f x = z) :
    ∃ e : (f ⁻¹' V) ≃ₜ V, ∀ x, (e x).val = f x.val := by
  have hb : Function.Bijective (V.restrictPreimage f) := by
    constructor
    · intro x y h
      have hxy : f x.val = f y.val := congrArg Subtype.val h
      obtain ⟨w, _, hw⟩ := hsheet (f x.val) x.property
      exact Subtype.ext ((hw _ rfl).trans (hw _ hxy.symm).symm)
    · intro z
      obtain ⟨x, hx, _⟩ := hsheet z.val z.property
      exact ⟨⟨x, by change f x ∈ V; rw [hx]; exact z.property⟩, Subtype.ext hx⟩
  let e := (Equiv.ofBijective _ hb).toHomeomorphOfContinuousClosed
    f.continuous.restrictPreimage (f.continuous.isClosedMap.restrictPreimage V)
  exact ⟨e, fun _ => rfl⟩

private theorem doubleCompact {X : Type} [TopologicalSpace X] [CompactSpace X]
    (B : Set X) : CompactSpace (DoubleAlong B) :=
  isCompact_univ_iff.mp (by
    let q : X ⊕ X → DoubleAlong B := Quot.mk (doubleRelation B)
    have hq : Function.Surjective q := Quot.mk_surjective
    have hc : Continuous q := continuous_quot_mk
    have h : IsCompact (range q) := by
      rw [← image_univ]
      exact isCompact_univ.image hc
    simpa only [hq.range_eq] using h)



open CategoryTheory AlgebraicTopology Simplicial Opposite Limits
open OMA.S_mo_236233

noncomputable abbrev singularChains (X : TopCat) : ChainComplex (ModuleCat ℤ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)).obj X

noncomputable abbrev singularChainsMap {X Y : TopCat} (f : X ⟶ Y) :
    singularChains X ⟶ singularChains Y :=
  ((singularChainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)).map f

theorem homologyThree_nonzero_of_cycle {C D : ChainComplex (ModuleCat ℤ) ℕ}
    (F : C ⟶ D) (c : C.X 3) (hc : C.d 3 2 c = 0)
    (hn : ∀ b : D.X 4, D.d 4 3 b ≠ F.f 3 c) :
    HomologicalComplex.homologyMap F 3 ≠ 0 := by
  intro hzero
  have hnext : (ComplexShape.down ℕ).next 3 = 2 :=
    (ComplexShape.down ℕ).next_eq' (show 2 + 1 = 3 from rfl)
  have hprev : (ComplexShape.down ℕ).prev 3 = 4 :=
    (ComplexShape.down ℕ).prev_eq' (show 3 + 1 = 4 from rfl)
  let x : C.cycles 3 := C.cyclesMk c 2 hnext hc
  have hx : C.iCycles 3 x = c := C.i_cyclesMk c 2 hnext hc
  let y : D.cycles 3 := HomologicalComplex.cyclesMap F 3 x
  have hy : D.homologyπ 3 y = 0 := by
    have h := HomologicalComplex.homologyπ_naturality F 3
    rw [hzero, comp_zero] at h
    have hh := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
    simpa [y] using hh.symm
  let S := ShortComplex.mk (D.toCycles 4 3) (D.homologyπ 3) (D.toCycles_comp_homologyπ 4 3)
  have hS : S.Exact :=
    S.exact_of_g_is_cokernel (D.homologyIsCokernel 4 3 hprev)
  have hh := (ShortComplex.moduleCat_exact_iff_range_eq_ker S).1 hS
  have hy' : y ∈ (S.g.hom).ker := hy
  rw [← hh] at hy'
  obtain ⟨b, hb⟩ := hy'
  have hbd : D.d 4 3 b = D.iCycles 3 y := by
    have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (D.toCycles_i 4 3)) b
    change D.toCycles 4 3 b = y at hb
    change D.iCycles 3 (D.toCycles 4 3 b) = D.d 4 3 b at he
    rw [hb] at he
    exact he.symm
  have hmap : D.iCycles 3 y = F.f 3 c := by
    have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i F 3)) x
    change D.iCycles 3 y = F.f 3 (C.iCycles 3 x) at he
    rwa [hx] at he
  exact hn b (hbd.trans hmap)

theorem singularThree_nonzero_of_cycle {X Y : TopCat}
    (f : X ⟶ Y) (c : (singularChains X).X 3)
    (hc : (singularChains X).d 3 2 c = 0)
    (hn : ∀ b : (singularChains Y).X 4,
      (singularChains Y).d 4 3 b ≠ (singularChainsMap f).f 3 c) :
    integralHomologyThree.map f ≠ 0 :=
  homologyThree_nonzero_of_cycle (singularChainsMap f) c hc hn

noncomputable def chainsIso (X : SSet) (n : ℕ) :
    (X.chainComplex (ModuleCat.of ℤ ℤ)).X n ≅ ModuleCat.of ℤ (X _⦋n⦌ →₀ ℤ) :=
  (X.isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (X _⦋n⦌))

theorem chainsIso_ι (X : SSet) (n : ℕ) (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ (chainsIso X n).hom = ModuleCat.ofHom (Finsupp.lsingle x) :=
  (X.isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) n).comp_coconePointUniqueUpToIso_hom
    (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (X _⦋n⦌)) ⟨x⟩

theorem chainsIso_basis (X : SSet) (n : ℕ) (x : X _⦋n⦌) :
    (chainsIso X n).hom ((X.ιChainComplex (R := ModuleCat.of ℤ ℤ) x) (1 : ℤ)) =
      Finsupp.single x 1 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (chainsIso_ι X n x)) 1

theorem chainsIso_inv_basis (X : SSet) (n : ℕ) (x : X _⦋n⦌) :
    (chainsIso X n).inv (Finsupp.single x 1) =
      (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) x) (1 : ℤ) := by
  rw [← chainsIso_basis]
  change (((chainsIso X n).hom ≫ (chainsIso X n).inv) _
    : (X.chainComplex (ModuleCat.of ℤ ℤ)).X n) = _
  simp

noncomputable def basisBoundary (X : SSet) (n : ℕ) :
    (X _⦋n + 1⦌ →₀ ℤ) →ₗ[ℤ] (X _⦋n⦌ →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x =>
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (X.δ i x) 1

theorem chainsIso_boundary (X : SSet) (n : ℕ) (c : X _⦋n + 1⦌ →₀ ℤ) :
    (chainsIso X n).hom
      ((X.chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n ((chainsIso X (n + 1)).inv c)) =
    basisBoundary X n c := by
  have h :
      (chainsIso X n).hom.hom.comp
        (((X.chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n).hom.comp
          (chainsIso X (n + 1)).inv.hom) =
      basisBoundary X n := by
    apply Finsupp.lhom_ext
    intro x a
    have hx : Finsupp.single x a = a • Finsupp.single x (1 : ℤ) := by simp
    rw [hx, map_smul, map_smul]
    congr 1
    simp only [LinearMap.comp_apply, basisBoundary, Finsupp.linearCombination_single, one_smul]
    change (chainsIso X n).hom
      ((X.chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n
        ((chainsIso X (n + 1)).inv (Finsupp.single x 1))) = _
    rw [chainsIso_inv_basis]
    have hb := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (X.ιChainComplex_d (R := ModuleCat.of ℤ ℤ) x)) 1
    change ((X.chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n
      ((X.ιChainComplex (R := ModuleCat.of ℤ ℤ) x) 1)) = _ at hb
    rw [hb]
    simp only [map_sum, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul]
    apply Finset.sum_congr rfl
    intro i hi
    change (chainsIso X n).hom.hom
      (((-1 : ℤ) ^ i.val) • ((X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (X.δ i x)) 1)) = _
    rw [map_zsmul]
    exact congrArg (((-1 : ℤ) ^ i.val) • ·) (chainsIso_basis X n (X.δ i x))
  exact LinearMap.congr_fun h c

theorem chainsIso_map {X Y : SSet} (f : X ⟶ Y) (n : ℕ) (c : X _⦋n⦌ →₀ ℤ) :
    (chainsIso Y n).hom
      ((SSet.chainComplexMap f (ModuleCat.of ℤ ℤ)).f n ((chainsIso X n).inv c)) =
    Finsupp.mapDomain (f.app (op ⦋n⦌)) c := by
  have h :
      (chainsIso Y n).hom.hom.comp
        (((SSet.chainComplexMap f (ModuleCat.of ℤ ℤ)).f n).hom.comp
          (chainsIso X n).inv.hom) =
      Finsupp.lmapDomain ℤ ℤ (f.app (op ⦋n⦌)) := by
    apply Finsupp.lhom_ext
    intro x a
    have hx : Finsupp.single x a = a • Finsupp.single x (1 : ℤ) := by simp
    rw [hx, map_smul, map_smul]
    congr 1
    change (chainsIso Y n).hom
      ((SSet.chainComplexMap f (ModuleCat.of ℤ ℤ)).f n
        ((chainsIso X n).inv (Finsupp.single x 1))) = _
    rw [chainsIso_inv_basis]
    have hb := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (SSet.ι_chainComplexMap_f (R := ModuleCat.of ℤ ℤ) X Y f x)) 1
    change ((SSet.chainComplexMap f (ModuleCat.of ℤ ℤ)).f n
      ((X.ιChainComplex (R := ModuleCat.of ℤ ℤ) x) 1)) = _ at hb
    rw [hb]
    simpa only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] using
      chainsIso_basis Y n (f.app (op ⦋n⦌) x)
  exact LinearMap.congr_fun h c

theorem singularThree_nonzero_of_finsupp_cycle {X Y : TopCat}
    (f : X ⟶ Y) (c : (TopCat.toSSet.obj X) _⦋3⦌ →₀ ℤ)
    (hc : basisBoundary (TopCat.toSSet.obj X) 2 c = 0)
    (hn : ∀ b : (TopCat.toSSet.obj Y) _⦋4⦌ →₀ ℤ,
      basisBoundary (TopCat.toSSet.obj Y) 3 b ≠
        Finsupp.mapDomain ((TopCat.toSSet.map f).app (op ⦋3⦌)) c) :
    integralHomologyThree.map f ≠ 0 := by
  let Xs := TopCat.toSSet.obj X
  let Ys := TopCat.toSSet.obj Y
  let fs := TopCat.toSSet.map f
  apply singularThree_nonzero_of_cycle f ((chainsIso Xs 3).inv c)
  · have e := chainsIso_boundary Xs 2 c
    have heq : Function.Injective (chainsIso Xs 2).hom :=
      (ConcreteCategory.bijective_of_isIso (chainsIso Xs 2).hom).injective
    apply heq
    change _ = (chainsIso Xs 2).hom.hom 0
    rw [map_zero]
    exact e.trans hc
  · intro b hb
    let b' := (chainsIso Ys 4).hom b
    have hb' : (chainsIso Ys 4).inv b' = b := by
      change ((chainsIso Ys 4).hom ≫ (chainsIso Ys 4).inv) b = b
      rw [Iso.hom_inv_id] <;> rfl
    apply hn b'
    rw [← chainsIso_boundary Ys 3 b', ← chainsIso_map fs 3 c, hb']
    exact congrArg (fun x => (chainsIso Ys 3).hom x) hb


open scoped BigOperators
open Set

section AffineSimplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affineSimplex {k : ℕ} (v : Fin k → E) : C(stdSimplex ℝ (Fin k), E) where
  toFun x := ∑ i, x.val i • v i
  continuous_toFun := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

theorem affineSimplex_mem {k : ℕ} {U : Set E} (hU : Convex ℝ U) {v : Fin k → E}
    (hv : ∀ i, v i ∈ U) (x : stdSimplex ℝ (Fin k)) :
    affineSimplex v x ∈ U := by
  exact hU.sum_mem (fun i _ => x.property.1 i) x.property.2 (fun i _ => hv i)

end AffineSimplex

namespace OrderedSimplex

abbrev Chain (A : Type*) (k : ℕ) := (Fin k → A) →₀ ℤ

noncomputable def boundary (A : Type*) (k : ℕ) : Chain A (k + 1) →ₗ[ℤ] Chain A k :=
  Finsupp.linearCombination ℤ fun v =>
    ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val • Finsupp.single (v ∘ i.succAbove) 1

noncomputable def cone {A : Type*} (p : A) (k : ℕ) : Chain A k →ₗ[ℤ] Chain A (k + 1) :=
  Finsupp.lmapDomain ℤ ℤ fun v : Fin k → A => Fin.cons p v

theorem remove_cone_zero {A : Type*} {k : ℕ} (p : A) (v : Fin k → A) :
    Fin.cons p v ∘ (0 : Fin (k + 1)).succAbove = v := by
  funext j
  simp

theorem remove_cone_succ {A : Type*} {k : ℕ} (p : A) (v : Fin (k + 1) → A)
    (i : Fin (k + 1)) :
    Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · have h : i.succ.succAbove 0 = 0 := by
      apply Fin.ext
      simp [Fin.succAbove]
    simp [h]
  · have h : i.succ.succAbove j.succ = (i.succAbove j).succ := by
      apply Fin.ext
      by_cases hj : j.castSucc < i
      · have hj' : j.succ.castSucc < i.succ := by exact Fin.succ_lt_succ_iff.mpr hj
        rw [Fin.succAbove_of_castSucc_lt _ _ hj', Fin.succAbove_of_castSucc_lt _ _ hj]
        rfl
      · have hj' : i.succ ≤ j.succ.castSucc := by
          exact Fin.succ_le_succ_iff.mpr (le_of_not_gt hj)
        rw [Fin.succAbove_of_le_castSucc _ _ hj', Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hj)]
    simp [h]

theorem boundary_cone {A : Type*} (p : A) (k : ℕ) (c : Chain A (k + 1)) :
    boundary A (k + 1) (cone p (k + 1) c) + cone p k (boundary A k c) = c := by
  have h : (boundary A (k + 1)).comp (cone p (k + 1)) +
      (cone p k).comp (boundary A k) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    have hv : Finsupp.single v a = a • Finsupp.single v (1 : ℤ) := by simp
    rw [hv, map_smul, map_smul]
    congr 1
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    have hc : cone p (k + 1) (Finsupp.single v 1) = Finsupp.single (Fin.cons p v) 1 := by
      simp only [cone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hc]
    simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum, map_zsmul]
    rw [Fin.sum_univ_succ]
    simp only [remove_cone_zero, remove_cone_succ, Fin.val_zero, pow_zero, one_smul,
      Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
      cone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    abel
  exact LinearMap.congr_fun h c

end OrderedSimplex

section Mesh

variable {A E : Type*} [DecidableEq A] [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def barycenter (v : A → E) (s : Finset A) : E :=
  (s.card : ℝ)⁻¹ • ∑ a ∈ s, v a

theorem barycenter_sub_eq_sdiff (v : A → E) {s t : Finset A}
    (hs : s.Nonempty) (hst : s ⊆ t) :
    barycenter v s - barycenter v t =
      (t.card : ℝ)⁻¹ • ∑ a ∈ t \ s, (barycenter v s - v a) := by
  have hs0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have ht0 : (t.card : ℝ) ≠ 0 := by exact_mod_cast (hs.mono hst).card_ne_zero
  have he : (s.card : ℝ) • barycenter v s = ∑ a ∈ s, v a := by
    rw [barycenter, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  have ht : (t.card : ℝ) • barycenter v t = ∑ a ∈ t, v a := by
    rw [barycenter, smul_smul, mul_inv_cancel₀ ht0, one_smul]
  have hc : (t.card : ℝ) = ((t \ s).card : ℝ) + s.card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hst).symm
  conv_lhs =>
    rw [← inv_smul_smul₀ ht0 (barycenter v s - barycenter v t)]
  congr 1
  rw [smul_sub, ht,
    Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Finset.sum_sdiff hst, hc, add_smul, ← he]
  abel

theorem barycenter_dist_vertex_le (v : A → E) {s : Finset A} (hs : s.Nonempty)
    (a : A) {D : ℝ} (hD : ∀ b ∈ s, ‖v b - v a‖ ≤ D) :
    ‖barycenter v s - v a‖ ≤ D := by
  have hs0 : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have he : barycenter v s - v a = (s.card : ℝ)⁻¹ • ∑ b ∈ s, (v b - v a) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, barycenter, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs0.le)]
  calc
    _ ≤ (s.card : ℝ)⁻¹ * ∑ b ∈ s, ‖v b - v a‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hs0.le)
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _b ∈ s, D :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hD) (inv_nonneg.mpr hs0.le)
    _ = D := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]

theorem barycenter_mesh (v : A → E) {s t : Finset A} (hs : s.Nonempty) (hst : s ⊆ t)
    {D : ℝ} (hD : ∀ a ∈ t, ∀ b ∈ t, ‖v a - v b‖ ≤ D) :
    ‖barycenter v s - barycenter v t‖ ≤ ((t \ s).card : ℝ) / t.card * D := by
  have ht0 : 0 < (t.card : ℝ) := by exact_mod_cast (hs.mono hst).card_pos
  rw [barycenter_sub_eq_sdiff v hs hst, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr ht0.le)]
  calc
    _ ≤ (t.card : ℝ)⁻¹ * ∑ a ∈ t \ s, ‖barycenter v s - v a‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr ht0.le)
    _ ≤ (t.card : ℝ)⁻¹ * ∑ _a ∈ t \ s, D := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht0.le)
      apply Finset.sum_le_sum
      intro a ha
      exact barycenter_dist_vertex_le v hs a fun b hb =>
        hD b (hst hb) a (Finset.mem_sdiff.mp ha).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, div_eq_mul_inv, mul_comm (_⁻¹)]

theorem barycenter_mesh_bound (v : A → E) {s t : Finset A} (hs : s.Nonempty) (hst : s ⊆ t)
    {m : ℕ} (hm : t.card ≤ m) {D : ℝ} (hD : ∀ a ∈ t, ∀ b ∈ t, ‖v a - v b‖ ≤ D) :
    ‖barycenter v s - barycenter v t‖ ≤ (1 - (m : ℝ)⁻¹) * D := by
  have ht0 : 0 < (t.card : ℝ) := by exact_mod_cast (hs.mono hst).card_pos
  have hm' : (t.card : ℝ) ≤ m := by exact_mod_cast hm
  have hs1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have hcard : ((t \ s).card : ℝ) + s.card = t.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
  have hD0 : 0 ≤ D := by
    obtain ⟨a, ha⟩ := hs
    simpa using hD a (hst ha) a (hst ha)
  refine (barycenter_mesh v hs hst hD).trans (mul_le_mul_of_nonneg_right ?_ hD0)
  have hinv : (m : ℝ)⁻¹ ≤ (t.card : ℝ)⁻¹ := inv_anti₀ ht0 hm'
  have hfrac : ((t \ s).card : ℝ) / t.card ≤ 1 - (t.card : ℝ)⁻¹ := by
    calc
      _ ≤ ((t.card : ℝ) - 1) / t.card := div_le_div_of_nonneg_right (by linarith) ht0.le
      _ = _ := by rw [sub_div, div_self ht0.ne', one_div]
  linarith

end Mesh

section Coloring

def colorWeight {k : ℕ} (v : Fin k → Fin (k + 1)) : ℤ :=
  (Matrix.of fun (i j : Fin k) => if v j = i.succ then 1 else 0).det

theorem colorWeight_succ (k : ℕ) : colorWeight (Fin.succ : Fin k → Fin (k + 1)) = 1 := by
  have h : (Matrix.of fun (i j : Fin k) => if j.succ = i.succ then (1 : ℤ) else 0) = 1 := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  unfold colorWeight
  rw [h, Matrix.det_one]

theorem colorWeight_boundary_zero {k : ℕ} (v : Fin (k + 1) → Fin (k + 1))
    (hv : ¬Function.Surjective v) :
    ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val * colorWeight (v ∘ i.succAbove) = 0 := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
    Matrix.of fun i j => Fin.cases 1 (fun a : Fin k => if v j = a.succ then 1 else 0) i
  have hM : M.det = 0 := by
    have hn : ¬Function.Injective v := fun h => hv (Finite.injective_iff_surjective.mp h)
    obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hn
    exact Matrix.det_zero_of_column_eq hne (fun r => by simp [M, he])
  rw [Matrix.det_succ_row_zero] at hM
  simpa [M, colorWeight, Matrix.submatrix, Function.comp_def] using hM

noncomputable def colorEvaluation (k : ℕ) : OrderedSimplex.Chain (Fin (k + 1)) k →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ colorWeight

theorem colorEvaluation_boundary_single {k : ℕ} (v : Fin (k + 1) → Fin (k + 1))
    (hv : ¬Function.Surjective v) (a : ℤ) :
    colorEvaluation k (OrderedSimplex.boundary (Fin (k + 1)) k (Finsupp.single v a)) = 0 := by
  simp only [OrderedSimplex.boundary, Finsupp.linearCombination_single, map_smul, map_sum,
    colorEvaluation, one_smul]
  change a • (∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val * colorWeight (v ∘ i.succAbove)) = 0
  rw [colorWeight_boundary_zero v hv, smul_zero]

theorem small_simplex_omits_color
    (v : Fin 5 → stdSimplex ℝ (Fin 5)) (color : Fin 5 → Fin 5)
    (hmax : ∀ i j, (v i).val j ≤ (v i).val (color i))
    (hzero : ∃ j, (v 0).val j = 0)
    (hsmall : ∀ i j, (v i).val j - (v 0).val j < 1 / 5) :
    ¬ Function.Surjective color := by
  obtain ⟨j, hj⟩ := hzero
  intro hsurj
  obtain ⟨i, hi⟩ := hsurj j
  have hlt := hsmall i j
  rw [hj, sub_zero] at hlt
  have hlt' : ∀ l : Fin 5, (v i).val l < 1 / 5 := by
    intro l
    exact (hmax i l).trans_lt (hi.symm ▸ hlt)
  have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun l _ => hlt' l)
  have hsum : (∑ l : Fin 5, (v i).val l) = 1 := (v i).property.2
  norm_num [hsum] at hs

end Coloring

open CategoryTheory Simplicial Opposite

namespace OrderedSimplex

def tuples (A : Type) : SSet where
  obj n := Fin (n.unop.len + 1) → A
  map f := TypeCat.ofHom (fun v => v ∘ f.unop.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem boundary_sq (A : Type) (k : ℕ) (c : Chain A (k + 3)) :
    boundary A (k + 1) (boundary A (k + 2) c) = 0 := by
  change basisBoundary (tuples A) k (basisBoundary (tuples A) (k + 1) c) = 0
  have houter := chainsIso_boundary (tuples A) k
    (basisBoundary (tuples A) (k + 1) c)
  rw [← houter]
  have hinner := chainsIso_boundary (tuples A) (k + 1) c
  rw [← hinner]
  let X := (tuples A).chainComplex (ModuleCat.of ℤ ℤ)
  let x := (chainsIso (tuples A) (k + 2)).inv c
  have hi : (chainsIso (tuples A) (k + 1)).inv
      ((chainsIso (tuples A) (k + 1)).hom (X.d (k + 2) (k + 1) x)) =
      X.d (k + 2) (k + 1) x := (chainsIso (tuples A) (k + 1)).hom_inv_id_apply _
  change (chainsIso (tuples A) k).hom
    (X.d (k + 1) k ((chainsIso (tuples A) (k + 1)).inv
      ((chainsIso (tuples A) (k + 1)).hom (X.d (k + 2) (k + 1) x)))) = 0
  rw [hi]
  have hz := congrArg (fun f : X.X (k + 2) ⟶ X.X k => f x) (X.d_comp_d (k + 2) (k + 1) k)
  change X.d (k + 1) k (X.d (k + 2) (k + 1) x) = 0 at hz
  rw [hz, map_zero]

theorem boundary_one (A : Type) (v : Fin 2 → A) :
    boundary A 0 (boundary A 1 (Finsupp.single v 1)) = 0 := by
  simp [boundary, Fin.sum_univ_two]
  have h : (v ∘ Fin.succ) ∘ (Fin.succ : Fin 0 → Fin 1) =
      (v ∘ (1 : Fin 2).succAbove) ∘ Fin.succ := Subsingleton.elim _ _
  rw [h, add_neg_cancel]

theorem linear_ext_one {A : Type} {M : Type} [AddCommMonoid M] [Module ℤ M]
    {f g : (A →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro a z
  rw [show Finsupp.single a z = z • Finsupp.single a (1 : ℤ) by simp,
    map_smul, map_smul, h]

abbrev Center (A : Type) := (k : ℕ) → (Fin (k + 1) → A) → A

noncomputable def subdivisionBy {A : Type} (center : Center A)
    (k : ℕ) : Chain A (k + 1) →ₗ[ℤ] Chain A (k + 1) :=
  Nat.rec (motive := fun k => Chain A (k + 1) →ₗ[ℤ] Chain A (k + 1))
    LinearMap.id (fun k prev => Finsupp.linearCombination ℤ fun v =>
      cone (center (k + 1) v) (k + 1)
        (prev (boundary A (k + 1) (Finsupp.single v 1)))) k

theorem subdivisionBy_single_succ {A : Type} (center : Center A) (k : ℕ) (v : Fin (k + 2) → A) :
    subdivisionBy center (k + 1) (Finsupp.single v 1) =
      cone (center (k + 1) v) (k + 1)
        (subdivisionBy center k (boundary A (k + 1) (Finsupp.single v 1))) := by
  simp [subdivisionBy, Finsupp.linearCombination_single]

theorem subdivisionBy_boundary {A : Type} (center : Center A) (k : ℕ) (c : Chain A (k + 2)) :
    boundary A (k + 1) (subdivisionBy center (k + 1) c) =
      subdivisionBy center k (boundary A (k + 1) c) := by
  induction k with
  | zero =>
    suffices h : (boundary A 1).comp (subdivisionBy center 1) =
        (subdivisionBy center 0).comp (boundary A 1) from LinearMap.congr_fun h c
    apply linear_ext_one
    intro v
    simp only [LinearMap.comp_apply]
    rw [subdivisionBy_single_succ center 0 v]
    change boundary A 1 (cone (center 1 v) 1
      (boundary A 1 (Finsupp.single v 1))) = boundary A 1 (Finsupp.single v 1)
    have h := boundary_cone (center 1 v) 0 (boundary A 1 (Finsupp.single v 1))
    rwa [boundary_one, map_zero, add_zero] at h
  | succ k ih =>
    suffices h : (boundary A (k + 2)).comp (subdivisionBy center (k + 2)) =
        (subdivisionBy center (k + 1)).comp (boundary A (k + 2)) from LinearMap.congr_fun h c
    apply linear_ext_one
    intro v
    simp only [LinearMap.comp_apply, subdivisionBy_single_succ center (k + 1)]
    have h := boundary_cone (center (k + 2) v) (k + 1)
      (subdivisionBy center (k + 1) (boundary A (k + 2) (Finsupp.single v 1)))
    rwa [ih, boundary_sq, map_zero, map_zero, add_zero] at h

noncomputable def vertexMap {A B : Type} (f : A → B) (k : ℕ) :
    Chain A k →ₗ[ℤ] Chain B k :=
  Finsupp.lmapDomain ℤ ℤ (fun v : Fin k → A => f ∘ v)

theorem vertexMap_boundary {A B : Type} (f : A → B) (k : ℕ)
    (c : Chain A (k + 1)) :
    vertexMap f k (boundary A k c) = boundary B k (vertexMap f (k + 1) c) := by
  suffices h : (vertexMap f k).comp (boundary A k) =
      (boundary B k).comp (vertexMap f (k + 1)) from LinearMap.congr_fun h c
  apply linear_ext_one
  intro v
  simp [vertexMap, boundary, Finsupp.linearCombination_single, Function.comp_def]

theorem vertexMap_cone {A B : Type} (f : A → B) (p : A) (k : ℕ)
    (c : Chain A k) :
    vertexMap f (k + 1) (cone p k c) = cone (f p) k (vertexMap f k c) := by
  suffices h : (vertexMap f (k + 1)).comp (cone p k) =
      (cone (f p) k).comp (vertexMap f k) from LinearMap.congr_fun h c
  apply linear_ext_one
  intro v
  simp only [LinearMap.comp_apply, vertexMap, cone, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem map_barycenter {A : Type} [DecidableEq A] (f : E →ₗ[ℝ] F)
    (v : A → E) (s : Finset A) :
    f (barycenter v s) = barycenter (f ∘ v) s := by
  simp [barycenter, Function.comp_def]

theorem vertexMap_subdivisionBy {A B : Type} {ca : Center A} {cb : Center B} (f : A → B)
    (hf : ∀ k v, f (ca k v) = cb k (f ∘ v)) (k : ℕ) (c : Chain A (k + 1)) :
    vertexMap f (k + 1) (subdivisionBy ca k c) =
      subdivisionBy cb k (vertexMap f (k + 1) c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    suffices h : (vertexMap f (k + 2)).comp (subdivisionBy ca (k + 1)) =
        (subdivisionBy cb (k + 1)).comp (vertexMap f (k + 2)) from LinearMap.congr_fun h c
    apply linear_ext_one
    intro v
    simp only [LinearMap.comp_apply, subdivisionBy_single_succ, vertexMap_cone,
      hf, ih, vertexMap_boundary]
    rw [show vertexMap f (k + 2) (Finsupp.single v 1) = Finsupp.single (f ∘ v) 1 by
      simp [vertexMap], subdivisionBy_single_succ]

noncomputable abbrev subdivision (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  subdivisionBy (fun (_ : ℕ) (v : Fin (_ + 1) → E) => barycenter v Finset.univ) k

end OrderedSimplex

namespace OrderedSimplex

open Metric

theorem mem_support_finsetSum {A I : Type} {s : Finset I} {f : I → A →₀ ℤ}
    {a : A} (h : a ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, a ∈ (f i).support := by
  classical
  by_contra hn
  push_neg at hn
  apply (Finsupp.mem_support_iff.mp h)
  rw [Finsupp.finset_sum_apply]
  exact Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.mp (hn i hi)

theorem support_subdivision_succ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {v w : Fin (k + 2) → E}
    (h : w ∈ (subdivision E (k + 1) (Finsupp.single v 1)).support) :
    ∃ (i : Fin (k + 2)) (u : Fin (k + 1) → E),
      u ∈ (subdivision E k (Finsupp.single (v ∘ i.succAbove) 1)).support ∧
      w = Fin.cons (barycenter v Finset.univ) u := by
  classical
  let p := barycenter v Finset.univ
  let c := subdivision E k (boundary E (k + 1) (Finsupp.single v 1))
  have he : subdivision E (k + 1) (Finsupp.single v 1) = cone p (k + 1) c :=
    subdivisionBy_single_succ (fun _ v => barycenter v Finset.univ) k v
  have hs : w ∈ (cone p (k + 1) c).support := he ▸ h
  have hdom : w ∈ (Finsupp.mapDomain (Fin.cons p) c).support := hs
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hdom)
  have hbd : boundary E (k + 1) (Finsupp.single v 1) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • Finsupp.single (v ∘ i.succAbove) 1 := by
    simp only [boundary, Finsupp.linearCombination_single, one_smul]
  have hsum : c = ∑ i : Fin (k + 2),
      (-1 : ℤ) ^ i.val • subdivision E k (Finsupp.single (v ∘ i.succAbove) 1) := by
    change subdivision E k (boundary E (k + 1) (Finsupp.single v 1)) = _
    rw [hbd, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _
  rw [hsum] at hu
  obtain ⟨i, _, hi⟩ := mem_support_finsetSum hu
  exact ⟨i, u, Finsupp.support_smul hi, rfl⟩

theorem barycenter_univ_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {C : Set E} (hC : Convex ℝ C) (v : Fin (k + 1) → E)
    (hv : ∀ i, v i ∈ C) :
    barycenter v Finset.univ ∈ C := by
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [barycenter, Finset.card_univ, Fintype.card_fin, Finset.smul_sum]
  apply hC.sum_mem (fun _ _ => inv_nonneg.mpr hk.le) _ (fun i _ => hv i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hk.ne']

theorem subdivision_vertices_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {C : Set E} (hC : Convex ℝ C) {v w : Fin (k + 1) → E}
    (hv : ∀ i, v i ∈ C)
    (hw : w ∈ (subdivision E k (Finsupp.single v 1)).support) :
    ∀ i, w i ∈ C := by
  induction k with
  | zero =>
    have h : w = v := by simpa [subdivisionBy] using hw
    exact h.symm ▸ hv
  | succ k ih =>
    obtain ⟨i, u, hu, rfl⟩ := support_subdivision_succ hw
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using barycenter_univ_mem hC v hv
    · simpa using ih (fun i' => hv (i.succAbove i')) hu j

theorem barycenter_univ_dist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k m : ℕ} (hm : k + 1 ≤ m) (v : Fin (k + 1) → E) (i : Fin (k + 1))
    {D : ℝ} (hD : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (v i) (barycenter v Finset.univ) ≤ (1 - (m : ℝ)⁻¹) * D := by
  have h := barycenter_mesh_bound v (s := {i}) (t := Finset.univ)
    (Finset.singleton_nonempty i) (Finset.subset_univ _) (by simpa using hm)
    (D := D) (fun i _ j _ => by simpa only [dist_eq_norm] using hD i j)
  simpa [dist_eq_norm, barycenter] using h

theorem subdivision_mesh {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k m : ℕ) (hm : k + 1 ≤ m) {D : ℝ} (hD0 : 0 ≤ D)
    {v w : Fin (k + 1) → E} (hD : ∀ i j, dist (v i) (v j) ≤ D)
    (hw : w ∈ (subdivision E k (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ (1 - (m : ℝ)⁻¹) * D := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hpos : 0 ≤ (1 - (m : ℝ)⁻¹) * D :=
    mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hm')) hD0
  induction k with
  | zero =>
    intro i j
    rw [@Subsingleton.elim (Fin 1) inferInstance i j, dist_self]
    exact hpos
  | succ k ih =>
    obtain ⟨i, u, hu, rfl⟩ := support_subdivision_succ hw
    let C := closedBall (barycenter v Finset.univ) ((1 - (m : ℝ)⁻¹) * D)
    have huv : ∀ j, u j ∈ C :=
      subdivision_vertices_mem k (convex_closedBall _ _)
        (fun j => barycenter_univ_dist hm v (i.succAbove j) hD) hu
    intro j l
    refine Fin.cases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hpos
      · simpa [C, dist_comm] using huv l
    · refine Fin.cases ?_ (fun l => ?_) l
      · simpa [C] using huv j
      · simpa using ih (by omega) (fun j l => hD (i.succAbove j) (i.succAbove l)) hu j l

theorem affineSimplex_dist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {v : Fin k → E} {D : ℝ}
    (hD : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : stdSimplex ℝ (Fin k)) :
    dist (affineSimplex v x) (affineSimplex v y) ≤ D := by
  apply affineSimplex_mem (convex_closedBall _ _) _ x
  intro i
  rw [mem_closedBall, dist_comm]
  exact affineSimplex_mem (convex_closedBall _ _) (fun j => hD j i) y

end OrderedSimplex

namespace SingularSubdivision

open CategoryTheory Simplicial Opposite OrderedSimplex Metric

abbrev Δr (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

abbrev Simplex (X : TopCat.{0}) (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌

noncomputable def asMap {X : TopCat.{0}} {n : ℕ} (s : Simplex X n) : C(Δr n, X) :=
  s.down.hom.comp ⟨_, (Homeomorph.ulift.symm : Δr n ≃ₜ ULift (Δr n)).continuous⟩

noncomputable def ofMap {X : TopCat.{0}} {n : ℕ} (s : C(Δr n, X)) : Simplex X n :=
  ⟨TopCat.ofHom (s.comp ⟨_, (Homeomorph.ulift : ULift (Δr n) ≃ₜ Δr n).continuous⟩)⟩

@[simp] theorem asMap_ofMap {X : TopCat.{0}} {n : ℕ} (s : C(Δr n, X)) :
    asMap (ofMap s) = s := by
  ext x
  rfl

@[simp] theorem ofMap_asMap {X : TopCat.{0}} {n : ℕ} (s : Simplex X n) :
    ofMap (asMap s) = s := by
  apply ULift.ext
  change (_ : SimplexCategory.toTop.obj ⦋n⦌ ⟶ X) = _
  ext x
  rfl

noncomputable def affineStd {k n : ℕ} (v : Fin (k + 1) → Δr n) : C(Δr k, Δr n) where
  toFun x := ⟨affineSimplex (Subtype.val ∘ v) x,
    affineSimplex_mem (convex_stdSimplex _ _) (fun i => (v i).property) x⟩
  continuous_toFun := (affineSimplex _).continuous.subtype_mk _

@[simp] theorem affineStd_vertex {k n : ℕ} (v : Fin (k + 1) → Δr n) (i : Fin (k + 1)) :
    affineStd v (stdSimplex.vertex i) = v i := by
  classical
  apply Subtype.ext
  change (∑ j, (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) j • (v j).val) = (v i).val
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem affineStd_precomp {k l n : ℕ} (v : Fin (k + 1) → Δr n)
    (f : Fin (l + 1) → Fin (k + 1)) (x : Δr l) :
    affineStd v (stdSimplex.map f x) = affineStd (v ∘ f) x := by
  apply Subtype.ext
  change (∑ j, (FunOnFinite.linearMap ℝ ℝ f x.val) j • (v j).val) =
    ∑ i, x.val i • (v (f i)).val
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ f (fun i => x.val i • (v (f i)).val)]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem affineStd_postcomp {k m n : ℕ} (v : Fin (k + 1) → Δr m)
    (f : Fin (m + 1) → Fin (n + 1)) (x : Δr k) :
    stdSimplex.map f (affineStd v x) = affineStd (stdSimplex.map f ∘ v) x := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (∑ i, x.val i • (v i).val) = _
  simp only [map_sum, map_smul]
  rfl

@[simp] theorem affineStd_vertices (n : ℕ) :
    affineStd (stdSimplex.vertex : Fin (n + 1) → Δr n) = ContinuousMap.id (Δr n) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext i
  change (∑ j, x.val j • Pi.single j (1 : ℝ)) i = x.val i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj.symm]
  · simp

theorem face_apply {X : TopCat.{0}} {n : ℕ} (s : Simplex X (n + 1))
    (i : Fin (n + 2)) (x : Δr n) :
    asMap ((TopCat.toSSet.obj X).δ i s) x =
      asMap s (stdSimplex.map i.succAbove x) := rfl

theorem postcomp_apply {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (s : Simplex X n) (x : Δr n) :
    asMap ((TopCat.toSSet.map f).app (op ⦋n⦌) s) x = f (asMap s x) := rfl

noncomputable def simplexCenter (n : ℕ) : Center (Δr n) :=
  fun _ v => ⟨barycenter (Subtype.val ∘ v) Finset.univ,
    barycenter_univ_mem (convex_stdSimplex _ _) _ (fun i => (v i).property)⟩

theorem simplexCenter_map {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (k : ℕ) (v : Fin (k + 1) → Δr m) :
    stdSimplex.map f (simplexCenter m k v) = simplexCenter n k (stdSimplex.map f ∘ v) :=
  Subtype.ext (map_barycenter (FunOnFinite.linearMap ℝ ℝ f) (Subtype.val ∘ v) _)

noncomputable def refinement {A : Type} (center : Center A) (n l : ℕ) :
    Chain A (n + 1) →ₗ[ℤ] Chain A (n + 1) :=
  Nat.rec LinearMap.id (fun _ L => (subdivisionBy center n).comp L) l

theorem refinement_boundary {A : Type} (center : Center A) (n l : ℕ)
    (c : Chain A (n + 2)) :
    boundary A (n + 1) (refinement center (n + 1) l c) =
      refinement center n l (boundary A (n + 1) c) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change boundary A (n + 1) (subdivisionBy center (n + 1) (refinement center (n + 1) l c)) =
      subdivisionBy center n (refinement center n l (boundary A (n + 1) c))
    rw [subdivisionBy_boundary, ih]

theorem refinement_vertexMap {A B : Type} {ca : Center A} {cb : Center B} (f : A → B)
    (hf : ∀ k v, f (ca k v) = cb k (f ∘ v)) (n l : ℕ) (c : Chain A (n + 1)) :
    vertexMap f (n + 1) (refinement ca n l c) =
      refinement cb n l (vertexMap f (n + 1) c) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change vertexMap f (n + 1) (subdivisionBy ca n (refinement ca n l c)) =
      subdivisionBy cb n (refinement cb n l (vertexMap f (n + 1) c))
    rw [vertexMap_subdivisionBy f hf, ih]

noncomputable def realize {X : TopCat.{0}} {n k : ℕ} (s : Simplex X n) :
    Chain (Δr n) (k + 1) →ₗ[ℤ] (Simplex X k →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ fun v => ofMap ((asMap s).comp (affineStd v))

theorem realize_boundary {X : TopCat.{0}} {n k : ℕ} (s : Simplex X n)
    (c : Chain (Δr n) (k + 2)) :
    basisBoundary (TopCat.toSSet.obj X) k (realize s c) =
      realize s (boundary (Δr n) (k + 1) c) := by
  suffices h : (basisBoundary (TopCat.toSSet.obj X) k).comp (realize s) =
      (realize s).comp (boundary (Δr n) (k + 1)) from LinearMap.congr_fun h c
  apply linear_ext_one
  intro v
  simp only [realize, boundary, basisBoundary, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul, map_sum]
  change (∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • Finsupp.single
    ((TopCat.toSSet.obj X).δ i (ofMap ((asMap s).comp (affineStd v)))) 1) =
    ∑ i : Fin (k + 2), Finsupp.lmapDomain ℤ ℤ
      (fun v => ofMap ((asMap s).comp (affineStd v)))
      ((-1 : ℤ) ^ i.val • Finsupp.single (v ∘ i.succAbove) 1)
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_zsmul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 2
  rw [← ofMap_asMap ((TopCat.toSSet.obj X).δ i _)]
  congr 1
  ext x
  rw [face_apply, asMap_ofMap, ContinuousMap.comp_apply, ContinuousMap.comp_apply, affineStd_precomp]

theorem realize_face {X : TopCat.{0}} {n k : ℕ} (s : Simplex X (n + 1)) (i : Fin (n + 2))
    (c : Chain (Δr n) (k + 1)) :
    realize ((TopCat.toSSet.obj X).δ i s) c =
      realize s (vertexMap (stdSimplex.map i.succAbove) (k + 1) c) := by
  suffices h : realize ((TopCat.toSSet.obj X).δ i s) =
      (realize s).comp (vertexMap (stdSimplex.map i.succAbove) (k + 1)) from LinearMap.congr_fun h c
  apply linear_ext_one
  intro v
  simp only [realize, vertexMap, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  congr 2
  ext x
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, face_apply, affineStd_postcomp]

noncomputable def singularRefinement (X : TopCat.{0}) (n l : ℕ) :
    (Simplex X n →₀ ℤ) →ₗ[ℤ] (Simplex X n →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun s =>
    realize s (refinement (simplexCenter n) n l (Finsupp.single stdSimplex.vertex 1))

theorem singularRefinement_boundary (X : TopCat.{0}) (n l : ℕ)
    (c : Simplex X (n + 1) →₀ ℤ) :
    basisBoundary (TopCat.toSSet.obj X) n (singularRefinement X (n + 1) l c) =
      singularRefinement X n l (basisBoundary (TopCat.toSSet.obj X) n c) := by
  suffices h : (basisBoundary (TopCat.toSSet.obj X) n).comp (singularRefinement X (n + 1) l) =
      (singularRefinement X n l).comp (basisBoundary (TopCat.toSSet.obj X) n)
    from LinearMap.congr_fun h c
  apply linear_ext_one
  intro s
  simp only [LinearMap.comp_apply, singularRefinement, Finsupp.linearCombination_single,
    one_smul, realize_boundary, refinement_boundary]
  have hbd : boundary (Δr (n + 1)) (n + 1) (Finsupp.single stdSimplex.vertex 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single
        (stdSimplex.vertex ∘ i.succAbove) 1 := by
    simp only [boundary, Finsupp.linearCombination_single, one_smul]
  rw [hbd]
  simp only [basisBoundary, Finsupp.linearCombination_single, one_smul, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [realize_face, refinement_vertexMap _ (simplexCenter_map _)]
  have hvertex : stdSimplex.map i.succAbove ∘
      (stdSimplex.vertex : Fin (n + 1) → Δr n) = stdSimplex.vertex ∘ i.succAbove := by
    funext j
    exact stdSimplex.map_vertex _ _
  simp [vertexMap, hvertex]

end SingularSubdivision

namespace OrderedSimplex

theorem mem_support_linear {A B : Type} (L : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ))
    (c : A →₀ ℤ) {b : B} (hb : b ∈ (L c).support) :
    ∃ a ∈ c.support, b ∈ (L (Finsupp.single a 1)).support := by
  classical
  have h : L = Finsupp.linearCombination ℤ (fun a => L (Finsupp.single a 1)) := by
    apply linear_ext_one
    intro a
    simp
  rw [h, Finsupp.linearCombination_apply] at hb
  obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hb)
  exact ⟨a, ha, Finsupp.support_smul hb⟩

end OrderedSimplex

namespace SingularSubdivision

open CategoryTheory Simplicial Opposite OrderedSimplex Metric Filter Topology

theorem refinement_mesh {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n l : ℕ) {D : ℝ} (hD : 0 ≤ D) {v w : Fin (n + 1) → E}
    (hdiam : ∀ i j, dist (v i) (v j) ≤ D)
    (hw : w ∈ (refinement (fun _ u => barycenter u Finset.univ) n l
      (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ (1 - (↑(n + 1) : ℝ)⁻¹) ^ l * D := by
  induction l generalizing w with
  | zero =>
    have h : w = v := by simpa [refinement] using hw
    simpa [h] using hdiam
  | succ l ih =>
    obtain ⟨u, hu, hw⟩ := mem_support_linear (subdivision E n) _ hw
    have hq : 0 ≤ 1 - (↑(n + 1) : ℝ)⁻¹ := by
      apply sub_nonneg.mpr
      apply inv_le_one_of_one_le₀
      exact_mod_cast (show 1 ≤ n + 1 by omega)
    intro i j
    have h := subdivision_mesh n (n + 1) le_rfl (mul_nonneg (pow_nonneg hq _) hD)
      (ih hu) hw i j
    simpa only [pow_succ', mul_assoc] using h

theorem simplex_refinement_mesh (n l : ℕ) {D : ℝ} (hD : 0 ≤ D)
    {v w : Fin (n + 1) → Δr n}
    (hdiam : ∀ i j, dist (v i) (v j) ≤ D)
    (hw : w ∈ (refinement (simplexCenter n) n l (Finsupp.single v 1)).support)
    (x y : Δr n) :
    dist (affineStd w x) (affineStd w y) ≤ (1 - (↑(n + 1) : ℝ)⁻¹) ^ l * D := by
  let L : Δr n → (Fin (n + 1) → ℝ) := Subtype.val
  let c := refinement (simplexCenter n) n l (Finsupp.single v 1)
  have hL : Function.Injective (fun t : Fin (n + 1) → Δr n => L ∘ t) :=
    fun a b hab => funext fun i => Subtype.ext (congrFun hab i)
  have hmap : L ∘ w ∈ (vertexMap L (n + 1) c).support := by
    rw [Finsupp.mem_support_iff]
    change Finsupp.mapDomain (fun t => L ∘ t) c (L ∘ w) ≠ 0
    rw [Finsupp.mapDomain_apply hL]
    exact Finsupp.mem_support_iff.mp hw
  have hc : vertexMap L (n + 1) c =
      refinement (fun _ u => barycenter u Finset.univ) n l
        (Finsupp.single (L ∘ v) 1) := by
    change vertexMap L (n + 1) (refinement (simplexCenter n) n l (Finsupp.single v 1)) = _
    rw [refinement_vertexMap (cb := fun _ u => barycenter u Finset.univ) L (fun _ _ => rfl)]
    simp [vertexMap]
  rw [hc] at hmap
  exact affineSimplex_dist (refinement_mesh n l hD hdiam hmap) x y

theorem eventually_small_single {X : Type} [MetricSpace X] {n : ℕ}
    (s : Simplex (TopCat.of X) n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ t ∈
      (singularRefinement (TopCat.of X) n l (Finsupp.single s 1)).support,
      ∀ x y, dist (asMap t x) (asMap t y) < ε := by
  letI : CompactSpace (Δr n) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)
  have hUC := CompactSpace.uniformContinuous_of_continuous (asMap s).continuous
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuous_iff.mp hUC ε hε
  let q := 1 - (↑(n + 1) : ℝ)⁻¹
  have hn : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hq0 : 0 ≤ q := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn)
  have hq1 : q < 1 := sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans_le hn))
  let v : Fin (n + 1) → Δr n := stdSimplex.vertex
  obtain ⟨D, hD⟩ := (Metric.isBounded_iff.1 (Set.finite_range v).isBounded)
  have hv (i j : Fin (n + 1)) : dist (v i) (v j) ≤ D :=
    hD (Set.mem_range_self i) (Set.mem_range_self j)
  have hD0 : 0 ≤ D := by simpa using hv 0 0
  have hlim : Tendsto (fun l : ℕ => q ^ l * D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const D
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with l hl
  intro t ht x y
  classical
  change t ∈ (singularRefinement (TopCat.of X) n l (Finsupp.single s 1)).support at ht
  simp only [singularRefinement, Finsupp.linearCombination_single, one_smul, realize,
    Finsupp.lmapDomain_apply] at ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  simp only [asMap_ofMap, ContinuousMap.comp_apply]
  exact hUC ((simplex_refinement_mesh n l hD0 hv hw x y).trans_lt hl)

theorem eventually_small {X : Type} [MetricSpace X] {n : ℕ}
    (c : Simplex (TopCat.of X) n →₀ ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ t ∈ (singularRefinement (TopCat.of X) n l c).support,
      ∀ x y, dist (asMap t x) (asMap t y) < ε := by
  have h : ∀ s ∈ c.support, ∀ᶠ l : ℕ in atTop, ∀ t ∈
      (singularRefinement (TopCat.of X) n l (Finsupp.single s 1)).support,
      ∀ x y, dist (asMap t x) (asMap t y) < ε :=
    fun s _ => eventually_small_single s hε
  filter_upwards [(eventually_all_finset c.support).2 h] with l hl
  intro t ht
  obtain ⟨s, hs, ht⟩ := mem_support_linear (singularRefinement (TopCat.of X) n l) c ht
  exact hl s hs t ht

end SingularSubdivision

namespace SimplexColoring

open OrderedSimplex SingularSubdivision Metric
open CategoryTheory Simplicial Opposite Filter

noncomputable def fullWeight {m : ℕ} (v : Fin m → Fin m) : ℤ :=
  (Matrix.of fun i j : Fin m => if v j = i then (1 : ℤ) else 0).det

theorem fullWeight_id (m : ℕ) : fullWeight (id : Fin m → Fin m) = 1 := by
  have h : (Matrix.of fun i j : Fin m => if j = i then (1 : ℤ) else 0) = 1 := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  simp [fullWeight, h]

theorem fullWeight_boundary {m : ℕ} (v : Fin (m + 1) → Fin (m + 1)) :
    fullWeight v =
      ∑ i : Fin (m + 1), (-1 : ℤ) ^ i.val * colorWeight (v ∘ i.succAbove) := by
  classical
  by_cases h : Function.Surjective v
  · have hinj := Finite.injective_iff_surjective.mpr h
    obtain ⟨p, hp⟩ := h 0
    unfold fullWeight
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single p, Finset.sum_eq_single p]
    · simp [colorWeight, Matrix.submatrix, hp, Function.comp_def]
    · intro i hi hip
      have hne : v i ≠ 0 := fun hzi => hip (hinj (hzi.trans hp.symm))
      obtain ⟨a, ha⟩ := Fin.exists_succ_eq.mpr hne
      have hzero : colorWeight (v ∘ i.succAbove) = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero a
        intro j
        change (if v (i.succAbove j) = a.succ then (1 : ℤ) else 0) = 0
        have hn : v (i.succAbove j) ≠ a.succ := by
          intro hh
          exact i.succAbove_ne j (hinj (hh.trans ha))
        simp [hn]
      simp [hzero]
    · simp
    · intro i hi hip
      simp [show v i ≠ 0 from fun hz => hip (hinj (hz.trans hp.symm))]
    · simp
  · have hnot : ¬ Function.Injective v := fun h' => h (Finite.injective_iff_surjective.mp h')
    obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hnot
    have hz : fullWeight v = 0 := Matrix.det_zero_of_column_eq hne (fun r => by simp [he])
    rw [hz, colorWeight_boundary_zero v h]

theorem colorWeight_missing {m : ℕ} (v : Fin m → Fin (m + 1)) (k : Fin m)
    (h : ∀ j, v j ≠ k.succ) : colorWeight v = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero k
  intro j
  simp [h j]

noncomputable def fullEvaluation (m : ℕ) :
    Chain (Fin m) m →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fullWeight

theorem fullEvaluation_boundary {m : ℕ} (c : Chain (Fin (m + 1)) (m + 1)) :
    fullEvaluation (m + 1) c =
      colorEvaluation m (boundary (Fin (m + 1)) m c) := by
  suffices h : fullEvaluation (m + 1) =
      (colorEvaluation m).comp (boundary (Fin (m + 1)) m) from LinearMap.congr_fun h c
  apply linear_ext_one
  intro v
  simp only [fullEvaluation, colorEvaluation, boundary, LinearMap.comp_apply,
    Finsupp.linearCombination_single, one_smul, map_sum]
  rw [fullWeight_boundary]
  apply Finset.sum_congr rfl
  intro i hi
  simp [zsmul_eq_mul]

theorem colorEvaluation_succ {m : ℕ} (c : Chain (Fin m) m) :
    colorEvaluation m (vertexMap Fin.succ m c) = fullEvaluation m c := by
  suffices h : (colorEvaluation m).comp (vertexMap Fin.succ m) = fullEvaluation m
    from LinearMap.congr_fun h c
  apply linear_ext_one
  intro v
  simp [LinearMap.comp_apply, fullEvaluation, colorEvaluation, vertexMap, colorWeight,
    fullWeight, Function.comp_def]

theorem linear_vanish_on_support {A : Type} (F : (A →₀ ℤ) →ₗ[ℤ] ℤ)
    (c : A →₀ ℤ) (h : ∀ a ∈ c.support, F (Finsupp.single a 1) = 0) : F c = 0 := by
  have e : F = Finsupp.linearCombination ℤ (fun a => F (Finsupp.single a 1)) := by
    apply linear_ext_one
    intro a
    simp
  rw [e, Finsupp.linearCombination_apply]
  exact Finset.sum_eq_zero fun a ha => by simp [h a ha]

theorem vertexMap_comp {A B C : Type} (g : B → C) (f : A → B) (m : ℕ)
    (c : Chain A m) :
    vertexMap g m (vertexMap f m c) = vertexMap (g ∘ f) m c := by
  suffices h : (vertexMap g m).comp (vertexMap f m) = vertexMap (g ∘ f) m
    from LinearMap.congr_fun h c
  apply linear_ext_one
  intro v
  simp [vertexMap, LinearMap.comp_apply, Function.comp_def]

theorem simplex_map_coord_outside {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (x : Δr m) (i : Fin (n + 1)) (hi : i ∉ Set.range f) :
    (stdSimplex.map f x).val i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ f x.val i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  have h : ∀ j, f j ≠ i := fun j hj => hi ⟨j, hj⟩
  simp [h]

theorem simplex_map_coord_inside {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (hf : Function.Injective f) (x : Δr m) (i : Fin (m + 1)) :
    (stdSimplex.map f x).val (f i) = x.val i := by
  change FunOnFinite.linearMap ℝ ℝ f x.val (f i) = x.val i
  rw [FunOnFinite.linearMap_apply_apply]
  have he : Finset.univ.filter (fun j => f j = f i) = {i} := by
    ext j
    simp [hf.eq_iff]
  rw [he, Finset.sum_singleton]

theorem refinement_fullWeight (n l : ℕ) (color : Δr n → Fin (n + 1))
    (hc : ∀ x : Δr n, x.val (color x) ≠ 0) :
    fullEvaluation (n + 1)
      (vertexMap color (n + 1)
        (refinement (simplexCenter n) n l (Finsupp.single stdSimplex.vertex 1))) = 1 := by
  classical
  induction n with
  | zero =>
    have h : color ∘ (stdSimplex.vertex : Fin 1 → Δr 0) = id := by
      funext i
      exact @Subsingleton.elim (Fin 1) inferInstance _ _
    have href : refinement (simplexCenter 0) 0 l = LinearMap.id := by
      clear hc
      induction l with
      | zero => rfl
      | succ l ih =>
        change (LinearMap.id : Chain (Δr 0) 1 →ₗ[ℤ] _) ∘ₗ
          refinement (simplexCenter 0) 0 l = _
        rw [ih, LinearMap.id_comp]
    rw [href]
    simp [vertexMap, fullEvaluation, h, fullWeight_id]
  | succ n ih =>
    rw [fullEvaluation_boundary, ← vertexMap_boundary, refinement_boundary]
    simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum, map_zsmul]
    rw [Finset.sum_eq_single (0 : Fin (n + 2))]
    · simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero]
      let f : Δr n → Δr (n + 1) := stdSimplex.map Fin.succ
      have hz (x : Δr n) : color (f x) ≠ 0 := by
        intro h
        apply hc (f x)
        rw [h]
        exact simplex_map_coord_outside Fin.succ x 0 (by simp)
      let c' (x : Δr n) : Fin (n + 1) := (color (f x)).pred (hz x)
      have hcc : color ∘ f = Fin.succ ∘ c' := by
        funext x
        exact (Fin.succ_pred _ _).symm
      have h' (x : Δr n) : x.val (c' x) ≠ 0 := by
        have he := simplex_map_coord_inside Fin.succ (Fin.succ_injective _) x (c' x)
        change (f x).val ((c' x).succ) = _ at he
        change x.val (c' x) ≠ 0
        rw [← he, ← show (color ∘ f) x = (c' x).succ from congrFun hcc x]
        exact hc (f x)
      let c := refinement (simplexCenter n) n l (Finsupp.single stdSimplex.vertex 1)
      have hpush : vertexMap f (n + 1) c =
          refinement (simplexCenter (n + 1)) n l
            (Finsupp.single (stdSimplex.vertex ∘ Fin.succ) 1) := by
        change vertexMap f (n + 1)
          (refinement (simplexCenter n) n l (Finsupp.single stdSimplex.vertex 1)) = _
        rw [refinement_vertexMap f (simplexCenter_map Fin.succ)]
        have hv : f ∘ (stdSimplex.vertex : Fin (n + 1) → Δr n) =
            stdSimplex.vertex ∘ Fin.succ := by
          funext i
          exact stdSimplex.map_vertex _ _
        simp [vertexMap, hv]
      rw [← hpush, vertexMap_comp, hcc, ← vertexMap_comp, colorEvaluation_succ]
      exact ih c' h'
    · intro i hi hne
      let f : Δr n → Δr (n + 1) := stdSimplex.map i.succAbove
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne
      let c := refinement (simplexCenter n) n l (Finsupp.single stdSimplex.vertex 1)
      have hpush : vertexMap f (n + 1) c =
          refinement (simplexCenter (n + 1)) n l
            (Finsupp.single (stdSimplex.vertex ∘ i.succAbove) 1) := by
        change vertexMap f (n + 1)
          (refinement (simplexCenter n) n l (Finsupp.single stdSimplex.vertex 1)) = _
        rw [refinement_vertexMap f (simplexCenter_map i.succAbove)]
        have hv : f ∘ (stdSimplex.vertex : Fin (n + 1) → Δr n) =
            stdSimplex.vertex ∘ i.succAbove := by
          funext a
          exact stdSimplex.map_vertex _ _
        simp [vertexMap, hv]
      rw [← hpush, vertexMap_comp]
      suffices hz : colorEvaluation (n + 1) (vertexMap (color ∘ f) (n + 1) c) = 0 by
        rw [hz, smul_zero]
      apply linear_vanish_on_support ((colorEvaluation (n + 1)).comp
        (vertexMap (color ∘ f) (n + 1))) c
      intro u hu
      simp only [LinearMap.comp_apply, colorEvaluation, vertexMap, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]
      apply colorWeight_missing _ j
      intro a ha
      have he : color (f (u a)) = i := ha.trans hj
      apply hc (f (u a))
      rw [he]
      exact simplex_map_coord_outside i.succAbove (u a) i (by
        rintro ⟨b, hb⟩
        exact i.succAbove_ne b hb)
    · simp

end SimplexColoring

namespace SimplexColoring

open OrderedSimplex SingularSubdivision Metric
open CategoryTheory Simplicial Opposite Filter

abbrev SimplexSphere := {x : Δr 4 // ∃ i, x.val i = 0}

noncomputable def sphereColor (x : SimplexSphere) : Fin 5 :=
  (Finset.exists_max_image Finset.univ x.val.val Finset.univ_nonempty).choose

theorem sphereColor_max (x : SimplexSphere) (i : Fin 5) :
    x.val.val i ≤ x.val.val (sphereColor x) :=
  (Finset.exists_max_image Finset.univ x.val.val Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ _)

theorem sphereColor_ge (x : SimplexSphere) : 1 / 5 ≤ x.val.val (sphereColor x) := by
  have h := Finset.sum_le_sum fun (i : Fin 5) (_ : i ∈ Finset.univ) => sphereColor_max x i
  rw [x.val.property.2] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h
  linarith

theorem sphereColor_ne_of_dist (x y : SimplexSphere) (i : Fin 5)
    (hi : x.val.val i = 0) (hxy : dist y x < 1 / 5) :
    sphereColor y ≠ i := by
  intro h
  have hc := norm_le_pi_norm (y.val.val - x.val.val) i
  have hdist : ‖y.val.val - x.val.val‖ = dist y x := (dist_eq_norm y.val.val x.val.val).symm
  rw [hdist] at hc
  change ‖y.val.val i - x.val.val i‖ ≤ dist y x at hc
  rw [hi, sub_zero, Real.norm_eq_abs, abs_of_nonneg (y.val.property.1 i)] at hc
  have hge := sphereColor_ge y
  rw [h] at hge
  linarith

noncomputable def paint (n : ℕ) :
    (Simplex (TopCat.of SimplexSphere) n →₀ ℤ) →ₗ[ℤ] Chain (Fin 5) (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ fun s i => sphereColor (asMap s (stdSimplex.vertex i))

theorem paint_boundary (n : ℕ) (c : Simplex (TopCat.of SimplexSphere) (n + 1) →₀ ℤ) :
    paint n (basisBoundary (TopCat.toSSet.obj (TopCat.of SimplexSphere)) n c) =
      boundary (Fin 5) (n + 1) (paint (n + 1) c) := by
  suffices h : (paint n).comp (basisBoundary (TopCat.toSSet.obj (TopCat.of SimplexSphere)) n) =
      (boundary (Fin 5) (n + 1)).comp (paint (n + 1)) from LinearMap.congr_fun h c
  apply linear_ext_one
  intro s
  simp only [boundary, basisBoundary, LinearMap.comp_apply, Finsupp.linearCombination_single,
    one_smul, map_sum, map_zsmul]
  simp only [paint, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    boundary, Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i hi
  congr 2
  funext j
  rw [face_apply, stdSimplex.map_vertex]
  rfl

theorem paint_realize {m k : ℕ} (s : Simplex (TopCat.of SimplexSphere) m)
    (c : Chain (Δr m) (k + 1)) :
    paint k (realize s c) = vertexMap (sphereColor ∘ asMap s) (k + 1) c := by
  suffices h : (paint k).comp (realize s) = vertexMap (sphereColor ∘ asMap s) (k + 1)
    from LinearMap.congr_fun h c
  apply linear_ext_one
  intro v
  simp only [paint, realize, vertexMap, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, asMap_ofMap, ContinuousMap.comp_apply, affineStd_vertex]
  rfl

noncomputable def facet : C(Δr 3, SimplexSphere) :=
  ⟨fun x => ⟨stdSimplex.map Fin.succ x, ⟨0, simplex_map_coord_outside Fin.succ x 0 (by simp)⟩⟩,
    (stdSimplex.continuous_map Fin.succ).subtype_mk _⟩

noncomputable def sphereEvaluation :
    (Simplex (TopCat.of SimplexSphere) 3 →₀ ℤ) →ₗ[ℤ] ℤ :=
  (colorEvaluation 4).comp (paint 3)

theorem evaluation_refined_facet (l : ℕ) :
    sphereEvaluation (singularRefinement (TopCat.of SimplexSphere) 3 l
      (Finsupp.single (ofMap facet) 1)) = 1 := by
  simp only [sphereEvaluation, LinearMap.comp_apply, singularRefinement,
    Finsupp.linearCombination_single, one_smul, paint_realize, asMap_ofMap]
  have hz (x : Δr 3) : sphereColor (facet x) ≠ 0 := by
    intro h
    have he := sphereColor_ge (facet x)
    rw [h] at he
    have hh : (facet x).val.val 0 = 0 := simplex_map_coord_outside Fin.succ x 0 (by simp)
    linarith
  let c (x : Δr 3) : Fin 4 := (sphereColor (facet x)).pred (hz x)
  have he : sphereColor ∘ facet = Fin.succ ∘ c := by
    funext x
    exact (Fin.succ_pred _ _).symm
  rw [he, ← vertexMap_comp, colorEvaluation_succ]
  apply refinement_fullWeight
  intro x hx
  have hm := sphereColor_ge (facet x)
  rw [show sphereColor (facet x) = (c x).succ from congrFun he x] at hm
  have hi := simplex_map_coord_inside Fin.succ (Fin.succ_injective _) x (c x)
  change (facet x).val.val (c x).succ = _ at hi
  linarith

theorem evaluation_small_boundary (b : Simplex (TopCat.of SimplexSphere) 4 →₀ ℤ)
    (hb : ∀ t ∈ b.support, ∀ x y, dist (asMap t x) (asMap t y) < 1 / 5) :
    sphereEvaluation (basisBoundary (TopCat.toSSet.obj (TopCat.of SimplexSphere)) 3 b) = 0 := by
  simp only [sphereEvaluation, LinearMap.comp_apply, paint_boundary]
  apply linear_vanish_on_support ((colorEvaluation 4).comp
    ((boundary (Fin 5) 4).comp (paint 4))) b
  intro t ht
  simp only [LinearMap.comp_apply, paint, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  apply colorEvaluation_boundary_single
  obtain ⟨i, hi⟩ := (asMap t (stdSimplex.vertex 0)).property
  intro hs
  obtain ⟨j, hj⟩ := hs i
  exact sphereColor_ne_of_dist _ _ i hi (hb t ht _ _) hj

def OffFacet (x : SimplexSphere) : Prop := ∃ i : Fin 4, x.val.val i.succ = 0

theorem evaluation_small_offFacet (c : Simplex (TopCat.of SimplexSphere) 3 →₀ ℤ)
    (hsmall : ∀ t ∈ c.support, ∀ x y, dist (asMap t x) (asMap t y) < 1 / 5)
    (hoff : ∀ t ∈ c.support, ∀ x, OffFacet (asMap t x)) :
    sphereEvaluation c = 0 := by
  apply linear_vanish_on_support sphereEvaluation c
  intro t ht
  simp only [sphereEvaluation, paint, colorEvaluation, LinearMap.comp_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]
  obtain ⟨i, hi⟩ := hoff t ht (stdSimplex.vertex 0)
  apply colorWeight_missing _ i
  intro j
  exact sphereColor_ne_of_dist _ _ _ hi (hsmall t ht _ _)

theorem refinement_offFacet (c : Simplex (TopCat.of SimplexSphere) 3 →₀ ℤ) (l : ℕ)
    (hoff : ∀ t ∈ c.support, ∀ x, OffFacet (asMap t x)) :
    ∀ t ∈ (singularRefinement (TopCat.of SimplexSphere) 3 l c).support,
      ∀ x, OffFacet (asMap t x) := by
  classical
  intro t ht x
  obtain ⟨s, hs, h⟩ := mem_support_linear (singularRefinement (TopCat.of SimplexSphere) 3 l) c ht
  simp only [singularRefinement, Finsupp.linearCombination_single, one_smul, realize,
    Finsupp.lmapDomain_apply] at h
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
  simpa using hoff s hs (affineStd v x)

theorem facet_plus_chain_not_boundary (c : Simplex (TopCat.of SimplexSphere) 3 →₀ ℤ)
    (a : ℤ) (ha : a ≠ 0)
    (hoff : ∀ t ∈ c.support, ∀ x, OffFacet (asMap t x)) :
    ∀ b : Simplex (TopCat.of SimplexSphere) 4 →₀ ℤ,
      basisBoundary (TopCat.toSSet.obj (TopCat.of SimplexSphere)) 3 b ≠
        a • Finsupp.single (ofMap facet) 1 + c := by
  intro b he
  have hb := eventually_small b (ε := 1 / 5) (by norm_num)
  have hc := eventually_small c (ε := 1 / 5) (by norm_num)
  obtain ⟨l, hbl, hcl⟩ := (hb.and hc).exists
  have h := congrArg (fun z => sphereEvaluation
    (singularRefinement (TopCat.of SimplexSphere) 3 l z)) he
  rw [← singularRefinement_boundary, evaluation_small_boundary _ hbl] at h
  simp only [map_add, map_zsmul, evaluation_refined_facet,
    evaluation_small_offFacet _ hcl (refinement_offFacet c l hoff)] at h
  exact ha (by simpa [zsmul_eq_mul] using h.symm)

end SimplexColoring

namespace CubicalCycle

open OrderedSimplex SingularSubdivision
open CategoryTheory Simplicial Opposite
open scoped unitInterval

abbrev Cube (n : ℕ) := Fin n → unitInterval
abbrev Bits (n : ℕ) := Fin n → Bool

def embedFace {n : ℕ} (i : Fin (n + 1)) (b : Bool) (v : Bits n) : Bits (n + 1) :=
  i.insertNth b v

def corner {n : ℕ} (v : Bits n) (i : Fin n) : ℝ := if v i then 1 else 0

noncomputable def cubeAffine {k n : ℕ} (v : Fin (k + 1) → Bits n) : C(Δr k, Cube n) where
  toFun x i := ⟨affineSimplex (fun j => corner (v j) i) x,
    affineSimplex_mem (convex_Icc 0 1) (fun j => by
      cases h : v j i <;> simp [corner, h]) x⟩
  continuous_toFun := continuous_pi fun i => (affineSimplex _).continuous.subtype_mk _

noncomputable def cubeRealize {X : TopCat.{0}} {k n : ℕ} (p : C(Cube n, X)) :
    Chain (Bits n) (k + 1) →ₗ[ℤ] (Simplex X k →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun v => ofMap (p.comp (cubeAffine v)))

theorem cubeAffine_precomp {k l n : ℕ} (v : Fin (k + 1) → Bits n)
    (f : Fin (l + 1) → Fin (k + 1)) (x : Δr l) :
    cubeAffine v (stdSimplex.map f x) = cubeAffine (v ∘ f) x := by
  funext i
  apply Subtype.ext
  change (∑ j, (FunOnFinite.linearMap ℝ ℝ f x.val) j • corner (v j) i) =
    ∑ j, x.val j • corner (v (f j)) i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ f (fun j => x.val j • corner (v (f j)) i)]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

theorem cubeRealize_boundary {X : TopCat.{0}} {k n : ℕ} (p : C(Cube n, X))
    (c : Chain (Bits n) (k + 2)) :
    basisBoundary (TopCat.toSSet.obj X) k (cubeRealize p c) =
      cubeRealize p (boundary (Bits n) (k + 1) c) := by
  suffices h : (basisBoundary (TopCat.toSSet.obj X) k).comp (cubeRealize p) =
      (cubeRealize p).comp (boundary (Bits n) (k + 1)) from LinearMap.congr_fun h c
  apply linear_ext_one
  intro v
  simp only [cubeRealize, boundary, basisBoundary, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change _ = Finsupp.lmapDomain ℤ ℤ (fun v => ofMap (p.comp (cubeAffine v)))
    ((-1 : ℤ) ^ i.val • Finsupp.single (v ∘ i.succAbove) 1)
  rw [map_zsmul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 2
  rw [← ofMap_asMap ((TopCat.toSSet.obj X).δ i _)]
  congr 1
  ext x
  rw [face_apply, asMap_ofMap, ContinuousMap.comp_apply, ContinuousMap.comp_apply, cubeAffine_precomp]

def insert {n : ℕ} (i : Fin (n + 1)) (b : Bool) : C(Cube n, Cube (n + 1)) where
  toFun x := i.insertNth (if b then 1 else 0) x
  continuous_toFun := by
    apply continuous_pi
    intro j
    cases j using Fin.succAboveCases i
    · simpa using (continuous_const : Continuous fun _ : Cube n => (if b then 1 else 0 : unitInterval))
    · rename_i j
      simpa using (continuous_apply j : Continuous fun x : Cube n => x j)

theorem affine_embedFace {k n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (v : Fin (k + 1) → Bits n) (x : Δr k) :
    cubeAffine (embedFace i b ∘ v) x = insert i b (cubeAffine v x) := by
  funext j
  apply Subtype.ext
  cases j using Fin.succAboveCases i
  · change (∑ a, x.val a • corner (i.insertNth b (v a)) i) =
      (insert i b (cubeAffine v x) i).val
    simp only [insert, ContinuousMap.coe_mk, corner, Fin.insertNth_apply_same, smul_eq_mul]
    rw [← Finset.sum_mul, x.property.2, one_mul]
    cases b <;> rfl
  · rename_i j
    change (∑ a, x.val a • corner (i.insertNth b (v a)) (i.succAbove j)) =
      (insert i b (cubeAffine v x) (i.succAbove j)).val
    simp only [insert, ContinuousMap.coe_mk, corner, Fin.insertNth_apply_succAbove]
    rfl

theorem cubeRealize_face {X : TopCat.{0}} {n k : ℕ} (p : C(Cube (n + 1), X))
    (i : Fin (n + 1)) (b : Bool) (c : Chain (Bits n) (k + 1)) :
    cubeRealize p (vertexMap (embedFace i b) (k + 1) c) = cubeRealize (p.comp (insert i b)) c := by
  suffices h : (cubeRealize p).comp (vertexMap (embedFace i b) (k + 1)) =
      cubeRealize (p.comp (insert i b)) from LinearMap.congr_fun h c
  apply linear_ext_one
  intro v
  simp only [cubeRealize, vertexMap, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  congr 2
  ext x
  simp only [ContinuousMap.comp_apply, affine_embedFace]

def b000 : Bits 3 := ![false, false, false]
def b001 : Bits 3 := ![false, false, true]
def b010 : Bits 3 := ![false, true, false]
def b011 : Bits 3 := ![false, true, true]
def b100 : Bits 3 := ![true, false, false]
def b101 : Bits 3 := ![true, false, true]
def b110 : Bits 3 := ![true, true, false]
def b111 : Bits 3 := ![true, true, true]

noncomputable def fundamentalSquare : Chain (Bits 2) 3 :=
  Finsupp.single ![![false,false], ![true,false], ![true,true]] 1 -
  Finsupp.single ![![false,false], ![false,true], ![true,true]] 1

noncomputable def fundamentalCube : Chain (Bits 3) 4 :=
  Finsupp.single ![b000, b100, b110, b111] 1 -
  Finsupp.single ![b000, b100, b101, b111] 1 -
  Finsupp.single ![b000, b010, b110, b111] 1 +
  Finsupp.single ![b000, b010, b011, b111] 1 +
  Finsupp.single ![b000, b001, b101, b111] 1 -
  Finsupp.single ![b000, b001, b011, b111] 1

theorem fin_three_tuple {A : Type} (f : Fin 3 → A) : (![f 0, f 1, f 2] : Fin 3 → A) = f := by
  funext i
  fin_cases i <;> rfl

theorem embedFace_zero (b : Bool) (v : Bits 2) : embedFace 0 b v =
    ![b, v 0, v 1] := by
  funext i
  fin_cases i <;> rfl

theorem embedFace_one (b : Bool) (v : Bits 2) : embedFace 1 b v =
    ![v 0, b, v 1] := by
  funext i
  fin_cases i <;> rfl

theorem embedFace_two (b : Bool) (v : Bits 2) : embedFace 2 b v =
    ![v 0, v 1, b] := by
  funext i
  fin_cases i <;> rfl

theorem fundamentalCube_boundary :
    boundary (Bits 3) 3 fundamentalCube =
       (vertexMap (embedFace 0 true) 3 fundamentalSquare -
        vertexMap (embedFace 0 false) 3 fundamentalSquare) -
       (vertexMap (embedFace 1 true) 3 fundamentalSquare -
        vertexMap (embedFace 1 false) 3 fundamentalSquare) +
       (vertexMap (embedFace 2 true) 3 fundamentalSquare -
        vertexMap (embedFace 2 false) 3 fundamentalSquare) := by
  simp only [fundamentalCube, fundamentalSquare, boundary, vertexMap, map_add, map_sub,
    Finsupp.linearCombination_single, one_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Fin.sum_univ_succ]
  simp only [show ∀ (v : Fin 4 → Bits 3) (i : Fin 4), v ∘ i.succAbove =
      ![v (i.succAbove 0), v (i.succAbove 1), v (i.succAbove 2)] from
        fun _ _ => (fin_three_tuple _).symm,
    show ∀ (v : Fin 3 → Bits 2) (i : Fin 3) (b : Bool), embedFace i b ∘ v =
      ![embedFace i b (v 0), embedFace i b (v 1), embedFace i b (v 2)] from
        fun _ _ _ => (fin_three_tuple _).symm]
  simp only [embedFace_zero, embedFace_one, embedFace_two]
  norm_num [Fin.succAbove, Fin.val_succ,
    b000, b001, b010, b011, b100, b101, b110, b111]
  simp [← Int.negSucc_eq] <;> abel

end CubicalCycle

namespace CubicalCycle

open OrderedSimplex SingularSubdivision
open CategoryTheory Simplicial Opposite

theorem realizedCube_boundary {X : TopCat.{0}} (p : C(Cube 3, X)) :
    basisBoundary (TopCat.toSSet.obj X) 2 (cubeRealize p fundamentalCube) =
      (cubeRealize (p.comp (insert 0 true)) fundamentalSquare -
        cubeRealize (p.comp (insert 0 false)) fundamentalSquare) -
      (cubeRealize (p.comp (insert 1 true)) fundamentalSquare -
        cubeRealize (p.comp (insert 1 false)) fundamentalSquare) +
      (cubeRealize (p.comp (insert 2 true)) fundamentalSquare -
        cubeRealize (p.comp (insert 2 false)) fundamentalSquare) := by
  rw [cubeRealize_boundary, fundamentalCube_boundary]
  simp only [map_add, map_sub, cubeRealize_face]

inductive PuncturedTile
  | outerOuter
  | outerInner
  | innerOuter
  deriving DecidableEq

instance : Fintype PuncturedTile where
  elems := {.outerOuter, .outerInner, .innerOuter}
  complete := by intro q; cases q <;> simp

end CubicalCycle

section CircleArcs

open OMA.S_mo_236233 Metric Set
open scoped unitInterval

private abbrev CircleCoord := EuclideanSpace ℝ (Fin 1)

private noncomputable def circlePole : UnitSphere 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

private noncomputable def circleChart : OpenPartialHomeomorph (UnitSphere 1) CircleCoord :=
  sphereChart 1

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((1 : ℕ) + 1))) = (1 : ℕ) + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private theorem circleChart_target : circleChart.target = univ := stereographic'_target circlePole

private theorem circleChart_source : circleChart.source = {circlePole}ᶜ :=
  stereographic'_source circlePole

private theorem circleInv_continuous : Continuous circleChart.symm := by
  rw [← continuousOn_univ, ← circleChart_target]
  exact circleChart.continuousOn_symm

private noncomputable def circleBasisVec : EuclideanSpace ℝ (Fin 2) :=
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (v := circlePole.val) 1
    (by rw [← norm_ne_zero_iff, norm_eq_of_mem_sphere circlePole]; norm_num)).repr
  (U.symm (EuclideanSpace.single 0 1)).val

private theorem circleInv_formula (r : ℝ) :
    (circleChart.symm (EuclideanSpace.single 0 r)).val =
      (4 * r / (r ^ 2 + 4)) • circleBasisVec +
      ((r ^ 2 - 4) / (r ^ 2 + 4)) • circlePole.val := by
  rw [show circleChart = stereographic' 1 circlePole from rfl, stereographic'_symm_apply]
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (v := circlePole.val) 1
    (by rw [← norm_ne_zero_iff, norm_eq_of_mem_sphere circlePole]; norm_num)).repr
  change (‖(U.symm (EuclideanSpace.single 0 r)).val‖ ^ 2 + 4)⁻¹ •
      4 • (U.symm (EuclideanSpace.single 0 r)).val +
    (‖(U.symm (EuclideanSpace.single 0 r)).val‖ ^ 2 + 4)⁻¹ •
      (‖(U.symm (EuclideanSpace.single 0 r)).val‖ ^ 2 - 4) • circlePole.val = _
  have hnorm : ‖(U.symm (EuclideanSpace.single 0 r)).val‖ = |r| := by
    change ‖U.symm (EuclideanSpace.single 0 r)‖ = |r|
    rw [U.symm.norm_map, EuclideanSpace.norm_single, Real.norm_eq_abs]
  have he : EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) r =
      r • EuclideanSpace.single 0 1 := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  have hv : (U.symm (EuclideanSpace.single 0 r)).val = r • circleBasisVec := by
    rw [he, map_smul]
    rfl
  rw [hnorm, sq_abs, hv]
  simp only [smul_smul]
  congr 2 <;> ring

private theorem circleInv_zero :
    -(circleChart.symm (EuclideanSpace.single 0 0)) = circlePole := by
  apply Subtype.ext
  change -(circleChart.symm (EuclideanSpace.single 0 0)).val = circlePole.val
  rw [circleInv_formula]
  norm_num

private theorem circleInv_recip (r : ℝ) (hr : r ≠ 0) :
    -(circleChart.symm (EuclideanSpace.single 0 (-4 * r))) =
      circleChart.symm (EuclideanSpace.single 0 r⁻¹) := by
  apply Subtype.ext
  change -(circleChart.symm (EuclideanSpace.single 0 (-4 * r))).val =
    (circleChart.symm (EuclideanSpace.single 0 r⁻¹)).val
  rw [circleInv_formula, circleInv_formula, neg_add, ← neg_smul, ← neg_smul]
  have h₁ : ((-4 * r) ^ 2 + 4) ≠ 0 := by positivity
  have h₂ : (r⁻¹ ^ 2 + 4) ≠ 0 := by positivity
  congr 2 <;> field_simp <;> ring

private def intervalCoord (u : unitInterval) : ℝ := 2 * u.val - 1

private theorem intervalCoord_mem (u : unitInterval) : intervalCoord u ∈ Icc (-1) 1 := by
  constructor
  · have := u.property.1
    unfold intervalCoord
    linarith
  · have := u.property.2
    unfold intervalCoord
    linarith

private theorem intervalCoord_surj {r : ℝ} (hr : r ∈ Icc (-1) 1) :
    ∃ u : unitInterval, intervalCoord u = r := by
  refine ⟨⟨(r + 1) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩, ?_⟩
  unfold intervalCoord
  ring

private theorem continuous_circleSingle : Continuous (EuclideanSpace.single (0 : Fin 1) : ℝ → CircleCoord) := by
  convert (continuous_id.smul continuous_const : Continuous (fun r : ℝ =>
    r • (EuclideanSpace.single 0 1 : CircleCoord))) using 1
  funext r
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp

private noncomputable def circleArc (b : Bool) : C(unitInterval, UnitSphere 1) :=
  if b then
    ⟨fun u => -(circleChart.symm (EuclideanSpace.single 0 (-4 * intervalCoord u))), by
      apply continuous_neg.comp (circleInv_continuous.comp _)
      apply continuous_circleSingle.comp
      unfold intervalCoord
      fun_prop⟩
  else
    ⟨fun u => circleChart.symm (EuclideanSpace.single 0 (intervalCoord u)), by
      apply circleInv_continuous.comp
      apply continuous_circleSingle.comp
      unfold intervalCoord
      fun_prop⟩

private theorem circleArc_end (b : Bool) :
    circleArc true (if b then 1 else 0) = circleArc false (if b then 1 else 0) := by
  cases b
  · change -(circleChart.symm (EuclideanSpace.single 0 (-4 * intervalCoord 0))) =
      circleChart.symm (EuclideanSpace.single 0 (intervalCoord 0))
    have e : intervalCoord (0 : unitInterval) = -1 := by norm_num [intervalCoord]
    rw [e, circleInv_recip _ (by norm_num)]
    norm_num
  · change -(circleChart.symm (EuclideanSpace.single 0 (-4 * intervalCoord 1))) =
      circleChart.symm (EuclideanSpace.single 0 (intervalCoord 1))
    have e : intervalCoord (1 : unitInterval) = 1 := by norm_num [intervalCoord]
    rw [e, circleInv_recip _ (by norm_num)]
    norm_num

private theorem circleArc_true_apply (u : unitInterval) (h : intervalCoord u ≠ 0) :
    circleArc true u = circleChart.symm (EuclideanSpace.single 0 (intervalCoord u)⁻¹) :=
  circleInv_recip _ h

private theorem circleArc_true_zero (u : unitInterval) (h : intervalCoord u = 0) :
    circleArc true u = circlePole := by
  change -(circleChart.symm (EuclideanSpace.single 0 (-4 * intervalCoord u))) = circlePole
  rw [h, mul_zero]
  exact circleInv_zero

private theorem circle_inv_injective {u v : CircleCoord}
    (h : circleChart.symm u = circleChart.symm v) : u = v := by
  have hu : u ∈ circleChart.target := by simp [circleChart_target]
  have hv : v ∈ circleChart.target := by simp [circleChart_target]
  simpa only [circleChart.right_inv hu, circleChart.right_inv hv] using congrArg circleChart h

private theorem circle_pole_notin_range :
    circlePole ∉ range circleChart.symm := by
  rintro ⟨u, hu⟩
  have hu' : u ∈ circleChart.target := by simp [circleChart_target]
  have hm := circleChart.map_target hu'
  simpa [circleChart_source, hu] using hm

private theorem circleArc_true_outside (u : unitInterval) :
    circleArc true u ∉ circleChart.symm '' ball 0 1 := by
  by_cases h : intervalCoord u = 0
  · rw [circleArc_true_zero u h]
    exact fun ⟨v, _, hv⟩ => circle_pole_notin_range ⟨v, hv⟩
  · rw [circleArc_true_apply u h]
    rintro ⟨v, hv, he⟩
    rw [circle_inv_injective he] at hv
    rw [mem_ball_zero_iff, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_inv] at hv
    have ha : |intervalCoord u| ≤ 1 := abs_le.mpr (intervalCoord_mem u)
    exact (not_lt_of_ge (one_le_inv₀ (abs_pos.mpr h) |>.2 ha)) hv

private theorem circleArc_end_on_sphere (b : Bool) :
    circleArc false (if b then 1 else 0) ∈ circleChart.symm '' sphere 0 1 := by
  refine ⟨EuclideanSpace.single 0 (intervalCoord (if b then 1 else 0)), ?_, rfl⟩
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_single, Real.norm_eq_abs]
  cases b <;> norm_num [intervalCoord]

private theorem circleArc_false_closed (u : unitInterval) :
    circleArc false u ∈ circleChart.symm '' closedBall 0 1 := by
  refine ⟨EuclideanSpace.single 0 (intervalCoord u), ?_, rfl⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_single, Real.norm_eq_abs]
  exact abs_le.mpr (intervalCoord_mem u)

private theorem intervalCoord_injective : Function.Injective intervalCoord := by
  intro u v h
  apply Subtype.ext
  unfold intervalCoord at h
  linarith

private theorem circleSingle_injective : Function.Injective
    (EuclideanSpace.single (0 : Fin 1) : ℝ → CircleCoord) := by
  intro a b h
  simpa using congrArg (fun y : CircleCoord => y 0) h

private theorem circleSingle_surjective : Function.Surjective
    (EuclideanSpace.single (0 : Fin 1) : ℝ → CircleCoord) := by
  intro z
  refine ⟨z 0, ?_⟩
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp

private theorem circleArc_injective (b : Bool) : Function.Injective (circleArc b) := by
  intro u v h
  cases b
  · exact intervalCoord_injective (circleSingle_injective (circle_inv_injective h))
  · change -(circleChart.symm (EuclideanSpace.single 0 (-4 * intervalCoord u))) =
      -(circleChart.symm (EuclideanSpace.single 0 (-4 * intervalCoord v))) at h
    have hh := circleSingle_injective (circle_inv_injective (neg_injective h))
    apply intervalCoord_injective
    linarith

private theorem circleArc_cover (z : UnitSphere 1) : ∃ b u, circleArc b u = z := by
  by_cases h : z = circlePole
  · obtain ⟨u, hu⟩ := intervalCoord_surj (r := 0) (by norm_num)
    exact ⟨true, u, (circleArc_true_zero u hu).trans h.symm⟩
  · have hz : z ∈ circleChart.source := by simpa [circleChart_source] using h
    obtain ⟨r, hr⟩ := circleSingle_surjective (circleChart z)
    by_cases ha : |r| ≤ 1
    · obtain ⟨u, hu⟩ := intervalCoord_surj (abs_le.mp ha)
      refine ⟨false, u, ?_⟩
      change circleChart.symm (EuclideanSpace.single 0 (intervalCoord u)) = z
      rw [hu, hr, circleChart.left_inv hz]
    · have hrne : r ≠ 0 := by rintro rfl; norm_num at ha
      have habs : |r⁻¹| ≤ 1 := by
        rw [abs_inv]
        exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge ha))
      obtain ⟨u, hu⟩ := intervalCoord_surj (abs_le.mp habs)
      refine ⟨true, u, ?_⟩
      rw [circleArc_true_apply u (by rw [hu]; exact inv_ne_zero hrne),
        hu, inv_inv, hr, circleChart.left_inv hz]

end CircleArcs

section SourceCycle

open CubicalCycle SingularSubdivision
open scoped unitInterval

private def tileFirst (q : PuncturedTile) : Bool :=
  match q with
  | PuncturedTile.outerOuter => true
  | PuncturedTile.outerInner => true
  | PuncturedTile.innerOuter => false

private def tileSecond (q : PuncturedTile) : Bool :=
  match q with
  | PuncturedTile.outerOuter => true
  | PuncturedTile.innerOuter => true
  | PuncturedTile.outerInner => false

private theorem circlePair_exterior (q : PuncturedTile) (u v : unitInterval) :
    (circleArc (tileFirst q) u, circleArc (tileSecond q) v) ∉ sigmaChart.symm '' ball 0 1 := by
  rw [← ball_prod_same, chartProdImage]
  cases q
  · exact fun h => circleArc_true_outside u h.1
  · exact fun h => circleArc_true_outside u h.1
  · exact fun h => circleArc_true_outside v h.2

private noncomputable def sourceTileExterior (q : PuncturedTile) (u v : unitInterval) :
    Exterior sigmaChart :=
  ⟨(circleArc (tileFirst q) u, circleArc (tileSecond q) v), circlePair_exterior q u v⟩

private noncomputable def sourceTileValue (s : Bool) : Exterior sigmaChart → SigmaTwo :=
  if s then doubleInr (Rim sigmaChart) else doubleInl (Rim sigmaChart)

private theorem sourceTileValue_continuous (s : Bool) : Continuous (sourceTileValue s) := by
  cases s
  · exact continuous_quot_mk.comp continuous_inl
  · exact continuous_quot_mk.comp continuous_inr

private noncomputable def sourceTile (s a : Bool) (q : PuncturedTile) :
    C(Cube 3, UnitSphere 1 × SigmaTwo) where
  toFun x := (circleArc a (x 0), sourceTileValue s (sourceTileExterior q (x 1) (x 2)))
  continuous_toFun := by
    refine ((circleArc a).continuous.comp (continuous_apply 0)).prodMk
      ((sourceTileValue_continuous s).comp ?_)
    exact (((circleArc (tileFirst q)).continuous.comp (continuous_apply 1)).prodMk
      ((circleArc (tileSecond q)).continuous.comp (continuous_apply 2))).subtype_mk _

private theorem insert_zero_three (b : Bool) (v : Cube 2) :
    insert 0 b v = ![if b then 1 else 0, v 0, v 1] := by
  funext i
  fin_cases i <;> rfl

private theorem insert_one_three (b : Bool) (v : Cube 2) :
    insert 1 b v = ![v 0, if b then 1 else 0, v 1] := by
  funext i
  fin_cases i <;> rfl

private theorem insert_two_three (b : Bool) (v : Cube 2) :
    insert 2 b v = ![v 0, v 1, if b then 1 else 0] := by
  funext i
  fin_cases i <;> rfl

private theorem sourceTile_circle (s : Bool) (q : PuncturedTile) (b : Bool) :
    (sourceTile s false q).comp (insert 0 b) = (sourceTile s true q).comp (insert 0 b) := by
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.comp_apply, insert_zero_three, sourceTile, ContinuousMap.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, circleArc_end]

private theorem sourceTile_in₁ (s a b : Bool) :
    (sourceTile s a .outerOuter).comp (insert 1 b) =
      (sourceTile s a .innerOuter).comp (insert 1 b) := by
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.comp_apply, insert_one_three, sourceTile, ContinuousMap.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine Prod.ext rfl (congrArg (sourceTileValue s) ?_)
  exact Subtype.ext (Prod.ext (circleArc_end b) rfl)

private theorem sourceTile_in₂ (s a b : Bool) :
    (sourceTile s a .outerOuter).comp (insert 2 b) =
      (sourceTile s a .outerInner).comp (insert 2 b) := by
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.comp_apply, insert_two_three, sourceTile, ContinuousMap.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine Prod.ext rfl (congrArg (sourceTileValue s) ?_)
  exact Subtype.ext (Prod.ext rfl (circleArc_end b))

private theorem product_sphere_of_sphere_closed {x y : UnitSphere 1}
    (hx : x ∈ circleChart.symm '' sphere 0 1)
    (hy : y ∈ circleChart.symm '' closedBall 0 1) :
    (x, y) ∈ sigmaChart.symm '' sphere 0 1 := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨(u, v), ?_, rfl⟩
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, mem_sphere_zero_iff_norm.mp hu,
    max_eq_left (mem_closedBall_zero_iff.mp hv)]

private theorem product_sphere_of_closed_sphere {x y : UnitSphere 1}
    (hx : x ∈ circleChart.symm '' closedBall 0 1)
    (hy : y ∈ circleChart.symm '' sphere 0 1) :
    (x, y) ∈ sigmaChart.symm '' sphere 0 1 := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨(u, v), ?_, rfl⟩
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, mem_sphere_zero_iff_norm.mp hv,
    max_eq_right (mem_closedBall_zero_iff.mp hu)]

private theorem sourceTile_rim₁ (a b : Bool) :
    (sourceTile false a .outerInner).comp (insert 1 b) =
      (sourceTile true a .outerInner).comp (insert 1 b) := by
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.comp_apply, insert_one_three, sourceTile, ContinuousMap.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine Prod.ext rfl ?_
  apply double_eq
  change (circleArc true (if b then 1 else 0), circleArc false (x 1)) ∈
    sigmaChart.symm '' sphere 0 1
  rw [circleArc_end b]
  exact product_sphere_of_sphere_closed (circleArc_end_on_sphere b) (circleArc_false_closed _)

private theorem sourceTile_rim₂ (a b : Bool) :
    (sourceTile false a .innerOuter).comp (insert 2 b) =
      (sourceTile true a .innerOuter).comp (insert 2 b) := by
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.comp_apply, insert_two_three, sourceTile, ContinuousMap.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine Prod.ext rfl ?_
  apply double_eq
  change (circleArc false (x 1), circleArc true (if b then 1 else 0)) ∈
    sigmaChart.symm '' sphere 0 1
  rw [circleArc_end b]
  exact product_sphere_of_closed_sphere (circleArc_false_closed _) (circleArc_end_on_sphere b)

end SourceCycle

namespace CubicalCycle

open scoped unitInterval

noncomputable def intervalBlend (lo hi : unitInterval) (x : unitInterval) : unitInterval :=
  ⟨(1 - x.val) * lo.val + x.val * hi.val, by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr x.property.2) lo.property.1)
        (mul_nonneg x.property.1 hi.property.1)
    · calc
        _ ≤ (1 - x.val) * 1 + x.val * 1 := add_le_add
          (mul_le_mul_of_nonneg_left lo.property.2 (sub_nonneg.mpr x.property.2))
          (mul_le_mul_of_nonneg_left hi.property.2 x.property.1)
        _ = 1 := by ring⟩

theorem intervalBlend_zero (lo hi : unitInterval) : intervalBlend lo hi 0 = lo := by
  apply Subtype.ext
  simp [intervalBlend]

theorem intervalBlend_one (lo hi : unitInterval) : intervalBlend lo hi 1 = hi := by
  apply Subtype.ext
  simp [intervalBlend]

theorem intervalBlend_continuous (lo hi : unitInterval) : Continuous (intervalBlend lo hi) := by
  apply Continuous.subtype_mk
  fun_prop

noncomputable def box {n : ℕ} (lo hi : Cube n) : C(Cube n, Cube n) :=
  ⟨fun x i => intervalBlend (lo i) (hi i) (x i),
    continuous_pi fun i => (intervalBlend_continuous _ _).comp (continuous_apply i)⟩

noncomputable def place {n : ℕ} (i : Fin (n + 1)) (a : unitInterval) : C(Cube n, Cube (n + 1)) where
  toFun x := i.insertNth a x
  continuous_toFun := by
    apply continuous_pi
    intro j
    cases j using Fin.succAboveCases i
    · simpa using (continuous_const : Continuous fun _ : Cube n => a)
    · rename_i j
      simpa using (continuous_apply j : Continuous fun x : Cube n => x j)

theorem box_face {n : ℕ} (lo hi : Cube (n + 1)) (i : Fin (n + 1)) (b : Bool) :
    (box lo hi).comp (insert i b) =
      (place i (if b then hi i else lo i)).comp
        (box (lo ∘ i.succAbove) (hi ∘ i.succAbove)) := by
  apply ContinuousMap.ext
  intro x
  funext j
  cases j using Fin.succAboveCases i
  · simp only [ContinuousMap.comp_apply, box, place, insert, ContinuousMap.coe_mk,
      Fin.insertNth_apply_same]
    cases b
    · exact intervalBlend_zero _ _
    · exact intervalBlend_one _ _
  · rename_i j
    simp only [ContinuousMap.comp_apply, box, place, insert, ContinuousMap.coe_mk,
      Fin.insertNth_apply_succAbove]
    rfl

end CubicalCycle

namespace SimplexColoring

open CategoryTheory Simplicial Opposite SingularSubdivision

theorem asMap_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {n : ℕ} (t : Simplex (TopCat.of X) n) :
    asMap ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) t) =
      f.comp (asMap t) := by
  apply ContinuousMap.ext
  intro x
  rfl

theorem nonzero_of_mapped_facet {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, SimplexSphere)) (t : Simplex (TopCat.of X) 3)
    (c : Simplex (TopCat.of X) 3 →₀ ℤ) (a : ℤ) (ha : a ≠ 0)
    (hc : basisBoundary (TopCat.toSSet.obj (TopCat.of X)) 2
      (a • Finsupp.single t 1 + c) = 0)
    (ht : (g.comp f).comp (asMap t) = facet)
    (hoff : ∀ s ∈ c.support, ∀ x, OffFacet (g (f (asMap s x)))) :
    integralHomologyThree.map (TopCat.ofHom f) ≠ 0 := by
  classical
  let h : TopCat.of X ⟶ TopCat.of SimplexSphere := TopCat.ofHom (g.comp f)
  let H : Simplex (TopCat.of X) 3 → Simplex (TopCat.of SimplexSphere) 3 :=
    (TopCat.toSSet.map h).app (op ⦋3⦌)
  have ht' : H t = ofMap facet := by
    rw [← ofMap_asMap (H t)]
    change ofMap (asMap ((TopCat.toSSet.map (TopCat.ofHom (g.comp f))).app (op ⦋3⦌) t)) = _
    rw [asMap_push, ht]
  have hpush : Finsupp.mapDomain H (a • Finsupp.single t 1 + c) =
      a • Finsupp.single (ofMap facet) 1 + Finsupp.mapDomain H c := by
    change Finsupp.lmapDomain ℤ ℤ H _ = _
    rw [map_add, map_zsmul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ht']
    rfl
  have hn := singularThree_nonzero_of_finsupp_cycle h _ hc (by
    intro b
    change basisBoundary (TopCat.toSSet.obj (TopCat.of SimplexSphere)) 3 b ≠
      Finsupp.mapDomain H (a • Finsupp.single t 1 + c)
    rw [hpush]
    apply facet_plus_chain_not_boundary _ a ha
    intro s hs x
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    change OffFacet (asMap ((TopCat.toSSet.map (TopCat.ofHom (g.comp f))).app (op ⦋3⦌) r) x)
    rw [asMap_push]
    exact hoff r hr x)
  intro hf
  apply hn
  change integralHomologyThree.map (TopCat.ofHom f ≫ TopCat.ofHom g) = 0
  rw [Functor.map_comp, hf, zero_comp]

end SimplexColoring

namespace SimplexColoring

open Simplicial SingularSubdivision

abbrev AffineFacet := {t : Fin 4 → ℝ // ∑ i, t i = 1}

noncomputable def clippedMin (t : AffineFacet) : ℝ :=
  min 0 (min (min (t.val 0) (t.val 1)) (min (t.val 2) (t.val 3)))

theorem clippedMin_nonpos (t : AffineFacet) : clippedMin t ≤ 0 := min_le_left _ _

theorem clippedMin_le (t : AffineFacet) (i : Fin 4) : clippedMin t ≤ t.val i := by
  fin_cases i
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem clippedMin_eq (t : AffineFacet) : clippedMin t = 0 ∨ ∃ i, clippedMin t = t.val i := by
  rcases min_choice 0 (min (min (t.val 0) (t.val 1)) (min (t.val 2) (t.val 3))) with h | h
  · exact Or.inl h
  · right
    change clippedMin t = _ at h
    rw [h]
    rcases min_choice (min (t.val 0) (t.val 1)) (min (t.val 2) (t.val 3)) with h | h
    · rw [h]
      rcases min_choice (t.val 0) (t.val 1) with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · rw [h]
      rcases min_choice (t.val 2) (t.val 3) with h | h
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩

noncomputable def tipCoord (ε : ℝ) (t : AffineFacet) : ℝ :=
  min 1 (-clippedMin t / ε)

theorem tipCoord_nonneg {ε : ℝ} (hε : 0 < ε) (t : AffineFacet) : 0 ≤ tipCoord ε t :=
  le_min zero_le_one (div_nonneg (neg_nonneg.mpr (clippedMin_nonpos t)) hε.le)

theorem tipCoord_le (ε : ℝ) (t : AffineFacet) : tipCoord ε t ≤ 1 := min_le_left _ _

theorem clippedDenom_pos (t : AffineFacet) : 0 < 1 - 4 * clippedMin t := by
  linarith [clippedMin_nonpos t]

noncomputable def collarCoords (ε : ℝ) (t : AffineFacet) : Fin 5 → ℝ :=
  Fin.cases (tipCoord ε t)
    (fun i => (1 - tipCoord ε t) * ((t.val i - clippedMin t) / (1 - 4 * clippedMin t)))

theorem collarCoords_nonneg {ε : ℝ} (hε : 0 < ε) (t : AffineFacet) (i : Fin 5) :
    0 ≤ collarCoords ε t i := by
  cases i using Fin.cases
  · exact tipCoord_nonneg hε t
  · exact mul_nonneg (sub_nonneg.mpr (tipCoord_le ε t))
      (div_nonneg (sub_nonneg.mpr (clippedMin_le t _)) (clippedDenom_pos t).le)

theorem collarCoords_sum (ε : ℝ) (t : AffineFacet) : ∑ i, collarCoords ε t i = 1 := by
  rw [Fin.sum_univ_succ]
  change tipCoord ε t + (∑ i : Fin 4,
    (1 - tipCoord ε t) * ((t.val i - clippedMin t) / (1 - 4 * clippedMin t))) = 1
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, t.property]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [div_self (clippedDenom_pos t).ne', mul_one]
  ring

theorem collarCoords_boundary (ε : ℝ) (t : AffineFacet) :
    ∃ i, collarCoords ε t i = 0 := by
  rcases clippedMin_eq t with h | ⟨i, h⟩
  · exact ⟨0, by simp [collarCoords, tipCoord, h]⟩
  · exact ⟨i.succ, by simp [collarCoords, ← h]⟩

noncomputable def facetCollar {ε : ℝ} (hε : 0 < ε) : C(AffineFacet, SimplexSphere) where
  toFun t := ⟨⟨collarCoords ε t, collarCoords_nonneg hε t, collarCoords_sum ε t⟩,
    collarCoords_boundary ε t⟩
  continuous_toFun := by
    refine (continuous_pi fun i => ?_).subtype_mk _ |>.subtype_mk _
    have hm : Continuous clippedMin := by
      have hc (i : Fin 4) : Continuous (fun t : AffineFacet => t.val i) :=
        (continuous_apply i).comp continuous_subtype_val
      exact continuous_const.min ((hc 0 |>.min (hc 1)).min (hc 2 |>.min (hc 3)))
    have ht : Continuous (tipCoord ε) := by unfold tipCoord; fun_prop
    cases i using Fin.cases
    · exact ht
    · rename_i i
      change Continuous (fun t : AffineFacet =>
        (1 - tipCoord ε t) * ((t.val i - clippedMin t) / (1 - 4 * clippedMin t)))
      exact (continuous_const.sub ht).mul
        (((continuous_apply i).comp continuous_subtype_val |>.sub hm).div
          (continuous_const.sub (continuous_const.mul hm)) (fun t => (clippedDenom_pos t).ne'))

theorem facetCollar_eq_facet {ε : ℝ} (hε : 0 < ε) (x : Δr 3) :
    facetCollar hε ⟨x.val, x.property.2⟩ = facet x := by
  let t : AffineFacet := ⟨x.val, x.property.2⟩
  have hm : clippedMin t = 0 := by
    apply le_antisymm (clippedMin_nonpos t)
    exact le_min le_rfl (le_min (le_min (x.property.1 0) (x.property.1 1))
      (le_min (x.property.1 2) (x.property.1 3)))
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change collarCoords ε t i = (stdSimplex.map Fin.succ x).val i
  cases i using Fin.cases
  · rw [simplex_map_coord_outside Fin.succ x 0 (by simp)]
    simp [collarCoords, tipCoord, hm]
  · rename_i i
    rw [simplex_map_coord_inside Fin.succ (Fin.succ_injective _) x i]
    simp [collarCoords, tipCoord, hm, t]

theorem facetCollar_offFacet {ε : ℝ} (hε : 0 < ε) (t : AffineFacet)
    (ht : ∃ i, t.val i ≤ 0) : OffFacet (facetCollar hε t) := by
  rcases clippedMin_eq t with h | ⟨i, h⟩
  · obtain ⟨i, hi⟩ := ht
    refine ⟨i, ?_⟩
    have hi' : t.val i = 0 := le_antisymm hi (h ▸ clippedMin_le t i)
    change collarCoords ε t i.succ = 0
    simp [collarCoords, h, hi']
  · exact ⟨i, by change collarCoords ε t i.succ = 0; simp [collarCoords, ← h]⟩

theorem facetCollar_tip {ε : ℝ} (hε : 0 < ε) (t : AffineFacet) (ht : clippedMin t ≤ -ε) :
    (facetCollar hε t).val = stdSimplex.vertex 0 := by
  have htip : tipCoord ε t = 1 :=
    min_eq_left ((le_div_iff₀ hε).2 (by linarith))
  apply Subtype.ext
  funext i
  change collarCoords ε t i = (stdSimplex.vertex 0 : Δr 4).val i
  cases i using Fin.cases
  · simp [collarCoords, htip, stdSimplex.vertex]
  · rename_i i
    simp [collarCoords, htip, stdSimplex.vertex, Fin.succ_ne_zero]

end SimplexColoring

namespace SimplexColoring

open Set Filter Topology

theorem extend_constant_of_closed_support {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (W K : Set X) (hW : IsOpen W) (hK : IsClosed K) (hKW : K ⊆ W)
    (g : C(W, Y)) (y : Y) (hg : ∀ x : W, x.val ∉ K → g x = y) :
    ∃ G : C(X, Y), (∀ x : W, G x.val = g x) ∧ ∀ x ∉ K, G x = y := by
  classical
  let G : X → Y := fun x => if hx : x ∈ W then g ⟨x, hx⟩ else y
  have hres (x : W) : G x.val = g x := dif_pos x.property
  have hout (x : X) (hx : x ∉ K) : G x = y := by
    by_cases hw : x ∈ W
    · exact (dif_pos hw).trans (hg ⟨x, hw⟩ hx)
    · exact dif_neg hw
  have hc : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ W
    · have hw : ContinuousOn G W := by
        rw [continuousOn_iff_continuous_restrict]
        exact g.continuous.congr (fun z => (hres z).symm)
      exact hw.continuousAt (hW.mem_nhds hx)
    · have hnot : x ∉ K := fun h => hx (hKW h)
      have he : G =ᶠ[𝓝 x] fun _ => y := by
        filter_upwards [hK.isOpen_compl.mem_nhds hnot] with z hz
        exact hout z hz
      exact continuousAt_const.congr he.symm
  exact ⟨⟨G, hc⟩, hres, hout⟩

end SimplexColoring
namespace CubicalCycle

open OrderedSimplex SingularSubdivision
open scoped unitInterval

abbrev Grid (n : ℕ) := Fin n → Fin 4 → unitInterval
abbrev Cell (n : ℕ) := Fin n → Fin 3

noncomputable def subBox {n : ℕ} (d : Grid n) (j : Cell n) : C(Cube n, Cube n) :=
  box (fun i => d i (j i).castSucc) (fun i => d i (j i).succ)

noncomputable def gridCube {X : TopCat.{0}} (d : Grid 3) (p : C(Cube 3, X)) :
    Simplex X 3 →₀ ℤ :=
  ∑ j : Cell 3, cubeRealize (p.comp (subBox d j)) fundamentalCube

noncomputable def gridFaceAt {X : TopCat.{0}} (d : Grid 3)
    (p : C(Cube 3, X)) (i : Fin 3) (a : unitInterval) (j : Cell 2) :
    Simplex X 2 →₀ ℤ :=
  cubeRealize ((p.comp (place i a)).comp (subBox (d ∘ i.succAbove) j)) fundamentalSquare

noncomputable def gridFace {X : TopCat.{0}} (d : Grid 3)
    (p : C(Cube 3, X)) (i : Fin 3) (b : Bool) :
    Simplex X 2 →₀ ℤ :=
  ∑ j : Cell 2, cubeRealize ((p.comp (insert i b)).comp
    (subBox (d ∘ i.succAbove) j)) fundamentalSquare

theorem gridFace_cell {X : TopCat.{0}} (d : Grid 3) (p : C(Cube 3, X))
    (i : Fin 3) (j : Cell 3) (b : Bool) :
    cubeRealize ((p.comp (subBox d j)).comp (insert i b)) fundamentalSquare =
      gridFaceAt d p i (d i (if b then (j i).succ else (j i).castSucc))
        (j ∘ i.succAbove) := by
  change cubeRealize ((p.comp (box _ _)).comp (insert i b)) fundamentalSquare = _
  rw [ContinuousMap.comp_assoc, box_face, ← ContinuousMap.comp_assoc]
  cases b <;> rfl

-- Internal subfaces cancel along the cut coordinate, with the other two fixed.
theorem gridFace_telescope {X : TopCat.{0}} (d : Grid 3) (p : C(Cube 3, X))
    (hd0 : ∀ i, d i 0 = 0) (hd1 : ∀ i, d i 3 = 1) (i : Fin 3) :
    (∑ j : Cell 3,
      (cubeRealize ((p.comp (subBox d j)).comp (insert i true)) fundamentalSquare -
        cubeRealize ((p.comp (subBox d j)).comp (insert i false)) fundamentalSquare)) =
      gridFace d p i true - gridFace d p i false := by
  classical
  simp only [gridFace_cell, if_true, if_false]
  let E : Fin 3 × Cell 2 ≃ Cell 3 := Fin.insertNthEquiv (fun _ => Fin 3) i
  rw [← E.sum_comp]
  change (∑ z : Fin 3 × Cell 2, _) = _
  have hE (z : Fin 3 × Cell 2) : E z = i.insertNth z.1 z.2 := rfl
  simp only [hE, Fin.insertNth_apply_same, Function.comp_def, Fin.insertNth_apply_succAbove]
  rw [Fintype.sum_prod_type_right]
  change (∑ j : Cell 2, ∑ a : Fin 3, (gridFaceAt d p i (d i a.succ) j -
    gridFaceAt d p i (d i a.castSucc) j)) = _
  have ht (j : Cell 2) :
      (∑ a : Fin 3, (gridFaceAt d p i (d i a.succ) j -
        gridFaceAt d p i (d i a.castSucc) j)) =
      gridFaceAt d p i 1 j - gridFaceAt d p i 0 j := by
    rw [Fin.sum_univ_three]
    change (gridFaceAt d p i (d i 1) j - gridFaceAt d p i (d i 0) j) +
      (gridFaceAt d p i (d i 2) j - gridFaceAt d p i (d i 1) j) +
      (gridFaceAt d p i (d i 3) j - gridFaceAt d p i (d i 2) j) = _
    rw [hd0, hd1]
    abel
  simp only [ht, Finset.sum_sub_distrib]
  rfl

theorem gridCube_boundary {X : TopCat.{0}} (d : Grid 3) (p : C(Cube 3, X))
    (hd0 : ∀ i, d i 0 = 0) (hd1 : ∀ i, d i 3 = 1) :
    basisBoundary (TopCat.toSSet.obj X) 2 (gridCube d p) =
      (gridFace d p 0 true - gridFace d p 0 false) -
      (gridFace d p 1 true - gridFace d p 1 false) +
      (gridFace d p 2 true - gridFace d p 2 false) := by
  rw [gridCube, map_sum]
  simp only [realizedCube_boundary]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    gridFace_telescope _ _ hd0 hd1, gridFace_telescope _ _ hd0 hd1,
    gridFace_telescope _ _ hd0 hd1]

theorem gridFace_congr {X : TopCat.{0}} (d : Grid 3) {p q : C(Cube 3, X)}
    (i : Fin 3) (b : Bool) (h : p.comp (insert i b) = q.comp (insert i b)) :
    gridFace d p i b = gridFace d q i b := by
  simp only [gridFace, h]

end CubicalCycle
section SourceTileCharts

open CubicalCycle
open scoped unitInterval

private abbrev SourceThree := UnitSphere 1 × SigmaTwo

private def intervalInside (u : unitInterval) : Prop :=
  0 < u.val ∧ u.val < 1

private def cubeInside : Set (Cube 3) :=
  {x | ∀ i, intervalInside (x i)}

private theorem interval_not_inside {u : unitInterval} (h : ¬ intervalInside u) :
    ∃ b : Bool, u = if b then 1 else 0 := by
  by_cases h0 : u.val = 0
  · exact ⟨false, Subtype.ext h0⟩
  · have h1 : u.val = 1 := by
      have hp := lt_of_le_of_ne u.property.1 (Ne.symm h0)
      exact le_antisymm u.property.2 (le_of_not_gt fun hl => h ⟨hp, hl⟩)
    exact ⟨true, Subtype.ext h1⟩

private theorem circleArc_false_inside {u : unitInterval} (hu : intervalInside u) :
    circleArc false u ∈ circleChart.symm '' ball 0 1 := by
  refine ⟨EuclideanSpace.single 0 (intervalCoord u), ?_, rfl⟩
  rw [mem_ball_zero_iff, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_lt]
  exact ⟨by unfold intervalCoord; linarith [hu.1], by unfold intervalCoord; linarith [hu.2]⟩

private theorem circleArc_true_not_closed {u : unitInterval} (hu : intervalInside u) :
    circleArc true u ∉ circleChart.symm '' closedBall 0 1 := by
  by_cases h : intervalCoord u = 0
  · rw [circleArc_true_zero u h]
    exact fun ⟨v, _, hv⟩ => circle_pole_notin_range ⟨v, hv⟩
  · rw [circleArc_true_apply u h]
    rintro ⟨v, hv, he⟩
    rw [circle_inv_injective he] at hv
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_inv] at hv
    have ha : |intervalCoord u| < 1 := abs_lt.mpr
      ⟨by unfold intervalCoord; linarith [hu.1], by unfold intervalCoord; linarith [hu.2]⟩
    exact (not_lt_of_ge hv) ((one_lt_inv₀ (abs_pos.mpr h)).2 ha)

private theorem circleArc_match {a b : Bool} {u v : unitInterval}
    (hu : intervalInside u) (h : circleArc a u = circleArc b v) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (circleArc_true_outside v (h ▸ circleArc_false_inside hu)).elim
  · exact (circleArc_true_not_closed hu (h.symm ▸ circleArc_false_closed v)).elim
  · rfl

private theorem sourceTileValue_fold (s : Bool) (z : Exterior sigmaChart) :
    doubleFold (Rim sigmaChart) (sourceTileValue s z) = z := by cases s <;> rfl

private theorem sourceTileValue_match {s t : Bool} {x y : Exterior sigmaChart}
    (hx : x ∉ Rim sigmaChart) (h : sourceTileValue s x = sourceTileValue t y) : s = t := by
  have he : x = y := by simpa only [sourceTileValue_fold] using congrArg (doubleFold _) h
  subst y
  cases s <;> cases t
  · rfl
  · exact (doubleInl_ne_inr hx h).elim
  · exact (doubleInl_ne_inr hx h.symm).elim
  · rfl

private theorem sourceTileExterior_not_rim {q : PuncturedTile} {x : Cube 3}
    (hx : x ∈ cubeInside) : sourceTileExterior q (x 1) (x 2) ∉ Rim sigmaChart := by
  rintro ⟨z, hz, he⟩
  have hle : ‖z‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp hz).le
  rw [Prod.norm_def, max_le_iff] at hle
  have h₁ : circleArc (tileFirst q) (x 1) ∈ circleChart.symm '' closedBall 0 1 :=
    ⟨z.1, mem_closedBall_zero_iff.mpr hle.1, congrArg Prod.fst he⟩
  have h₂ : circleArc (tileSecond q) (x 2) ∈ circleChart.symm '' closedBall 0 1 :=
    ⟨z.2, mem_closedBall_zero_iff.mpr hle.2, congrArg Prod.snd he⟩
  cases q
  · exact circleArc_true_not_closed (hx 1) h₁
  · exact circleArc_true_not_closed (hx 1) h₁
  · exact circleArc_true_not_closed (hx 2) h₂

private theorem tileCoordinates_injective :
    Function.Injective (fun q => (tileFirst q, tileSecond q)) := by
  intro q r h
  cases q <;> cases r <;> simp_all [tileFirst, tileSecond]

private theorem sourceTile_injective (s a : Bool) (q : PuncturedTile) :
    Function.Injective (sourceTile s a q) := by
  intro x y h
  have h₀ : x 0 = y 0 := circleArc_injective a (congrArg Prod.fst h)
  have hh := congrArg (fun z : SourceThree => (doubleFold (Rim sigmaChart) z.2).val) h
  change (doubleFold _ (sourceTileValue s (sourceTileExterior q (x 1) (x 2)))).val =
    (doubleFold _ (sourceTileValue s (sourceTileExterior q (y 1) (y 2)))).val at hh
  simp only [sourceTileValue_fold] at hh
  have h₁ : x 1 = y 1 := circleArc_injective (tileFirst q) (congrArg Prod.fst hh)
  have h₂ : x 2 = y 2 := circleArc_injective (tileSecond q) (congrArg Prod.snd hh)
  funext i
  fin_cases i <;> assumption

private theorem sourceTile_match {s t a b : Bool} {q r : PuncturedTile} {x y : Cube 3}
    (hx : x ∈ cubeInside) (h : sourceTile s a q x = sourceTile t b r y) :
    s = t ∧ a = b ∧ q = r := by
  have hs : s = t :=
    sourceTileValue_match (sourceTileExterior_not_rim hx) (congrArg Prod.snd h)
  have ha : a = b := circleArc_match (hx 0) (congrArg Prod.fst h)
  have hh := congrArg (fun z : SourceThree => (doubleFold (Rim sigmaChart) z.2).val) h
  change (doubleFold _ (sourceTileValue s (sourceTileExterior q (x 1) (x 2)))).val =
    (doubleFold _ (sourceTileValue t (sourceTileExterior r (y 1) (y 2)))).val at hh
  simp only [sourceTileValue_fold] at hh
  exact ⟨hs, ha, tileCoordinates_injective
    (Prod.ext (circleArc_match (hx 1) (congrArg Prod.fst hh))
      (circleArc_match (hx 2) (congrArg Prod.snd hh)))⟩

private theorem pairTile_cover (z : Exterior sigmaChart) :
    ∃ q u v, sourceTileExterior q u v = z := by
  obtain ⟨a, u, hu⟩ := circleArc_cover z.val.1
  obtain ⟨b, v, hv⟩ := circleArc_cover z.val.2
  have hxy : (circleArc a u, circleArc b v) = z.val := Prod.ext hu hv
  cases a <;> cases b
  · by_cases hui : intervalInside u
    · have hvi : ¬ intervalInside v := by
        intro h
        have hp : (circleArc false u, circleArc false v) ∈ sigmaChart.symm '' ball 0 1 := by
          rw [← ball_prod_same, chartProdImage]
          exact ⟨circleArc_false_inside hui, circleArc_false_inside h⟩
        exact z.property (hxy ▸ hp)
      obtain ⟨c, rfl⟩ := interval_not_inside hvi
      exact ⟨.innerOuter, u, _, Subtype.ext (by rw [← hxy]; exact Prod.ext rfl (circleArc_end c))⟩
    · obtain ⟨c, rfl⟩ := interval_not_inside hui
      exact ⟨.outerInner, _, v, Subtype.ext (by rw [← hxy]; exact Prod.ext (circleArc_end c) rfl)⟩
  · exact ⟨.innerOuter, u, v, Subtype.ext hxy⟩
  · exact ⟨.outerInner, u, v, Subtype.ext hxy⟩
  · exact ⟨.outerOuter, u, v, Subtype.ext hxy⟩

private theorem sourceTile_cover (z : SourceThree) : ∃ s a q x, sourceTile s a q x = z := by
  obtain ⟨w, v⟩ := z
  obtain ⟨a, u, hu⟩ := circleArc_cover w
  induction v using Quot.inductionOn with
  | _ v =>
    rcases v with v | v
    · obtain ⟨q, y, z, hz⟩ := pairTile_cover v
      refine ⟨false, a, q, ![u, y, z], Prod.ext hu ?_⟩
      exact congrArg (sourceTileValue false) hz
    · obtain ⟨q, y, z, hz⟩ := pairTile_cover v
      refine ⟨true, a, q, ![u, y, z], Prod.ext hu ?_⟩
      exact congrArg (sourceTileValue true) hz

private theorem cubeInside_open : IsOpen cubeInside := by
  have h : cubeInside = ⋂ i : Fin 3, (fun x : Cube 3 => (x i).val) ⁻¹' Ioo (0 : ℝ) 1 := by
    ext x
    simp [cubeInside, intervalInside]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
    (continuous_subtype_val.comp (continuous_apply i))

private theorem cubeInside_dense : Dense cubeInside := by
  have hd : Dense (setOf intervalInside) := by
    intro x
    rw [closure_subtype]
    have h : Subtype.val '' setOf intervalInside = Ioo (0 : ℝ) 1 := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hy
        exact ⟨⟨y, ⟨hy.1.le, hy.2.le⟩⟩, hy, rfl⟩
    rw [h, closure_Ioo zero_ne_one]
    exact x.property
  convert dense_pi (univ : Set (Fin 3)) (fun _ _ => hd) using 1
  ext x
  simp [cubeInside, Set.pi, mem_setOf_eq] <;> rfl

end SourceTileCharts
section TileFamily

open CubicalCycle SingularSubdivision
open scoped unitInterval

private abbrev TileIndex := Bool × Bool × PuncturedTile

private noncomputable def tileMap (i : TileIndex) : C(Cube 3, SourceThree) :=
  sourceTile i.1 i.2.1 i.2.2

private theorem tileMatch {i j : TileIndex} {x y : Cube 3}
    (hx : x ∈ cubeInside) (h : tileMap i x = tileMap j y) : i = j := by
  obtain ⟨h₁, h₂, h₃⟩ := sourceTile_match hx h
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

private theorem tileCover (z : SourceThree) : ∃ (i : TileIndex) (x : Cube 3), tileMap i x = z := by
  obtain ⟨s, a, q, x, hx⟩ := sourceTile_cover z
  exact ⟨(s, a, q), x, hx⟩

private theorem tileInjective (i : TileIndex) : Function.Injective (tileMap i) :=
  sourceTile_injective _ _ _

private theorem tileInside_open [T2Space SourceThree] (i : TileIndex) :
    IsOpen (tileMap i '' cubeInside) := by
  let K (j : TileIndex) : Set SourceThree :=
    if j = i then tileMap j '' cubeInsideᶜ else range (tileMap j)
  have hK (j : TileIndex) : IsCompact (K j) := by
    by_cases h : j = i
    · simpa [K, h] using (cubeInside_open.isClosed_compl.isCompact.image (tileMap j).continuous)
    · simpa [K, h] using isCompact_range (tileMap j).continuous
  have hcompl : (tileMap i '' cubeInside)ᶜ = ⋃ j, K j := by
    ext z
    constructor
    · intro hz
      obtain ⟨j, x, rfl⟩ := tileCover z
      apply mem_iUnion.mpr
      refine ⟨j, ?_⟩
      by_cases hj : j = i
      · subst j
        rw [show K i = tileMap i '' cubeInsideᶜ from if_pos rfl]
        exact ⟨x, fun hx => hz ⟨x, hx, rfl⟩, rfl⟩
      · rw [show K j = range (tileMap j) from if_neg hj]
        exact mem_range_self x
    · rintro hz ⟨x, hx, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      by_cases hij : j = i
      · subst j
        rw [show K i = tileMap i '' cubeInsideᶜ from if_pos rfl] at hj
        obtain ⟨y, hy, h⟩ := hj
        exact hy ((tileInjective i h).symm ▸ hx)
      · rw [show K j = range (tileMap j) from if_neg hij] at hj
        obtain ⟨y, h⟩ := hj
        exact hij (tileMatch hx h.symm).symm
  rw [← isClosed_compl_iff, hcompl]
  exact (isCompact_iUnion hK).isClosed

private theorem tileInside_meets (U : Set SourceThree) (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ (i : TileIndex) (x : Cube 3), x ∈ cubeInside ∧ tileMap i x ∈ U := by
  obtain ⟨z, hz⟩ := hn
  obtain ⟨i, y, rfl⟩ := tileCover z
  obtain ⟨x, hx⟩ := cubeInside_dense.inter_open_nonempty (tileMap i ⁻¹' U)
    (hU.preimage (tileMap i).continuous) ⟨y, hz⟩
  exact ⟨i, x, hx.2, hx.1⟩

private theorem sheet_preimage_unique {Y : Type} [TopologicalSpace Y]
    (f : C(SourceThree, Y)) (V : Set Y) (e : (f ⁻¹' V) ≃ₜ V)
    (he : ∀ x, (e x).val = f x.val) {x y : SourceThree} (hx : f x ∈ V)
    (h : f x = f y) : x = y := by
  let x' : f ⁻¹' V := ⟨x, hx⟩
  let y' : f ⁻¹' V := ⟨y, by change f y ∈ V; rw [← h]; exact hx⟩
  have heq : e x' = e y' := Subtype.ext ((he x').trans (h.trans (he y').symm))
  exact congrArg Subtype.val (e.injective heq)

private theorem tileSheetChart [T2Space SourceThree] {Y : Type} [TopologicalSpace Y]
    (i : TileIndex) (f : C(SourceThree, Y)) (V : Set Y) (hV : IsOpen V)
    (e : (f ⁻¹' V) ≃ₜ V) (he : ∀ x, (e x).val = f x.val) :
    ∃ (W : Set Y) (w : C(W, Cube 3)), IsOpen W ∧ W ⊆ V ∧
      (∀ y : W, w y ∈ cubeInside ∧ f (tileMap i (w y)) = y.val) ∧
      (∀ x ∈ cubeInside, f (tileMap i x) ∈ V → f (tileMap i x) ∈ W) := by
  let U : Set (f ⁻¹' V) := Subtype.val ⁻¹' (tileMap i '' cubeInside)
  let W : Set Y := Subtype.val '' (e '' U)
  have hW : IsOpen W := hV.isOpenMap_subtype_val _ (e.isOpenMap _
    ((tileInside_open i).preimage continuous_subtype_val))
  have hWV : W ⊆ V := by rintro _ ⟨y, _, rfl⟩; exact y.property
  let E : Cube 3 ≃ₜ range (tileMap i) :=
    ((tileMap i).continuous.isClosedEmbedding (tileInjective i)).isEmbedding.toHomeomorph
  let v (y : W) : V := ⟨y.val, hWV y.property⟩
  have hv : Continuous v := continuous_subtype_val.subtype_mk _
  have hU (y : W) : e.symm (v y) ∈ U := by
    obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := y.property
    have h : e x = v y := Subtype.ext hz
    rwa [← h, e.symm_apply_apply]
  let r (y : W) : range (tileMap i) :=
    ⟨(e.symm (v y)).val, by
      obtain ⟨x, _, hx⟩ := hU y
      exact ⟨x, hx⟩⟩
  have hr : Continuous r := (continuous_subtype_val.comp (e.symm.continuous.comp hv)).subtype_mk _
  let w : C(W, Cube 3) := ⟨E.symm ∘ r, E.symm.continuous.comp hr⟩
  have hw (y : W) : tileMap i (w y) = (e.symm (v y)).val :=
    congrArg Subtype.val (E.apply_symm_apply (r y))
  refine ⟨W, w, hW, hWV, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx, heq⟩ := hU y
    exact ⟨(tileInjective i (heq.trans (hw y).symm)) ▸ hx, by
      rw [hw, ← he, e.apply_symm_apply]⟩
  · intro x hx hf
    let a : f ⁻¹' V := ⟨tileMap i x, hf⟩
    exact ⟨e a, ⟨a, ⟨x, hx, rfl⟩, rfl⟩, he a⟩

end TileFamily
section GridSource

open CubicalCycle SingularSubdivision OrderedSimplex
open scoped unitInterval

private def bitSign (b : Bool) : ℤ := if b then -1 else 1

private def tileSign (i : TileIndex) : ℤ :=
  bitSign i.1 * bitSign i.2.1 * (match i.2.2 with
    | .outerOuter => 1
    | .outerInner => -1
    | .innerOuter => -1)

private theorem tileSign_ne (i : TileIndex) : tileSign i ≠ 0 := by
  rcases i with ⟨s, a, q⟩
  cases s <;> cases a <;> cases q <;> decide

private noncomputable def gridSource (d : Grid 3) :
    Simplex (TopCat.of SourceThree) 3 →₀ ℤ :=
  ∑ i : TileIndex, tileSign i • gridCube d (tileMap i)

private theorem sum_puncturedTile {A : Type*} [AddCommMonoid A] (g : PuncturedTile → A) :
    ∑ q, g q = g .outerOuter + g .outerInner + g .innerOuter := by
  have h : (Finset.univ : Finset PuncturedTile) = {.outerOuter, .outerInner, .innerOuter} := by
    ext q
    cases q <;> simp
  rw [h]
  simp [add_assoc]

set_option maxHeartbeats 800000 in
private theorem gridSource_boundary (d : Grid 3) (hd0 : ∀ i, d i 0 = 0)
    (hd1 : ∀ i, d i 3 = 1) :
    basisBoundary (TopCat.toSSet.obj (TopCat.of SourceThree)) 2 (gridSource d) = 0 := by
  have hcircle s q b := gridFace_congr (X := TopCat.of SourceThree) d 0 b (sourceTile_circle s q b)
  have hin₁ s a b := gridFace_congr (X := TopCat.of SourceThree) d 1 b (sourceTile_in₁ s a b)
  have hin₂ s a b := gridFace_congr (X := TopCat.of SourceThree) d 2 b (sourceTile_in₂ s a b)
  have hrim₁ a b := gridFace_congr (X := TopCat.of SourceThree) d 1 b (sourceTile_rim₁ a b)
  have hrim₂ a b := gridFace_congr (X := TopCat.of SourceThree) d 2 b (sourceTile_rim₂ a b)
  rw [gridSource, map_sum]
  simp only [map_zsmul, gridCube_boundary d _ hd0 hd1,
    Fintype.sum_prod_type, Fintype.sum_bool, sum_puncturedTile]
  norm_num [tileSign, bitSign, tileMap, hcircle, hin₁, hin₂, hrim₁, hrim₂] <;> abel

private def tetraCorners : Fin 6 → Fin 4 → Bits 3 :=
  ![![b000, b100, b110, b111], ![b000, b100, b101, b111],
    ![b000, b010, b110, b111], ![b000, b010, b011, b111],
    ![b000, b001, b101, b111], ![b000, b001, b011, b111]]

private def tetraSign : Fin 6 → ℤ := ![(1 : ℤ), -1, -1, 1, 1, -1]

private theorem fundamentalCube_indexed :
    fundamentalCube = ∑ k : Fin 6, tetraSign k • Finsupp.single (tetraCorners k) 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change fundamentalCube =
    1 • Finsupp.single ![b000, b100, b110, b111] 1 +
      ((-1 : ℤ) • Finsupp.single ![b000, b100, b101, b111] 1 +
      ((-1 : ℤ) • Finsupp.single ![b000, b010, b110, b111] 1 +
      (1 • Finsupp.single ![b000, b010, b011, b111] 1 +
      (1 • Finsupp.single ![b000, b001, b101, b111] 1 +
      ((-1 : ℤ) • Finsupp.single ![b000, b001, b011, b111] 1 + 0)))))
  simp only [fundamentalCube, one_zsmul, neg_zsmul, add_zero]
  abel

private abbrev CubeSimplexIndex := TileIndex × Cell 3 × Fin 6

private noncomputable def cubeSimplex (d : Grid 3) (j : CubeSimplexIndex) :
    C(Δr 3, SourceThree) :=
  ((tileMap j.1).comp (subBox d j.2.1)).comp (cubeAffine (tetraCorners j.2.2))

private def simplexSign (j : CubeSimplexIndex) : ℤ := tileSign j.1 * tetraSign j.2.2

private noncomputable def simplexBasis (d : Grid 3) (j : CubeSimplexIndex) :
    Simplex (TopCat.of SourceThree) 3 →₀ ℤ :=
  Finsupp.single (ofMap (cubeSimplex d j)) 1

set_option maxHeartbeats 800000 in
private theorem gridSource_indexed (d : Grid 3) :
    gridSource d = ∑ j : CubeSimplexIndex, simplexSign j • simplexBasis d j := by
  have hc (i : TileIndex) (j : Cell 3) :
      cubeRealize (X := TopCat.of SourceThree) ((tileMap i).comp (subBox d j)) fundamentalCube =
        ∑ k : Fin 6, tetraSign k • simplexBasis d (i, j, k) := by
    rw [fundamentalCube_indexed, map_sum]
    simp only [map_zsmul, cubeRealize, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      simplexBasis, cubeSimplex]
  simp only [gridSource, gridCube, Fintype.sum_prod_type, hc, Finset.smul_sum, simplexSign, mul_smul]

private noncomputable def gridRemainder (d : Grid 3) (j : CubeSimplexIndex) :
    Simplex (TopCat.of SourceThree) 3 →₀ ℤ :=
  ∑ k ∈ Finset.univ.erase j, simplexSign k • simplexBasis d k

private theorem gridSource_split (d : Grid 3) (j : CubeSimplexIndex) :
    gridSource d = simplexSign j • simplexBasis d j + gridRemainder d j := by
  rw [gridSource_indexed]
  exact (Finset.sum_erase_add Finset.univ (fun k => simplexSign k • simplexBasis d k)
    (Finset.mem_univ j)).symm.trans (add_comm _ _)

private theorem gridRemainder_support (d : Grid 3) (j : CubeSimplexIndex)
    (s : Simplex (TopCat.of SourceThree) 3) (hs : s ∈ (gridRemainder d j).support) :
    ∃ k ≠ j, s = ofMap (cubeSimplex d k) := by
  classical
  by_contra! h
  apply Finsupp.mem_support_iff.mp hs
  simp only [gridRemainder, simplexBasis, Finsupp.finset_sum_apply, Finsupp.smul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finsupp.single_eq_of_ne (h k (Finset.mem_erase.mp hk).1), smul_zero]

end GridSource
section TileWindow

open CubicalCycle SingularSubdivision SimplexColoring
open scoped unitInterval

private structure TileWindow where
  center : Cube 3
  radius : ℝ
  radius_pos : 0 < radius
  lo_pos : ∀ i, radius < (center i).val
  hi_lt : ∀ i, radius < 1 - (center i).val

private def TileWindow.region (B : TileWindow) : Set (Cube 3) :=
  closedBall B.center (2 * B.radius)

private theorem TileWindow.exists_in (U : Set (Cube 3)) (hU : IsOpen U)
    {x : Cube 3} (hx : x ∈ U) (hi : x ∈ cubeInside) :
    ∃ B : TileWindow, B.region ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  let margin (i : Fin 3) := min (x i).val (1 - (x i).val)
  obtain ⟨i, _, hm⟩ := Finset.exists_min_image Finset.univ margin Finset.univ_nonempty
  have hmpos : 0 < margin i := lt_min (hi i).1 (sub_pos.mpr (hi i).2)
  let r := min ε (margin i) / 4
  have hr : 0 < r := div_pos (lt_min hε hmpos) (by norm_num)
  have hrε : 2 * r < ε := by dsimp [r]; linarith [min_le_left ε (margin i)]
  have hrm : r < margin i := by dsimp [r]; linarith [min_le_right ε (margin i)]
  have hl (j : Fin 3) : r < (x j).val :=
    hrm.trans_le ((hm j (Finset.mem_univ j)).trans (min_le_left _ _))
  have hh (j : Fin 3) : r < 1 - (x j).val :=
    hrm.trans_le ((hm j (Finset.mem_univ j)).trans (min_le_right _ _))
  exact ⟨⟨x, r, hr, hl, hh⟩, (closedBall_subset_ball hrε).trans hsub⟩

private def TileWindow.low (B : TileWindow) : Cube 3 := fun i =>
  ⟨(B.center i).val - B.radius, ⟨sub_nonneg.mpr (B.lo_pos i).le,
    by linarith [(B.center i).property.2, B.radius_pos]⟩⟩

private def TileWindow.high (B : TileWindow) : Cube 3 := fun i =>
  ⟨(B.center i).val + B.radius, ⟨by linarith [(B.center i).property.1, B.radius_pos],
    by linarith [B.hi_lt i]⟩⟩

private def TileWindow.cuts (B : TileWindow) : Grid 3 :=
  fun i => ![0, B.low i, B.high i, 1]

private def middleCell : Cell 3 := fun _ => 1

private noncomputable def TileWindow.normCoord (B : TileWindow) (u : Cube 3) (i : Fin 3) : ℝ :=
  ((u i).val - (B.center i).val + B.radius) / (2 * B.radius)

private noncomputable def TileWindow.coordinates (B : TileWindow) : C(Cube 3, AffineFacet) where
  toFun u :=
    ⟨![1 - B.normCoord u 0, B.normCoord u 0 - B.normCoord u 1,
      B.normCoord u 1 - B.normCoord u 2, B.normCoord u 2], by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
          Matrix.cons_val_succ]
        ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    have h (i : Fin 3) : Continuous (fun u => B.normCoord u i) := by
      unfold TileWindow.normCoord
      exact (((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const).add
        continuous_const).div_const _
    intro i
    fin_cases i
    · exact continuous_const.sub (h 0)
    · exact (h 0).sub (h 1)
    · exact (h 1).sub (h 2)
    · exact h 2

private theorem TileWindow.mem_region_of_normCoord (B : TileWindow) (u : Cube 3)
    (h : ∀ i, -(1 / 2 : ℝ) ≤ B.normCoord u i ∧ B.normCoord u i ≤ 3 / 2) :
    u ∈ B.region := by
  have hp : 0 < 2 * B.radius := by linarith [B.radius_pos]
  apply mem_closedBall.mpr
  rw [dist_pi_le_iff hp.le]
  intro i
  change |(u i).val - (B.center i).val| ≤ 2 * B.radius
  have hl := (le_div_iff₀ hp).mp (h i).1
  have hh := (div_le_iff₀ hp).mp (h i).2
  exact abs_le.mpr ⟨by linarith [hl], by linarith [hh]⟩

private theorem TileWindow.clippedMin_outside (B : TileWindow) (u : Cube 3) (hu : u ∉ B.region) :
    clippedMin (B.coordinates u) ≤ -(1 / 12 : ℝ) := by
  by_contra! hm
  have h (i : Fin 4) := hm.trans_le (clippedMin_le (B.coordinates u) i)
  have h0 : -(1 / 12 : ℝ) < 1 - B.normCoord u 0 := h 0
  have h1 : -(1 / 12 : ℝ) < B.normCoord u 0 - B.normCoord u 1 := h 1
  have h2 : -(1 / 12 : ℝ) < B.normCoord u 1 - B.normCoord u 2 := h 2
  have h3 : -(1 / 12 : ℝ) < B.normCoord u 2 := h 3
  apply hu
  apply B.mem_region_of_normCoord
  intro i
  fin_cases i
  · change -(1 / 2 : ℝ) ≤ B.normCoord u 0 ∧ B.normCoord u 0 ≤ 3 / 2
    constructor <;> linarith
  · change -(1 / 2 : ℝ) ≤ B.normCoord u 1 ∧ B.normCoord u 1 ≤ 3 / 2
    constructor <;> linarith
  · change -(1 / 2 : ℝ) ≤ B.normCoord u 2 ∧ B.normCoord u 2 ≤ 3 / 2
    constructor <;> linarith

private theorem TileWindow.normCoord_middle (B : TileWindow) (u : Cube 3) (i : Fin 3) :
    B.normCoord (subBox B.cuts middleCell u) i = (u i).val := by
  have hp : 2 * B.radius ≠ 0 := by linarith [B.radius_pos]
  apply (div_eq_iff hp).2
  change ((1 - (u i).val) * ((B.center i).val - B.radius) +
    (u i).val * ((B.center i).val + B.radius)) - (B.center i).val + B.radius =
      (u i).val * (2 * B.radius)
  ring

private theorem TileWindow.middle_mem_region (B : TileWindow) (u : Cube 3) :
    subBox B.cuts middleCell u ∈ B.region := by
  apply B.mem_region_of_normCoord
  intro i
  rw [B.normCoord_middle]
  exact ⟨by linarith [(u i).property.1], by linarith [(u i).property.2]⟩

private theorem TileWindow.positive_normCoord (B : TileWindow) (u : Cube 3)
    (h : ∀ i, 0 < (B.coordinates u).val i) :
    (∀ i, 0 < B.normCoord u i ∧ B.normCoord u i < 1) ∧ StrictAnti (B.normCoord u) := by
  have h0 : 0 < 1 - B.normCoord u 0 := h 0
  have h1 : 0 < B.normCoord u 0 - B.normCoord u 1 := h 1
  have h2 : 0 < B.normCoord u 1 - B.normCoord u 2 := h 2
  have h3 : 0 < B.normCoord u 2 := h 3
  constructor
  · intro i
    fin_cases i
    · change 0 < B.normCoord u 0 ∧ B.normCoord u 0 < 1
      constructor <;> linarith
    · change 0 < B.normCoord u 1 ∧ B.normCoord u 1 < 1
      constructor <;> linarith
    · change 0 < B.normCoord u 2 ∧ B.normCoord u 2 < 1
      constructor <;> linarith
  · intro i j hij
    have h01 : B.normCoord u 1 < B.normCoord u 0 := by linarith
    have h02 : B.normCoord u 2 < B.normCoord u 0 := by linarith
    have h12 : B.normCoord u 2 < B.normCoord u 1 := by linarith
    fin_cases i <;> fin_cases j <;> first
      | exact h01
      | exact h02
      | exact h12
      | norm_num at hij

private theorem TileWindow.cell_eq_middle (B : TileWindow) (j : Cell 3) (u : Cube 3)
    (h : ∀ i, 0 < B.normCoord (subBox B.cuts j u) i ∧
      B.normCoord (subBox B.cuts j u) i < 1) : j = middleCell := by
  have hp : 0 < 2 * B.radius := by linarith [B.radius_pos]
  funext i
  have h₀ := (lt_div_iff₀ hp).mp (h i).1
  have h₁ := (div_lt_iff₀ hp).mp (h i).2
  change 0 * _ < (subBox B.cuts j u i).val - (B.center i).val + B.radius at h₀
  change (subBox B.cuts j u i).val - (B.center i).val + B.radius < 1 * _ at h₁
  have hval : (subBox B.cuts j u i).val =
      (1 - (u i).val) * (B.cuts i (j i).castSucc).val +
        (u i).val * (B.cuts i (j i).succ).val := rfl
  rw [hval] at h₀ h₁
  generalize j i = a at h₀ h₁ ⊢
  fin_cases a
  · exfalso
    change 0 * _ < ((1 - (u i).val) * 0 + (u i).val * ((B.center i).val - B.radius)) -
      (B.center i).val + B.radius at h₀
    nlinarith [mul_nonneg (sub_nonneg.mpr (u i).property.2) (sub_nonneg.mpr (B.lo_pos i).le)]
  · rfl
  · exfalso
    change ((1 - (u i).val) * ((B.center i).val + B.radius) + (u i).val * 1) -
      (B.center i).val + B.radius < 1 * _ at h₁
    have hhi : (B.center i).val + B.radius ≤ 1 := (B.high i).property.2
    nlinarith [mul_nonneg (u i).property.1 (sub_nonneg.mpr hhi)]

private theorem tetraCorners_reversed (k : Fin 6) (hk : k ≠ 0) :
    ∃ i j : Fin 3, i < j ∧ ∀ v : Fin 4, tetraCorners k v i = true → tetraCorners k v j = true := by
  fin_cases k
  · exact (hk rfl).elim
  all_goals decide

private theorem tetra_eq_selected (k : Fin 6) (x : Δr 3)
    (h : StrictAnti fun i => (cubeAffine (tetraCorners k) x i).val) : k = 0 := by
  by_contra hk
  obtain ⟨i, j, hij, hv⟩ := tetraCorners_reversed k hk
  apply (not_le_of_gt (h hij))
  change (∑ v, x.val v • corner (tetraCorners k v) i) ≤
    ∑ v, x.val v • corner (tetraCorners k v) j
  apply Finset.sum_le_sum
  intro v _
  rw [smul_eq_mul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (x.property.1 v)
  cases hc : tetraCorners k v i
  · cases hd : tetraCorners k v j <;> simp [corner, hc, hd]
  · simp [corner, hc, hv v hc]

-- Strict positivity of all four barycentric coordinates isolates the selected tetrahedron.
private theorem TileWindow.simplex_eq_selected (B : TileWindow) (j : Cell 3) (k : Fin 6) (x : Δr 3)
    (h : ∀ i, 0 < (B.coordinates (subBox B.cuts j (cubeAffine (tetraCorners k) x))).val i) :
    j = middleCell ∧ k = 0 := by
  obtain ⟨h₁, h₂⟩ := B.positive_normCoord _ h
  have hj := B.cell_eq_middle j _ h₁
  subst j
  refine ⟨rfl, tetra_eq_selected k x ?_⟩
  intro i j hij
  have h := h₂ hij
  rwa [B.normCoord_middle, B.normCoord_middle] at h

private theorem selected_corner_values (x : Δr 3) :
    (cubeAffine (tetraCorners 0) x 0).val = x.val 1 + (x.val 2 + x.val 3) ∧
    (cubeAffine (tetraCorners 0) x 1).val = x.val 2 + x.val 3 ∧
    (cubeAffine (tetraCorners 0) x 2).val = x.val 3 := by
  refine ⟨?_, ?_, ?_⟩
  · change (∑ i : Fin 4, x.val i * corner (tetraCorners 0 i) 0) = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change x.val 0 * 0 + (x.val 1 * 1 + (x.val 2 * 1 + x.val 3 * 1)) = _
    ring
  · change (∑ i : Fin 4, x.val i * corner (tetraCorners 0 i) 1) = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change x.val 0 * 0 + (x.val 1 * 0 + (x.val 2 * 1 + x.val 3 * 1)) = _
    ring
  · change (∑ i : Fin 4, x.val i * corner (tetraCorners 0 i) 2) = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change x.val 0 * 0 + (x.val 1 * 0 + (x.val 2 * 0 + x.val 3 * 1)) = _
    ring

private theorem TileWindow.selected_coordinates (B : TileWindow) (x : Δr 3) :
    B.coordinates (subBox B.cuts middleCell (cubeAffine (tetraCorners 0) x)) =
      ⟨x.val, x.property.2⟩ := by
  apply Subtype.ext
  funext i
  let u := subBox B.cuts middleCell (cubeAffine (tetraCorners 0) x)
  obtain ⟨h0, h1, h2⟩ := selected_corner_values x
  have h0 := (B.normCoord_middle (cubeAffine (tetraCorners 0) x) 0).trans h0
  have h1 := (B.normCoord_middle (cubeAffine (tetraCorners 0) x) 1).trans h1
  have h2 := (B.normCoord_middle (cubeAffine (tetraCorners 0) x) 2).trans h2
  change B.normCoord u 0 = _ at h0
  change B.normCoord u 1 = _ at h1
  change B.normCoord u 2 = _ at h2
  have hs : x.val 0 + (x.val 1 + (x.val 2 + x.val 3)) = 1 := by
    have hsum := x.property.2
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
    exact hsum
  fin_cases i
  · change 1 - B.normCoord u 0 = x.val 0
    linarith
  · change B.normCoord u 0 - B.normCoord u 1 = x.val 1
    linarith
  · change B.normCoord u 1 - B.normCoord u 2 = x.val 2
    linarith
  · exact h2

end TileWindow
section SheetDetection

open CubicalCycle SingularSubdivision SimplexColoring
open scoped unitInterval

private noncomputable def sphereTip : SimplexSphere :=
  ⟨stdSimplex.vertex 0, ⟨1, by simp [stdSimplex.vertex]⟩⟩

private theorem sphereTip_offFacet : OffFacet sphereTip := by
  exact ⟨0, by simp [sphereTip, stdSimplex.vertex]⟩

set_option maxHeartbeats 1200000 in
private theorem nonzero_of_single_sheet
    (f : C(UnitSphere 1 × SigmaTwo, Target)) (V : Set Target)
    (hV : IsOpen V) (hVne : V.Nonempty)
    (e : (f ⁻¹' V) ≃ₜ V) (he : ∀ x, (e x).val = f x.val) :
    integralHomologyThree.map (TopCat.ofHom f) ≠ 0 := by
  classical
  letI : T2Space SigmaTwo := doubleT2 (rimClosed sigmaChart
    (productChart_target (sphereChart_target 1) (sphereChart_target 1)))
  letI : T2Space Target := doubleT2 (rimClosed targetChart
    (productChart_target (sphereChart_target 2) (sphereChart_target 1)))
  have hpre : (f ⁻¹' V).Nonempty := by
    obtain ⟨y, hy⟩ := hVne
    exact ⟨(e.symm ⟨y, hy⟩).val, (e.symm ⟨y, hy⟩).property⟩
  obtain ⟨i, x, hxi, hxV⟩ := tileInside_meets (f ⁻¹' V) (hV.preimage f.continuous) hpre
  obtain ⟨W, w, hW, hWV, hw, hWmem⟩ := tileSheetChart i f V hV e he
  let U : Set (Cube 3) := cubeInside ∩ (f.comp (tileMap i)) ⁻¹' V
  have hU : IsOpen U := cubeInside_open.inter (hV.preimage (f.comp (tileMap i)).continuous)
  obtain ⟨B, hB⟩ := TileWindow.exists_in U hU ⟨hxi, hxV⟩ hxi
  -- The collar reaches the constant tip before the edge of the chart.
  let K : Set Target := (f.comp (tileMap i)) '' B.region
  have hregion : IsCompact B.region := isClosed_closedBall.isCompact
  have hK : IsClosed K := (hregion.image (f.comp (tileMap i)).continuous).isClosed
  have hKW : K ⊆ W := by
    rintro y ⟨u, hu, rfl⟩
    exact hWmem u (hB hu).1 (hB hu).2
  have hε : (0 : ℝ) < 1 / 12 := by norm_num
  let localMap : C(W, SimplexSphere) := (facetCollar hε).comp (B.coordinates.comp w)
  have hl (y : W) (hy : y.val ∉ K) : localMap y = sphereTip := by
    have hout : w y ∉ B.region := fun h => hy ⟨w y, h, (hw y).2⟩
    apply Subtype.ext
    exact facetCollar_tip hε _ (B.clippedMin_outside _ hout)
  obtain ⟨g, hg, hgout⟩ := extend_constant_of_closed_support W K hW hK hKW localMap sphereTip hl
  let j : CubeSimplexIndex := (i, middleCell, 0)
  have ha : simplexSign j ≠ 0 := by
    change tileSign i * 1 ≠ 0
    simpa only [mul_one] using tileSign_ne i
  have hc := gridSource_boundary B.cuts (fun _ => rfl) (fun _ => rfl)
  rw [gridSource_split B.cuts j] at hc
  refine nonzero_of_mapped_facet f g (ofMap (cubeSimplex B.cuts j)) (gridRemainder B.cuts j)
    (simplexSign j) ha hc ?_ ?_
  · apply ContinuousMap.ext
    intro t
    let u := subBox B.cuts middleCell (cubeAffine (tetraCorners 0) t)
    have hu := hB (B.middle_mem_region (cubeAffine (tetraCorners 0) t))
    let y : W := ⟨f (tileMap i u), hWmem u hu.1 hu.2⟩
    have hxy : w y = u := by
      apply tileInjective i
      exact sheet_preimage_unique f V e he (by rw [(hw y).2]; exact hWV y.property) (hw y).2
    simp only [ContinuousMap.comp_apply, asMap_ofMap]
    change g y.val = facet t
    rw [hg y]
    change facetCollar hε (B.coordinates (w y)) = facet t
    rw [hxy, B.selected_coordinates t]
    exact facetCollar_eq_facet hε t
  · intro s hs t
    obtain ⟨k, hk, rfl⟩ := gridRemainder_support B.cuts j s hs
    rw [asMap_ofMap]
    let u := subBox B.cuts k.2.1 (cubeAffine (tetraCorners k.2.2) t)
    let z := f (tileMap k.1 u)
    change OffFacet (g z)
    by_cases hz : z ∈ W
    · let y : W := ⟨z, hz⟩
      change OffFacet (g y.val)
      rw [hg y]
      change OffFacet (facetCollar hε (B.coordinates (w y)))
      apply facetCollar_offFacet hε
      by_contra! hpos
      have heq : tileMap i (w y) = tileMap k.1 u :=
        sheet_preimage_unique f V e he (by rw [(hw y).2]; exact hWV y.property) (hw y).2
      have hi : i = k.1 := tileMatch (hw y).1 heq
      have hwu : w y = u := tileInjective i (by simpa only [← hi] using heq)
      have hk' := B.simplex_eq_selected k.2.1 k.2.2 t (by
        change ∀ l, 0 < (B.coordinates (w y)).val l at hpos
        simpa only [hwu] using hpos)
      exact hk (Prod.ext hi.symm (Prod.ext hk'.1 hk'.2))
    · rw [hgout z (fun h => hz (hKW h))]
      exact sphereTip_offFacet

end SheetDetection
theorem OMA.solution : type_of% @OMA.S_mo_236233.main := by
  obtain ⟨f, hf, V, hV, hVne, hdisj, hsheet⟩ := halfMap
  letI : CompactSpace (Exterior sigmaChart) :=
    exteriorCompact sigmaChart (productChart_target (sphereChart_target 1) (sphereChart_target 1))
  letI : CompactSpace SigmaTwo := doubleCompact (Rim sigmaChart)
  letI : T2Space Target :=
    doubleT2 (rimClosed targetChart (productChart_target (sphereChart_target 2) (sphereChart_target 1)))
  let F := mapDouble f hf
  let U := doubleInl (Rim targetChart) '' V
  have hU : IsOpen U := doubleInl_image_open hV hdisj
  have hne : U.Nonempty := hVne.image _
  have hunique : ∀ z ∈ U, ∃! x, F x = z := by
    rintro _ ⟨z, hz, rfl⟩
    exact double_existsUnique f hf (disjoint_left.mp hdisj hz) (hsheet z hz)
  obtain ⟨e, he⟩ := sheetHomeomorph F U hunique
  exact ⟨F, nonzero_of_single_sheet F U hU hne e he⟩
