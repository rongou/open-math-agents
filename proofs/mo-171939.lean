import OMAStatements.S_mo_171939

open Set Filter TensorProduct
open scoped Topology TensorProduct Pointwise
open OMA.S_mo_171939

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {E F : Type*} [AddCommGroup E] [AddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
  [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ E] [ContinuousSMul ℝ F]

private theorem scaled_mem_nhds {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [ContinuousSMul ℝ G]
    {A : Set G} (hA : A ∈ 𝓝 0) (c : ℝ) : {x : G | c • x ∈ A} ∈ 𝓝 0 := by
  have hc : Tendsto (fun x : G => c • x) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const_smul c : Continuous (fun x : G => c • x)).continuousAt
      (x := (0 : G))).tendsto
  exact hc hA

private theorem exists_scale_mem {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [ContinuousSMul ℝ G]
    {A : Set G} (hA : A ∈ 𝓝 0) (x : G) : ∃ t : ℝ, t • x ∈ A ∧ t ≠ 0 := by
  have hcont : Continuous fun t : ℝ => t • x := by fun_prop
  have hlim : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hmem : {t : ℝ | t • x ∈ A} ∈ 𝓝 0 := hlim hA
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨r / 2, hsub ?_, ne_of_gt (half_pos hr)⟩
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos (half_pos hr), abs_of_pos hr] using (half_lt_self hr)

omit [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] in
private theorem projective_inductive {D : Set (E ⊗[𝕜] F)} (h : ProjectiveDisk D) :
    InductiveDisk D := by
  obtain ⟨hD, A, B, hA, hB, hAB⟩ := h
  refine ⟨hD, ?_, ?_⟩
  · intro x
    obtain ⟨t, ht, ht0⟩ := exists_scale_mem hA x
    refine mem_of_superset (scaled_mem_nhds hB t⁻¹) ?_
    intro y hy
    change x ⊗ₜ[𝕜] y ∈ D
    simpa only [← smul_tmul', tmul_smul, smul_smul, inv_mul_cancel₀ ht0, one_smul] using
      hAB (t • x) ht (t⁻¹ • y) hy
  · intro y
    obtain ⟨t, ht, ht0⟩ := exists_scale_mem hB y
    refine mem_of_superset (scaled_mem_nhds hA t⁻¹) ?_
    intro x hx
    change x ⊗ₜ[𝕜] y ∈ D
    simpa only [← smul_tmul', tmul_smul, smul_smul, mul_inv_cancel₀ ht0, one_smul] using
      hAB (t⁻¹ • x) hx (t • y) ht

omit [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] in
private theorem hull_characterization :
    TensorTopologiesAgree (𝕜 := 𝕜) (E := E) (F := F) ↔ HullCriterion (𝕜 := 𝕜) (E := E) (F := F) := by
  constructor
  · intro hagree U V hU hV
    let D := absConvexHull ℝ (sliceTensors (𝕜 := 𝕜) U V)
    have hD : InductiveDisk D := by
      refine ⟨absConvex_absConvexHull, ?_, ?_⟩
      · intro x
        exact mem_of_superset (hV x) fun y hy =>
          subset_absConvexHull ⟨x, y, Or.inr hy, rfl⟩
      · intro y
        exact mem_of_superset (hU y) fun x hx =>
          subset_absConvexHull ⟨x, y, Or.inl hx, rfl⟩
    exact ((hagree D).mp hD).2
  · intro htest D
    refine ⟨?_, projective_inductive⟩
    rintro ⟨hD, hV, hU⟩
    obtain ⟨A, B, hA, hB, hAB⟩ :=
      htest (fun y => {x | x ⊗ₜ[𝕜] y ∈ D}) (fun x => {y | x ⊗ₜ[𝕜] y ∈ D}) hU hV
    refine ⟨hD, A, B, hA, hB, fun x hx y hy => absConvexHull_min ?_ hD (hAB x hx y hy)⟩
    rintro z ⟨a, b, h, rfl⟩
    exact h.elim id id

omit [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ E] in
private theorem disk_absorbent {D : Set (E ⊗[𝕜] F)} (hD : InductiveDisk D) :
    Absorbent ℝ D := by
  have h0 : (0 : E ⊗[𝕜] F) ∈ D := by simpa using mem_of_mem_nhds (hD.2.1 (0 : E))
  have hall (z : E ⊗[𝕜] F) : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • z ∈ D := by
    induction z using TensorProduct.induction_on with
    | zero =>
      exact Eventually.of_forall fun t => by simpa using h0
    | tmul x y =>
      have hcont : Continuous fun t : ℝ => t • y := by fun_prop
      have hlim : Tendsto (fun t : ℝ => t • y) (𝓝 (0 : ℝ)) (𝓝 (0 : F)) := by
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      have ht : {t : ℝ | t • y ∈ {w : F | x ⊗ₜ[𝕜] w ∈ D}} ∈ 𝓝 0 :=
        hlim (hD.2.1 x)
      filter_upwards [show ∀ᶠ t : ℝ in 𝓝 0, x ⊗ₜ[𝕜] (t • y) ∈ D from ht] with t ht
      rw [← tmul_smul]
      exact ht
    | add z w hz hw =>
      have hcont : Continuous fun t : ℝ => (2 : ℝ) * t := by fun_prop
      have ht : Tendsto (fun t : ℝ => (2 : ℝ) * t) (𝓝 0) (𝓝 0) := by
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      filter_upwards [ht.eventually hz, ht.eventually hw] with t htz htw
      have hconv : Convex ℝ D := hD.1.2
      have hm := hconv htz htw (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num)
      simpa only [smul_add, smul_smul, show (1 / 2 : ℝ) * (2 * t) = t by ring] using hm
  exact absorbent_iff_eventually_nhdsNE_zero.mpr fun z => (hall z).filter_mono inf_le_left

private theorem gauge_comp_continuous {G H : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [AddCommGroup H] [Module ℝ H]
    {D : Set H} (p : Seminorm ℝ H) (hp : ⇑p = gauge D)
    (f : G →ₗ[ℝ] H) (hA : f ⁻¹' D ∈ 𝓝 0) : Continuous (p.comp f) := by
  let A := f ⁻¹' D
  have hle (x : G) : p (f x) ≤ gauge A x := by
    rw [hp]
    by_contra! h
    obtain ⟨r, hr, hlt, w, hw, heq⟩ := exists_lt_of_gauge_lt (absorbent_nhds_zero hA) h
    have hmem : f x ∈ r • D := by
      refine ⟨f w, hw, ?_⟩
      change r • f w = f x
      rw [← map_smul]
      exact congrArg f heq
    exact (not_le_of_gt hlt) (gauge_le_of_mem hr.le hmem)
  apply (p.comp f).continuous_of_continuousAt_zero
  have hg : Tendsto (gauge A) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_gauge_zero hA).tendsto
  have hp0 : Tendsto (fun x => p (f x)) (𝓝 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun x => apply_nonneg _ _) hle
  change Tendsto (fun x => p (f x)) (𝓝 0) (𝓝 (p (f 0)))
  simpa only [map_zero] using hp0

omit [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
private theorem gauge_tmul_continuous {D : Set (E ⊗[𝕜] F)} (hD : InductiveDisk D)
    (p : Seminorm ℝ (E ⊗[𝕜] F)) (hp : ⇑p = gauge D) (y : F) :
    Continuous fun x : E => p (x ⊗ₜ[𝕜] y) :=
  gauge_comp_continuous p hp (((TensorProduct.mk 𝕜 E F).flip y).restrictScalars ℝ) (hD.2.2 y)

omit [IsTopologicalAddGroup F] in
private theorem baire_agreement [BaireSpace E] [FirstCountableTopology F] :
    TensorTopologiesAgree (𝕜 := 𝕜) (E := E) (F := F) := by
  intro D
  refine ⟨fun hD => ?_, projective_inductive⟩
  have hAbs := disk_absorbent hD
  let p : Seminorm ℝ (E ⊗[𝕜] F) := gaugeSeminorm hD.1.1 hD.1.2 hAbs
  obtain ⟨V, hV, _⟩ := (𝓝 (0 : F)).exists_antitone_basis
  let C (n : ℕ) := {x : E | ∀ y ∈ V n, p (x ⊗ₜ[𝕜] y) ≤ 1}
  have hclosed (n : ℕ) : IsClosed (C n) := by
    rw [show C n = ⋂ y : V n, {x : E | p (x ⊗ₜ[𝕜] (y : F)) ≤ 1} by ext x; simp [C]]
    exact isClosed_iInter fun y => isClosed_le (gauge_tmul_continuous hD p rfl y) continuous_const
  have hcover : ⋃ n, C n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, _, hn⟩ := hV.mem_iff.mp (hD.2.1 x)
    exact mem_iUnion.mpr ⟨n, fun y hy => gauge_le_one_of_mem (hn hy)⟩
  obtain ⟨n, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let A : Set E := {x | (3 : ℝ) • x + a ∈ interior (C n)}
  have hA : A ∈ 𝓝 0 := by
    have hf : Continuous fun x : E => (3 : ℝ) • x + a := by fun_prop
    exact hf.continuousAt.tendsto (by simpa using isOpen_interior.mem_nhds ha)
  refine ⟨hD.1, A, V n, hA, hV.mem_of_mem (by trivial), ?_⟩
  intro x hx y hy
  have h₁ := (interior_subset hx : (3 : ℝ) • x + a ∈ C n) y hy
  have h₂ := (interior_subset ha : a ∈ C n) y hy
  rw [add_tmul, ← smul_tmul'] at h₁
  have hbound :=
    map_add_le_add p ((3 : ℝ) • (x ⊗ₜ[𝕜] y) + a ⊗ₜ[𝕜] y) (-(a ⊗ₜ[𝕜] y))
  rw [add_neg_cancel_right, map_neg_eq_map, map_smul_eq_mul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at hbound
  have hlt : gauge D (x ⊗ₜ[𝕜] y) < 1 := by
    change p (x ⊗ₜ[𝕜] y) < 1
    linarith
  exact setOfPred_gauge_lt_one_subset_self hD.1.2
    (by simpa using mem_of_mem_nhds (hD.2.1 (0 : E))) hAbs hlt

private theorem norm_lt_of_scaled_bound {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℝ G] {ε : ℝ} {r : G} (hε : 0 < ε)
    (h : ‖(2 / ε : ℝ) • r‖ ≤ 1) : ‖r‖ < ε := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / ε), div_mul_eq_mul_div,
    div_le_iff₀ hε, one_mul] at h
  linarith

private theorem norm_bound_mem_filter {G H : Type*} [SeminormedAddCommGroup H]
    {f : G → H} {l : Filter G}
    (h : Tendsto f l (𝓝 0)) : {z | ‖f z‖ ≤ 1} ∈ l := by
  have hball : Metric.closedBall (0 : H) 1 ∈ Filter.map f l :=
    h (Metric.closedBall_mem_nhds (0 : H) zero_lt_one)
  change f ⁻¹' Metric.closedBall (0 : H) 1 ∈ l at hball
  simpa only [Metric.closedBall, dist_zero_right, preimage_ofPred_eq] using hball

private theorem linear_continuous_of_unit_bound {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    (L : G →ₗ[ℝ] 𝕜) {A : Set G} (hA : A ∈ 𝓝 0) (h : ∀ x ∈ A, ‖L x‖ ≤ 1) :
    Continuous L := by
  apply continuous_of_continuousAt_zero L
  change Tendsto L (𝓝 0) (𝓝 (L 0))
  rw [map_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [scaled_mem_nhds hA (2 / ε)] with x hx
  rw [dist_zero_right]
  apply norm_lt_of_scaled_bound hε
  simpa only [map_smul] using h _ hx

omit [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [ContinuousSMul ℝ F] in
private theorem rectangle_continuous {G : Type*} [SeminormedAddCommGroup G]
    [Module 𝕜 G] [NormedSpace ℝ G] [IsScalarTower ℝ 𝕜 G]
    (L : (E ⊗[𝕜] F) →ₗ[𝕜] G)
    (hleft : ∀ y : F, Continuous fun x : E => L (x ⊗ₜ[𝕜] y))
    (hright : ∀ x : E, Continuous fun y : F => L (x ⊗ₜ[𝕜] y))
    {A : Set E} {B : Set F} (hA : A ∈ 𝓝 0) (hB : B ∈ 𝓝 0)
    (h : ∀ x ∈ A, ∀ y ∈ B, ‖L (x ⊗ₜ[𝕜] y)‖ ≤ 1) :
    Continuous fun z : E × F => L (z.1 ⊗ₜ[𝕜] z.2) := by
  have hzero : Tendsto (fun z : E × F => L (z.1 ⊗ₜ[𝕜] z.2)) (𝓝 (0, 0)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hrect : {x : E | (2 / ε) • x ∈ A} ×ˢ B ∈ 𝓝 ((0 : E), (0 : F)) := by
      rw [nhds_prod_eq]
      exact prod_mem_prod (scaled_mem_nhds hA (2 / ε)) hB
    filter_upwards [hrect] with z hz
    rw [dist_zero_right]
    apply norm_lt_of_scaled_bound hε
    let L' := L.restrictScalars ℝ
    have hb := h _ hz.1 _ hz.2
    rw [← smul_tmul'] at hb
    change ‖L' ((2 / ε) • (z.1 ⊗ₜ[𝕜] z.2))‖ ≤ 1 at hb
    rwa [map_smul] at hb
  apply continuous_iff_continuousAt.mpr
  intro a
  have hshift : Continuous fun z : E × F => (z.1 - a.1, z.2 - a.2) := by fun_prop
  have hshift' : Tendsto (fun z : E × F => (z.1 - a.1, z.2 - a.2))
      (𝓝 a) (𝓝 (0, 0)) := by simpa using (hshift.continuousAt (x := a)).tendsto
  have hl := ((hleft a.2).comp continuous_fst).continuousAt (x := a)
  have hr := ((hright a.1).comp continuous_snd).continuousAt (x := a)
  have ht := (((hzero.comp hshift').add hl.tendsto).add hr.tendsto).sub
    (tendsto_const_nhds (x := L (a.1 ⊗ₜ[𝕜] a.2)))
  simp only [Function.comp_apply, zero_add, add_sub_cancel_right] at ht
  exact ht.congr fun z => by simp only [sub_tmul, tmul_sub, map_sub]; abel

private theorem polar_characterization :
    ScalarFormsAgree (𝕜 := 𝕜) (E := E) (F := F) ↔ PolarCriterion (𝕜 := 𝕜) (E := E) (F := F) := by
  constructor
  · intro hagree U V hU hV L hbound
    have hleft (y : F) : Continuous fun x : E => L (x ⊗ₜ[𝕜] y) :=
      linear_continuous_of_unit_bound ((L.comp ((TensorProduct.mk 𝕜 E F).flip y)).restrictScalars ℝ)
        (hU y) fun x hx => hbound _ (subset_absConvexHull ⟨x, y, Or.inl hx, rfl⟩)
    have hright (x : E) : Continuous fun y : F => L (x ⊗ₜ[𝕜] y) :=
      linear_continuous_of_unit_bound ((L.comp (TensorProduct.mk 𝕜 E F x)).restrictScalars ℝ)
        (hV x) fun y hy => hbound _ (subset_absConvexHull ⟨x, y, Or.inr hy, rfl⟩)
    have hnhds : {z : E × F | ‖L (z.1 ⊗ₜ[𝕜] z.2)‖ ≤ 1} ∈ 𝓝 ((0 : E), (0 : F)) := by
      have hlim := ((hagree L hright hleft).continuousAt (x := ((0 : E), (0 : F)))).tendsto
      rw [show L ((0 : E) ⊗ₜ[𝕜] (0 : F)) = 0 by simp] at hlim
      exact norm_bound_mem_filter hlim
    rw [nhds_prod_eq] at hnhds
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hnhds
    exact ⟨A, B, hA, hB, fun x hx y hy => show (x, y) ∈ _ from hAB ⟨hx, hy⟩⟩
  · intro htest L hright hleft
    let U y := {x : E | ‖L (x ⊗ₜ[𝕜] y)‖ ≤ 1}
    let V x := {y : F | ‖L (x ⊗ₜ[𝕜] y)‖ ≤ 1}
    have hU (y : F) : U y ∈ 𝓝 0 := by
      have hlim : Tendsto (fun x : E => L (x ⊗ₜ[𝕜] y)) (𝓝 0) (𝓝 0) := by
        simpa using ((hleft y).continuousAt (x := (0 : E))).tendsto
      exact norm_bound_mem_filter hlim
    have hV (x : E) : V x ∈ 𝓝 0 := by
      have hlim : Tendsto (fun y : F => L (x ⊗ₜ[𝕜] y)) (𝓝 0) (𝓝 0) := by
        simpa using ((hright x).continuousAt (x := (0 : F))).tendsto
      exact norm_bound_mem_filter hlim
    let p : Seminorm ℝ (E ⊗[𝕜] F) := (normSeminorm ℝ 𝕜).comp (L.restrictScalars ℝ)
    have hbound : ∀ z ∈ absConvexHull ℝ (sliceTensors (𝕜 := 𝕜) U V), ‖L z‖ ≤ 1 := by
      have hsub : sliceTensors (𝕜 := 𝕜) U V ⊆ p.closedBall 0 1 := by
        rintro _ ⟨x, y, hxy, rfl⟩
        rw [Seminorm.mem_closedBall_zero]
        change ‖L (x ⊗ₜ[𝕜] y)‖ ≤ 1
        rcases hxy with hx | hy
        · exact hx
        · exact hy
      intro z hz
      have hmem := absConvexHull_min hsub
        ⟨p.balanced_closedBall_zero 1, p.convex_closedBall 0 1⟩ hz
      simpa [Seminorm.mem_closedBall, p] using hmem
    obtain ⟨A, B, hA, hB, hAB⟩ := htest U V hU hV L hbound
    exact rectangle_continuous L hleft hright hA hB hAB

private theorem gauge_linear_continuous {G H : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    [AddCommGroup H] [Module ℝ H] {D : Set H} (p : Seminorm ℝ H) (hp : ⇑p = gauge D)
    (f : G →ₗ[ℝ] H) (hf : f ⁻¹' D ∈ 𝓝 0) :
    letI := p.toSeminormedAddCommGroup
    Continuous f := by
  letI := p.toSeminormedAddCommGroup
  refine continuous_of_continuousAt_zero f ?_
  have h := (gauge_comp_continuous p hp f hf).continuousAt (x := (0 : G)).tendsto
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with x hx
  simp only [map_zero, dist_zero_right, Real.norm_of_nonneg (apply_nonneg _ _)] at hx
  rw [map_zero, dist_zero_right]
  exact hx

set_option maxHeartbeats 800000 in
private theorem targets_characterization :
    TensorTopologiesAgree (𝕜 := 𝕜) (E := E) (F := F) ↔
      SeminormedTargetsAgree (𝕜 := 𝕜) (E := E) (F := F) := by
  constructor
  · intro agree G _ _ _ _ L hright hleft
    let p : Seminorm ℝ (E ⊗[𝕜] F) := (normSeminorm ℝ G).comp (L.restrictScalars ℝ)
    let D := p.closedBall 0 1
    have hnorm (z : E ⊗[𝕜] F) : p z = ‖L z‖ := rfl
    have hD : InductiveDisk D := by
      refine ⟨⟨p.balanced_closedBall_zero 1, p.convex_closedBall 0 1⟩, ?_, ?_⟩
      · intro x
        simpa only [D, Seminorm.mem_closedBall_zero, hnorm] using
          norm_bound_mem_filter (by simpa using (hright x).continuousAt (x := (0 : F)).tendsto)
      · intro y
        simpa only [D, Seminorm.mem_closedBall_zero, hnorm] using
          norm_bound_mem_filter (by simpa using (hleft y).continuousAt (x := (0 : E)).tendsto)
    obtain ⟨_, A, B, hA, hB, hAB⟩ := (agree D).mp hD
    exact rectangle_continuous L hleft hright hA hB fun x hx y hy =>
      by simpa only [D, Seminorm.mem_closedBall_zero, hnorm] using hAB x hx y hy
  · intro agree D
    refine ⟨fun hD => ?_, projective_inductive⟩
    let p : Seminorm ℝ (E ⊗[𝕜] F) := gaugeSeminorm hD.1.1 hD.1.2 (disk_absorbent hD)
    have hpD : ∀ z : E ⊗[𝕜] F, p z < 1 → z ∈ D := by
      intro z hz
      have h0 : (0 : E ⊗[𝕜] F) ∈ D := by
        simpa using mem_of_mem_nhds (hD.2.1 (0 : E))
      exact setOfPred_gauge_lt_one_subset_self hD.1.2 h0 (disk_absorbent hD) hz
    letI : SeminormedAddCommGroup (E ⊗[𝕜] F) := p.toSeminormedAddCommGroup
    letI : NormedSpace ℝ (E ⊗[𝕜] F) :=
      { norm_smul_le := fun a b => le_of_eq (map_smul_eq_mul p a b) }
    have hpair := agree (E ⊗[𝕜] F) (LinearMap.id : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F)
      (fun x => gauge_linear_continuous p rfl ((TensorProduct.mk 𝕜 E F x).restrictScalars ℝ) (hD.2.1 x))
      (fun y => gauge_linear_continuous p rfl (((TensorProduct.mk 𝕜 E F).flip y).restrictScalars ℝ) (hD.2.2 y))
    have hnhds : {z : E × F | p (z.1 ⊗ₜ[𝕜] z.2) < 1} ∈ 𝓝 ((0 : E), (0 : F)) := by
      have ht : Tendsto (fun z : E × F => z.1 ⊗ₜ[𝕜] z.2)
          (𝓝 ((0 : E), (0 : F))) (𝓝 (0 : E ⊗[𝕜] F)) := by
        simpa only [LinearMap.id_apply, zero_tmul] using
          (hpair.continuousAt (x := ((0 : E), (0 : F)))).tendsto
      have hball := ht (Metric.ball_mem_nhds (0 : E ⊗[𝕜] F) zero_lt_one)
      change ((fun z : E × F => z.1 ⊗ₜ[𝕜] z.2) ⁻¹' Metric.ball (0 : E ⊗[𝕜] F) 1) ∈
        𝓝 ((0 : E), (0 : F)) at hball
      have hp_eq_norm (z : E ⊗[𝕜] F) : ‖z‖ = p z := rfl
      simpa only [preimage_ofPred_eq, Metric.ball, dist_zero_right, hp_eq_norm] using hball
    rw [nhds_prod_eq] at hnhds
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hnhds
    refine ⟨hD.1, A, B, hA, hB, fun x hx y hy => hpD (x ⊗ₜ[𝕜] y) ?_⟩
    exact hAB (show (x, y) ∈ A ×ˢ B from ⟨hx, hy⟩)

namespace ScalarExample

open scoped ENNReal

private abbrev Coordinate := ℕ × ℝ
private abbrev Ambient := lp (fun _ : Coordinate => ℝ) 2

/-- The left factor has the underlying vector space of an uncountable Hilbert sum. -/
private def Left := Ambient

/-- The right factor consists of finitely supported real sequences. -/
private def Right := ℕ →₀ ℝ

noncomputable local instance : AddCommGroup Left := inferInstanceAs (AddCommGroup Ambient)
noncomputable local instance : Module ℝ Left := inferInstanceAs (Module ℝ Ambient)
noncomputable local instance : AddCommGroup Right := inferInstanceAs (AddCommGroup (ℕ →₀ ℝ))
noncomputable local instance : Module ℝ Right := inferInstanceAs (Module ℝ (ℕ →₀ ℝ))

private noncomputable def projection (s : Set Coordinate) : Ambient →ₗ[ℝ] Ambient := by
  classical
  refine
    { toFun := fun x => ⟨s.indicator x, (lp.memℓp x).mono' fun i => ?_⟩
      map_add' := ?_
      map_smul' := ?_ }
  · by_cases hi : i ∈ s <;> simp [hi]
  · intro x y
    apply lp.ext
    funext i
    change s.indicator (fun k => x k + y k) i = s.indicator x i + s.indicator y i
    by_cases hi : i ∈ s <;> simp [hi]
  · intro a x
    apply lp.ext
    funext i
    by_cases hi : i ∈ s <;> simp [hi]

private theorem projection_apply (s : Set Coordinate) (x : Ambient) (i : Coordinate) :
    projection s x i = s.indicator x i := rfl

private theorem projection_norm_mono {s t : Set Coordinate} (h : s ⊆ t) (x : Ambient) :
    ‖projection s x‖ ≤ ‖projection t x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  by_cases hi : i ∈ s
  · simp [projection_apply, hi, h hi]
  · simp [projection_apply, hi]

private theorem projection_norm_le (s : Set Coordinate) (x : Ambient) :
    ‖projection s x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  by_cases hi : i ∈ s <;> simp [projection_apply, hi]

private noncomputable def unit (i : Coordinate) : Ambient := by
  classical
  exact lp.single 2 i 1

private theorem unit_apply (i j : Coordinate) : unit i j = if j = i then 1 else 0 := by
  classical
  by_cases h : j = i
  · subst j
    simp [unit]
  · simp [unit, h]

private theorem unit_norm (i : Coordinate) : ‖unit i‖ = 1 := by
  classical
  simp [unit, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))]

private theorem projection_unit_of_mem {s : Set Coordinate} {i : Coordinate} (h : i ∈ s) :
    projection s (unit i) = unit i := by
  classical
  apply lp.ext
  funext j
  by_cases hj : j = i
  · subst j
    simp [projection_apply, h]
  · by_cases hs : j ∈ s <;> simp [projection_apply, unit_apply, hj, hs]

private theorem projection_unit_of_notMem {s : Set Coordinate} {i : Coordinate} (h : i ∉ s) :
    projection s (unit i) = 0 := by
  classical
  apply lp.ext
  funext j
  by_cases hj : j = i
  · subst j
    simp [projection_apply, h]
  · by_cases hs : j ∈ s <;> simp [projection_apply, unit_apply, hj, hs]

private abbrev Control := {s : Set Coordinate // s.Countable} × Finset ℕ

private def coordinates (a : Control) : Set Coordinate :=
  a.1.val ∪ {i | i.1 ∈ a.2}

private noncomputable def toAmbient : Left →ₗ[ℝ] Ambient :=
  (LinearMap.id : Ambient →ₗ[ℝ] Ambient)

private noncomputable def projectLeft (s : Set Coordinate) : Left →ₗ[ℝ] Ambient :=
  (projection s).comp toAmbient

private noncomputable def leftFamily (a : Control) : Seminorm ℝ Left :=
  (normSeminorm ℝ Ambient).comp (projectLeft (coordinates a))

/-- The topology controls any countable set of coordinates and any finite set of blocks. -/
noncomputable local instance : TopologicalSpace Left := (SeminormFamily.moduleFilterBasis leftFamily).topology

private theorem leftWith : WithSeminorms leftFamily := ⟨rfl⟩

local instance : IsTopologicalAddGroup Left := leftWith.topologicalAddGroup
local instance : ContinuousSMul ℝ Left := leftWith.continuousSMul
local instance : LocallyConvexSpace ℝ Left := leftWith.toLocallyConvexSpace

private noncomputable def rightFamily (p : Seminorm ℝ Right) : Seminorm ℝ Right := p

/-- The right factor has the locally convex direct sum topology. -/
noncomputable local instance : TopologicalSpace Right := (SeminormFamily.moduleFilterBasis rightFamily).topology

private theorem rightWith : WithSeminorms rightFamily := ⟨rfl⟩

local instance : IsTopologicalAddGroup Right := rightWith.topologicalAddGroup
local instance : ContinuousSMul ℝ Right := rightWith.continuousSMul
local instance : LocallyConvexSpace ℝ Right := rightWith.toLocallyConvexSpace

private noncomputable def rightBasis : Module.Basis ℕ ℝ Right := Finsupp.basisSingleOne

private theorem left_separating : T2Space Left := by
  haveI : T1Space Left := leftWith.T1_of_separating (by
    intro x hx
    have h : ∃ i : Coordinate, toAmbient x i ≠ 0 := by
      by_contra! h
      exact hx (lp.ext (funext h))
    obtain ⟨i, hi⟩ := h
    let a : Control := (⟨{i}, Set.countable_singleton i⟩, ∅)
    refine ⟨a, ?_⟩
    change ‖projection (coordinates a) (toAmbient x)‖ ≠ 0
    rw [norm_ne_zero_iff]
    intro hz
    have hz' := congrArg (fun z : Ambient => z i) hz
    exact hi (by simpa [projection_apply, coordinates, a] using hz'))
  infer_instance

private theorem right_separating : T2Space Right := by
  haveI : T1Space Right := rightWith.T1_of_separating (by
    intro x hx
    have h : ∃ n : ℕ, rightBasis.repr x n ≠ 0 := by
      by_contra! h
      exact hx (rightBasis.repr.injective (Finsupp.ext (by simpa using h)))
    obtain ⟨n, hn⟩ := h
    exact ⟨(normSeminorm ℝ ℝ).comp (rightBasis.coord n), by simpa [rightFamily] using hn⟩)
  infer_instance

private theorem right_linear_continuous {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℝ G] (f : Right →ₗ[ℝ] G) : Continuous f := by
  apply rightWith.continuous_normedSpace_rng G f
  exact ⟨{(normSeminorm ℝ G).comp f}, 1, by simp [rightFamily]⟩

private theorem projection_continuous (a : Control) : Continuous (projectLeft (coordinates a)) := by
  apply leftWith.continuous_normedSpace_rng Ambient
  exact ⟨{a}, 1, by simp [leftFamily]⟩

private noncomputable def fromAmbient : Ambient →ₗ[ℝ] Left :=
  (LinearMap.id : Ambient →ₗ[ℝ] Ambient)

private theorem ambient_continuous : Continuous fromAmbient := by
  apply WithSeminorms.continuous_of_continuous_comp leftWith fromAmbient
  intro a
  refine Seminorm.continuous_of_le (q := normSeminorm ℝ Ambient) continuous_norm ?_
  exact projection_norm_le (coordinates a)

private theorem left_directed : Directed (· ≤ ·) leftFamily := by
  classical
  intro a b
  let c : Control := (⟨a.1.val ∪ b.1.val, a.1.prop.union b.1.prop⟩, a.2 ∪ b.2)
  have ha : coordinates a ⊆ coordinates c := by
    rintro i (hi | hi)
    · exact Or.inl (Or.inl hi)
    · exact Or.inr (Finset.mem_union_left _ hi)
  have hb : coordinates b ⊆ coordinates c := by
    rintro i (hi | hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr (Finset.mem_union_right _ hi)
  exact ⟨c, projection_norm_mono ha, projection_norm_mono hb⟩

private theorem vector_support_countable (x : Ambient) : (Function.support x).Countable := by
  have hs := ((lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).countable_support
  refine hs.mono ?_
  intro i hi
  exact ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _)

private theorem real_inner_projection {s : Set Coordinate} {v : Ambient}
    (hv : Function.support v ⊆ s) (x : Ambient) :
    inner ℝ v (projection s x) = inner ℝ v x := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext i
  by_cases hi : i ∈ s
  · simp [projection_apply, hi]
  · have hz : v i = 0 := by
      by_contra h
      exact hi (hv h)
    simp [hz]

private noncomputable def ambientSlices
    (L : (Left ⊗[ℝ] Right) →ₗ[ℝ] ℝ)
    (hleft : ∀ y : Right, Continuous fun x : Left => L (x ⊗ₜ[ℝ] y)) :
    Right →ₗ[ℝ] (Ambient →L[ℝ] ℝ) where
  toFun y := ⟨(L.comp ((TensorProduct.mk ℝ Left Right).flip y)).comp fromAmbient,
    (hleft y).comp ambient_continuous⟩
  map_add' y z := by
    ext x
    change L (fromAmbient x ⊗ₜ[ℝ] (y + z)) =
      L (fromAmbient x ⊗ₜ[ℝ] y) + L (fromAmbient x ⊗ₜ[ℝ] z)
    rw [tmul_add, map_add]
  map_smul' a y := by
    ext x
    change L (fromAmbient x ⊗ₜ[ℝ] (a • y)) = a • L (fromAmbient x ⊗ₜ[ℝ] y)
    rw [tmul_smul, map_smul]

/-- The Hilbert vectors representing the countably many basis slices have a common
countable support. The entire scalar form factors through its coordinate projection. -/
private theorem scalar_agreement : ScalarFormsAgree (𝕜 := ℝ) (E := Left) (F := Right) := by
  classical
  intro L _ hleft
  let φ := ambientSlices L hleft
  let v (n : ℕ) := (InnerProductSpace.toDual ℝ Ambient).symm (φ (rightBasis n))
  let s := ⋃ n, Function.support (v n)
  have hs : s.Countable := Set.countable_iUnion fun n => vector_support_countable (v n)
  let a : Control := (⟨s, hs⟩, ∅)
  have hkeep (x : Left) (y : Right) : φ y (projectLeft (coordinates a) x) = L (x ⊗ₜ[ℝ] y) := by
    change L (fromAmbient (projectLeft (coordinates a) x) ⊗ₜ[ℝ] y) = L (x ⊗ₜ[ℝ] y)
    change (L.comp (TensorProduct.mk ℝ Left Right (fromAmbient (projectLeft (coordinates a) x)))) y =
      (L.comp (TensorProduct.mk ℝ Left Right x)) y
    congr 1
    apply rightBasis.ext
    intro n
    change φ (rightBasis n) (projection (coordinates a) (toAmbient x)) =
      φ (rightBasis n) (toAmbient x)
    have hv : Function.support (v n) ⊆ coordinates a := by
      intro i hi
      exact Or.inl (Set.mem_iUnion.mpr ⟨n, hi⟩)
    calc
      _ = inner ℝ (v n) (projection (coordinates a) (toAmbient x)) :=
        InnerProductSpace.toDual_symm_apply.symm
      _ = inner ℝ (v n) (toAmbient x) := real_inner_projection hv _
      _ = _ := InnerProductSpace.toDual_symm_apply
  have hφ : Continuous φ := right_linear_continuous φ
  have hc : Continuous fun z : Left × Right => φ z.2 (projectLeft (coordinates a) z.1) :=
    (hφ.comp continuous_snd).clm_apply ((projection_continuous a).comp continuous_fst)
  exact hc.congr fun z => hkeep z.1 z.2

private def block (n : ℕ) : Set Coordinate := {i | i.1 = n}

private noncomputable def blockBilinear : Right →ₗ[ℝ] Left →ₗ[ℝ] Ambient :=
  rightBasis.constr ℝ fun n => projectLeft (block n)

private theorem blockBilinear_basis (n : ℕ) :
    blockBilinear (rightBasis n) = projectLeft (block n) := by
  simp [blockBilinear]

private theorem block_slice_continuous (y : Right) : Continuous (blockBilinear y) := by
  have hb (n : ℕ) : Continuous (blockBilinear (rightBasis n)) := by
    rw [blockBilinear_basis]
    simpa [coordinates, block] using projection_continuous (⟨∅, Set.countable_empty⟩, {n})
  let C : Submodule ℝ Right :=
    { carrier := {z | Continuous (blockBilinear z)}
      zero_mem' := by
        change Continuous (blockBilinear 0)
        rw [map_zero]
        exact (continuous_const : Continuous fun _ : Left => (0 : Ambient))
      add_mem' := by
        intro z w hz hw
        change Continuous (blockBilinear (z + w))
        rw [map_add]
        exact (hz.add hw : Continuous fun x => blockBilinear z x + blockBilinear w x)
      smul_mem' := by
        intro a z hz
        change Continuous (blockBilinear (a • z))
        rw [map_smul]
        exact (hz.const_smul a : Continuous fun x => a • blockBilinear z x) }
  have hspan : Submodule.span ℝ (range rightBasis) ≤ C :=
    Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact hb n)
  exact hspan (by rw [rightBasis.span_eq]; trivial : y ∈ Submodule.span ℝ (range rightBasis))

/-- A zero neighborhood in the left factor misses some coordinate of an entire
block outside its finite block list. A scaled basis vector in the right factor
detects arbitrary multiples of that coordinate. -/
private theorem tensor_disagreement : ¬ TensorTopologiesAgree (𝕜 := ℝ) (E := Left) (F := Right) := by
  classical
  intro agree
  let L := TensorProduct.lift blockBilinear.flip
  let p : Seminorm ℝ (Left ⊗[ℝ] Right) := (normSeminorm ℝ Ambient).comp L
  let D := p.closedBall 0 1
  have hnorm (x : Left) (y : Right) : p (x ⊗ₜ[ℝ] y) = ‖blockBilinear y x‖ := by
    change ‖TensorProduct.lift blockBilinear.flip (x ⊗ₜ[ℝ] y)‖ = _
    rw [TensorProduct.lift.tmul]
    rfl
  have hD : InductiveDisk D := by
    refine ⟨⟨p.balanced_closedBall_zero 1, p.convex_closedBall 0 1⟩, ?_, ?_⟩
    · intro x
      have h := (right_linear_continuous (blockBilinear.flip x)).continuousAt (x := (0 : Right))
      have ht : Tendsto (blockBilinear.flip x) (𝓝 0) (𝓝 0) := by simpa using h.tendsto
      change Tendsto (fun y : Right => blockBilinear y x) (𝓝 0) (𝓝 0) at ht
      simpa only [D, Seminorm.mem_closedBall_zero, hnorm] using norm_bound_mem_filter ht
    · intro y
      have h := (block_slice_continuous y).continuousAt (x := (0 : Left))
      have ht : Tendsto (blockBilinear y) (𝓝 0) (𝓝 0) := by simpa using h.tendsto
      simpa only [D, Seminorm.mem_closedBall_zero, hnorm] using norm_bound_mem_filter ht
  obtain ⟨_, A, B, hA, hB, hAB⟩ := (agree D).mp hD
  haveI : Nonempty Control := ⟨(⟨∅, Set.countable_empty⟩, ∅)⟩
  obtain ⟨⟨controls, r⟩, hr, ha⟩ := leftWith.hasBasis_zero_ball.mem_iff.mp hA
  obtain ⟨a, hcontrols⟩ := left_directed.finset_le controls
  have hsup : controls.sup leftFamily ≤ leftFamily a := Finset.sup_le hcontrols
  obtain ⟨n, hn⟩ := a.2.exists_notMem
  have hcount : (Prod.snd '' a.1.val).Countable := a.1.prop.image Prod.snd
  have hproper : Prod.snd '' a.1.val ≠ (univ : Set ℝ) :=
    fun h => Set.not_countable_univ (h ▸ hcount)
  obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem _).mp hproper
  let i : Coordinate := (n, j)
  have hi : i ∉ coordinates a := by
    rintro (h | h)
    · exact hj ⟨i, h, rfl⟩
    · exact hn h
  obtain ⟨t, ht, ht0⟩ := exists_scale_mem hB (rightBasis n)
  let q : ℝ := 2 / ‖t‖
  let x : Left := q • (unit i : Ambient)
  have hx : x ∈ A := ha (by
    rw [Seminorm.mem_ball_zero]
    refine (hsup x).trans_lt ?_
    change ‖projection (coordinates a) (q • unit i)‖ < r
    rwa [map_smul, projection_unit_of_notMem hi, smul_zero, norm_zero])
  have h := hAB x hx (t • rightBasis n) ht
  simp only [D, Seminorm.mem_closedBall_zero, hnorm] at h
  change ‖blockBilinear (t • rightBasis n) x‖ ≤ 1 at h
  rw [map_smul, LinearMap.smul_apply, blockBilinear_basis] at h
  change ‖t • projection (block n) (q • unit i)‖ ≤ 1 at h
  rw [map_smul, projection_unit_of_mem (show i ∈ block n from rfl), norm_smul, norm_smul,
    unit_norm, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ q)] at h
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  dsimp only [q] at h
  rw [mul_div_cancel₀ _ htpos.ne'] at h
  norm_num at h

private theorem counterexample : ScalarCounterexample := by
  haveI := left_separating
  haveI := right_separating
  exact ⟨{ carrier := Left }, { carrier := Right }, scalar_agreement, tensor_disagreement⟩

end ScalarExample

theorem OMA.solution : type_of% @OMA.S_mo_171939.main := by
  intros
  refine ⟨hull_characterization, polar_characterization, ?_, ?_, targets_characterization,
    ScalarExample.counterexample⟩
  · intro hh U V hU hV L hL
    obtain ⟨A, B, hA, hB, hAB⟩ := hh U V hU hV
    exact ⟨A, B, hA, hB, fun x hx y hy => hL _ (hAB x hx y hy)⟩
  · intro hE hF
    letI := hE
    letI := hF
    exact baire_agreement
