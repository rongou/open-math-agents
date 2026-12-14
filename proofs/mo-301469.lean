import OMAStatements.S_mo_301469

/-
Crux (the point bump construction in Śniatycki, Section 2.2).
For every type X : Type u and every D : Set (X → ℝ) satisfying
IsDifferentialStructure D, for every open U : Set X in initialTopology D
and every x : X with x ∈ U, there is an f : X → ℝ with f ∈ D,
(∀ y : X, 0 ≤ f y), 0 < f x, and tsupport f ⊆ U in initialTopology D.
-/

open OMA.S_mo_301469
open Set Function Filter TopologicalSpace
open scoped ContDiff Topology BigOperators

universe u v

variable {X : Type u} {D : Set (X → ℝ)}

private theorem ds_const (hD : IsDifferentialStructure D) (c : ℝ) :
    (fun _ : X => c) ∈ D :=
  hD.1 0 (fun _ => c) contDiff_const Fin.elim0

private theorem ds_comp (hD : IsDifferentialStructure D) {f : X → ℝ}
    (hf : f ∈ D) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : (g ∘ f) ∈ D := by
  simpa [Function.comp_def] using
    hD.1 1 (fun y => g (y 0)) (hg.comp (contDiff_apply ℝ ℝ 0)) ![⟨f, hf⟩]

private theorem ds_add (hD : IsDifferentialStructure D) {f g : X → ℝ}
    (hf : f ∈ D) (hg : g ∈ D) : (fun x => f x + g x) ∈ D := by
  simpa using hD.1 2 (fun y => y 0 + y 1)
    ((contDiff_apply ℝ ℝ 0).add (contDiff_apply ℝ ℝ 1)) ![⟨f, hf⟩, ⟨g, hg⟩]

private theorem ds_mul (hD : IsDifferentialStructure D) {f g : X → ℝ}
    (hf : f ∈ D) (hg : g ∈ D) : (fun x => f x * g x) ∈ D := by
  simpa using hD.1 2 (fun y => y 0 * y 1)
    ((contDiff_apply ℝ ℝ 0).mul (contDiff_apply ℝ ℝ 1)) ![⟨f, hf⟩, ⟨g, hg⟩]

private theorem ds_continuous {f : X → ℝ} (hf : f ∈ D) :
    @Continuous X ℝ (initialTopology D) _ f :=
  continuous_iff_le_induced.2 (iInf_le _ (⟨f, hf⟩ : D))

private theorem ds_point_bump (hD : IsDifferentialStructure D) (U : Set X)
    (hU : @IsOpen X (initialTopology D) U) (x : X) (hx : x ∈ U) :
    ∃ f : X → ℝ, f ∈ D ∧ (∀ y : X, 0 ≤ f y) ∧ 0 < f x ∧
      @tsupport X ℝ _ (initialTopology D) f ⊆ U := by
  letI : TopologicalSpace X := initialTopology D
  change @IsOpen X (⨅ g : D, induced g.val inferInstance) U at hU
  rw [← generateFrom_iUnion_isOpen] at hU
  change GenerateOpen _ U at hU
  revert hx
  induction hU with
  | basic V hV =>
    intro hx
    obtain ⟨g, hg⟩ := mem_iUnion.mp hV
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hg
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW (g.val x) hx
    let b : ContDiffBump (g.val x) :=
      ⟨r / 4, r / 2, by linarith, by linarith⟩
    refine ⟨b ∘ g.val, ds_comp hD g.property b.contDiff, fun _ => b.nonneg, ?_, ?_⟩
    · change 0 < b (g.val x)
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
      exact zero_lt_one
    · refine (tsupport_comp_subset_preimage b (ds_continuous g.property)).trans ?_
      rw [b.tsupport_eq]
      exact preimage_mono ((Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hrW)
  | univ =>
    intro _
    exact ⟨fun _ => 1, ds_const hD 1, fun _ => zero_le_one, zero_lt_one, subset_univ _⟩
  | inter V W _ _ ihV ihW =>
    intro hx
    obtain ⟨f, hf, hf₀, hfx, hfV⟩ := ihV hx.1
    obtain ⟨g, hg, hg₀, hgx, hgW⟩ := ihW hx.2
    exact ⟨fun y => f y * g y, ds_mul hD hf hg, fun y => mul_nonneg (hf₀ y) (hg₀ y),
      mul_pos hfx hgx, subset_inter (tsupport_mul_subset_left.trans hfV)
        (tsupport_mul_subset_right.trans hgW)⟩
  | sUnion S _ ih =>
    intro hx
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
    obtain ⟨f, hf, hf₀, hfx, hfV⟩ := ih V hV hxV
    exact ⟨f, hf, hf₀, hfx, hfV.trans (subset_sUnion_of_mem hV)⟩

private theorem ds_of_local (hD : IsDifferentialStructure D) {f : X → ℝ}
    (h : letI := initialTopology D; ∀ x : X, ∃ g ∈ D, f =ᶠ[𝓝 x] g) :
    f ∈ D := by
  letI : TopologicalSpace X := initialTopology D
  apply hD.2
  intro x
  obtain ⟨g, hg, heq⟩ := h x.val
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp heq
  exact ⟨V, subset_univ V, g, hVo, hxV, hg, fun y => hV y.property⟩

private theorem ds_finset_sum {ι : Type v} (hD : IsDifferentialStructure D)
    (f : ι → X → ℝ) (hf : ∀ i, f i ∈ D) (s : Finset ι) :
    (fun x => ∑ i ∈ s, f i x) ∈ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ds_const hD 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using ds_add hD (hf i) ih

private theorem ds_finsum {ι : Type v} (hD : IsDifferentialStructure D)
    (f : ι → X → ℝ) (hf : ∀ i, f i ∈ D)
    (hfinite : @LocallyFinite ι X (initialTopology D) (fun i => support (f i))) :
    (fun x => ∑ᶠ i, f i x) ∈ D := by
  letI : TopologicalSpace X := initialTopology D
  apply ds_of_local hD
  intro x
  obtain ⟨s, hs⟩ := finsum_eventually_eq_sum hfinite x
  exact ⟨_, ds_finset_sum hD f hf s, hs⟩

private theorem ds_inv_of_pos (hD : IsDifferentialStructure D) {f : X → ℝ}
    (hf : f ∈ D) (hpos : ∀ x, 0 < f x) : (fun x => (f x)⁻¹) ∈ D := by
  letI : TopologicalSpace X := initialTopology D
  apply ds_of_local hD
  intro x
  let b : ContDiffBump (f x) :=
    ⟨f x / 4, f x / 2, by linarith [hpos x], by linarith [hpos x]⟩
  let g : ℝ → ℝ := fun t => b t * t⁻¹
  have hb₀ : (0 : ℝ) ∉ tsupport b := by
    rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (hpos x)]
    show ¬ f x ≤ f x / 2
    linarith [hpos x]
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t = 0
    · subst t
      apply (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport b).compl_mem_nhds hb₀] with y hy
      change b y * y⁻¹ = 0
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    · exact b.contDiffAt.mul (contDiffAt_inv ℝ ht)
  refine ⟨g ∘ f, ds_comp hD hf hg, ?_⟩
  have hc : Tendsto f (𝓝 x) (𝓝 (f x)) := (ds_continuous hf).continuousAt
  have he := hc.eventually
    (b.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self b.rIn_pos))
  filter_upwards [he] with y hy
  change (f y)⁻¹ = b (f y) * (f y)⁻¹
  rw [show b (f y) = 1 from hy, one_mul]

private theorem ds_partition (hD : IsDifferentialStructure D)
    (hLC : @LocallyCompactSpace X (initialTopology D))
    (hSC : @SecondCountableTopology X (initialTopology D))
    (hT : @T2Space X (initialTopology D))
    {ι : Type v} (U : ι → OpenDomain D)
    (hfinite : @LocallyFinite ι X (initialTopology D) (fun i => (U i : Set X)))
    (hcover : ∀ x : X, ∃ i, x ∈ (U i : Set X)) :
    ∃ q : ι → X → ℝ, (∀ i, q i ∈ D) ∧
      (∀ i, @tsupport X ℝ _ (initialTopology D) (q i) ⊆ (U i : Set X)) ∧
      ∀ x : X, (∑ᶠ i, q i x) = 1 := by
  letI : TopologicalSpace X := initialTopology D
  letI : LocallyCompactSpace X := hLC
  letI : SecondCountableTopology X := hSC
  letI : T2Space X := hT
  let good (x : X) (r : ι × D) : Prop :=
    (∀ y, 0 ≤ r.2.val y) ∧ 0 < r.2.val x ∧ tsupport r.2.val ⊆ (U r.1 : Set X)
  have hb (x : X) : (𝓝 x).HasBasis (good x) (fun r => support r.2.val) := by
    rw [hasBasis_iff]
    intro s
    constructor
    · intro hs
      obtain ⟨V, hVs, hVo, hxV⟩ := mem_nhds_iff.mp hs
      obtain ⟨i, hxi⟩ := hcover x
      obtain ⟨f, hf, hf₀, hfx, hfV⟩ :=
        ds_point_bump hD (V ∩ ↑(U i)) (hVo.inter (U i).isOpen) x ⟨hxV, hxi⟩
      exact ⟨(i, ⟨f, hf⟩), ⟨hf₀, hfx, hfV.trans inter_subset_right⟩,
        (subset_tsupport f).trans (hfV.trans (inter_subset_left.trans hVs))⟩
    · rintro ⟨r, hr, hrs⟩
      have ho : IsOpen (support r.2.val) := isOpen_ne.preimage (ds_continuous r.2.property)
      exact mem_of_superset (ho.mem_nhds (mem_support.mpr hr.2.1.ne')) hrs
  obtain ⟨J, c, r, hr, hcov, hfl⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis
      (B := fun _ (r : ι × D) => support r.2.val) hb
  let label (j : J) : ι := (r j).1
  let f (j : J) : X → ℝ := (r j).2.val
  have hf (j : J) : f j ∈ D := (r j).2.property
  have hnonneg (j : J) (x : X) : 0 ≤ f j x := (hr j).1 x
  have hsub (j : J) : tsupport (f j) ⊆ (U (label j) : Set X) := (hr j).2.2
  let fiber (i : ι) := { j : J // label j = i }
  have hFiber (i : ι) : LocallyFinite (fun j : fiber i => support (f j.val)) :=
    hfl.comp_injective Subtype.val_injective
  let a (i : ι) (x : X) : ℝ := ∑ᶠ j : fiber i, f j.val x
  have ha (i : ι) : a i ∈ D :=
    ds_finsum hD (fun j : fiber i => f j.val) (fun j => hf j.val) (hFiber i)
  have haTs (i : ι) : tsupport (a i) ⊆ (U i : Set X) := by
    let K : Set X := ⋃ j : fiber i, tsupport (f j.val)
    have hK : IsClosed K := (hFiber i).closure.isClosed_iUnion fun j => isClosed_tsupport (f j.val)
    refine (closure_minimal ?_ hK).trans ?_
    · intro x hx
      by_contra hnx
      have hz (j : fiber i) : f j.val x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hj => hnx (mem_iUnion.mpr ⟨j, hj⟩)
      exact hx (finsum_eq_zero_of_forall_eq_zero hz)
    · intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      have hjU := hsub j.val hj
      simpa only [j.property] using hjU
  have haFinite : LocallyFinite (fun i => support (a i)) :=
    hfinite.subset fun i => (subset_tsupport (a i)).trans (haTs i)
  let s (x : X) : ℝ := ∑ᶠ i, a i x
  have hs : s ∈ D := ds_finsum hD a ha haFinite
  have hspos (x : X) : 0 < s x := by
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hcov x
    refine finsum_pos (fun i => finsum_nonneg (fun k : fiber i => hnonneg k.val x))
      ⟨label j, ?_⟩ (haFinite.point_finite x)
    exact finsum_pos (fun k : fiber (label j) => hnonneg k.val x)
      ⟨⟨j, rfl⟩, (hnonneg j x).lt_of_ne' (mem_support.mp hj)⟩
      ((hFiber (label j)).point_finite x)
  have hsInv : (fun x => (s x)⁻¹) ∈ D := ds_inv_of_pos hD hs hspos
  refine ⟨fun i x => a i x * (s x)⁻¹, fun i => ds_mul hD (ha i) hsInv,
    fun i => tsupport_mul_subset_left.trans (haTs i), ?_⟩
  intro x
  rw [← finsum_mul]
  exact mul_inv_cancel₀ (hspos x).ne'

private def ds_multiplier (hD : IsDifferentialStructure D) (f : X → ℝ) (hf : f ∈ D) :
    AdditiveSheafEndomorphism D where
  app V s := ⟨fun x => f x.val * s.val x, by
    intro x
    obtain ⟨W, hWV, g, hWo, hxW, hg, heq⟩ := s.property x
    exact ⟨W, hWV, fun y => f y * g y, hWo, hxW, ds_mul hD hf hg,
      fun y => congrArg (f y.val * ·) (heq y)⟩⟩
  map_add V s t z heq x := by
    change f x.val * z.val x = f x.val * s.val x + f x.val * t.val x
    rw [heq x, mul_add]
  commute_restriction V U hVU s t heq x := by
    change f x.val * t.val x = f x.val * s.val ⟨x.val, hVU x.property⟩
    rw [heq x]

theorem OMA.solution : type_of% @OMA.S_mo_301469.main := by
  intro X D hD hLC hSC hT
  letI : TopologicalSpace X := initialTopology D
  intro ι U hfinite hcover
  obtain ⟨q, hq, hqU, hsum⟩ := ds_partition hD hLC hSC hT U hfinite hcover
  refine ⟨fun i => tsupport (q i), fun i => ds_multiplier hD (q i) (hq i),
    fun i => ⟨isClosed_tsupport _, hqU i⟩, ?_, ?_⟩
  · intro i V s x hx
    change q i x.val * s.val x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · intro V s x
    change (∑ᶠ i, q i x.val * s.val x) = s.val x
    rw [← finsum_mul, hsum, one_mul]
