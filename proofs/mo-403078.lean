import OMAStatements.S_mo_403078

/- Crux. Let P be the complex projective line, V = ℂ × ℂ, and
   B = {(x,v) : P × V | v lies in the line x}. Let f : P → B be x ↦ (x,0).
   For every section s : ∀ x : P, NormalFiber f x, if for every x : P
   there is an open neighborhood U of x and a holomorphic lift
   v : ∀ y : P, T_(f y) B with [v y] = s y for every y ∈ U, then
   for every x : P, s x = 0. The two affine-chart formulas for the line
   are (t,z*t) and (w*t,t), with w = 1/z on their overlap. -/

open scoped Manifold ContDiff Topology Filter Classical
open Function Set Filter Topology
open OMA.S_mo_403078

noncomputable section

private abbrev P := OnePoint ℂ
private abbrev V := ℂ × ℂ

private def flipP (x : P) : P :=
  x.elim (↑(0 : ℂ)) (fun z ↦ if z = 0 then OnePoint.infty else ↑z⁻¹)

@[simp] private lemma flipP_infty : flipP OnePoint.infty = ↑(0 : ℂ) := rfl

@[simp] private lemma flipP_zero : flipP (↑(0 : ℂ)) = OnePoint.infty := by
  simp [flipP]

private lemma flipP_coe {z : ℂ} (hz : z ≠ 0) : flipP (↑z) = ↑z⁻¹ := by
  simp [flipP, hz]

private lemma flipP_flipP (x : P) : flipP (flipP x) = x := by
  cases x using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · subst z; simp
    · rw [flipP_coe hz, flipP_coe (inv_ne_zero hz), inv_inv]

private lemma continuous_flipP : Continuous flipP := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', flipP_infty, coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    apply (OnePoint.continuous_coe.continuousAt.tendsto.comp
      (tendsto_inv₀_cobounded (α := ℂ))).congr'
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
    exact (flipP_coe hz).symm
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    by_cases hz : z = 0
    · subst z
      change Tendsto (flipP ∘ ((↑) : ℂ → P)) (𝓝 0) (𝓝 (flipP (↑(0 : ℂ))))
      rw [flipP_zero, ← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
      refine ⟨?_, tendsto_pure_left.mpr ?_⟩
      · have ht : Tendsto (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
          exact tendsto_inv₀_nhdsNE_zero
        apply (OnePoint.tendsto_coe_infty.comp ht).congr'
        have hne : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
        filter_upwards [hne] with t ht
        exact (flipP_coe ht).symm
      · intro s hs
        change flipP (↑(0 : ℂ)) ∈ s
        rw [flipP_zero]
        exact mem_of_mem_nhds hs
    · rw [continuousAt_congr (g := fun t : ℂ ↦ ((↑t⁻¹) : P))]
      · exact OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      · filter_upwards [isOpen_ne.mem_nhds hz] with t ht
        exact flipP_coe ht

private def flipHomeo : P ≃ₜ P where
  toFun := flipP
  invFun := flipP
  left_inv := flipP_flipP
  right_inv := flipP_flipP
  continuous_toFun := continuous_flipP
  continuous_invFun := continuous_flipP

private def chartP0 : OpenPartialHomeomorph P ℂ where
  toFun := fun x ↦ x.elim 0 id
  invFun := (↑)
  source := range ((↑) : ℂ → P)
  target := univ
  map_source' := fun _ _ ↦ mem_univ _
  map_target' := fun z _ ↦ mem_range_self z
  left_inv' := by rintro _ ⟨z, rfl⟩; rfl
  right_inv' := fun _ _ ↦ rfl
  open_source := OnePoint.isOpen_range_coe
  open_target := isOpen_univ
  continuousOn_toFun := by
    rintro _ ⟨z, rfl⟩
    apply ContinuousAt.continuousWithinAt
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id
  continuousOn_invFun := OnePoint.continuous_coe.continuousOn

private abbrev twoCharts {M H : Type*} [TopologicalSpace M] [TopologicalSpace H]
    (a b : OpenPartialHomeomorph M H) (cover : ∀ x, x ∈ a.source ∨ x ∈ b.source) :
    ChartedSpace H M where
  atlas := {a, b}
  chartAt x := if x ∈ a.source then a else b
  mem_chart_source x := by
    by_cases hx : x ∈ a.source
    · simp [hx]
    · simpa [hx] using (cover x).resolve_left hx
  chart_mem_atlas x := by
    by_cases hx : x ∈ a.source <;> simp [hx]

private lemma twoCharts_isManifold {M H : Type*} [TopologicalSpace M]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (a b : OpenPartialHomeomorph M H) (cover : ∀ x, x ∈ a.source ∨ x ∈ b.source)
    (hab : ContDiffOn ℂ ω (a.symm.trans b) (a.symm.trans b).source)
    (hba : ContDiffOn ℂ ω (b.symm.trans a) (b.symm.trans a).source) :
    @IsManifold ℂ _ H _ _ H _ 𝓘(ℂ, H) ω M _ (twoCharts a b cover) := by
  let hm : (a.symm.trans b) ∈ contDiffGroupoid ω 𝓘(ℂ, H) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simpa only [contDiffPregroupoid, mfld_simps, inter_univ,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using And.intro hab hba
  let : ChartedSpace H M := twoCharts a b cover
  refine { compatible := ?_ }
  intro e e' he he'
  change e ∈ ({a, b} : Set (OpenPartialHomeomorph M H)) at he
  change e' ∈ ({a, b} : Set (OpenPartialHomeomorph M H)) at he'
  simp only [mem_insert_iff, mem_singleton_iff] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact symm_trans_mem_contDiffGroupoid _
  · exact hm
  · exact (contDiffGroupoid ω 𝓘(ℂ, H)).symm hm
  · exact symm_trans_mem_contDiffGroupoid _

private def chartP1 : OpenPartialHomeomorph P ℂ :=
  flipHomeo.transOpenPartialHomeomorph chartP0

private lemma chartP_cover (x : P) : x ∈ chartP0.source ∨ x ∈ chartP1.source := by
  cases x using OnePoint.rec with
  | coe z => exact Or.inl (mem_range_self z)
  | infty =>
    right
    exact ⟨0, rfl⟩

local instance : ChartedSpace ℂ P := twoCharts chartP0 chartP1 chartP_cover

private lemma chartP_transition (a b : OpenPartialHomeomorph P ℂ)
    (hab : (a = chartP0 ∧ b = chartP1) ∨ (a = chartP1 ∧ b = chartP0)) :
    ContDiffOn ℂ ω (a.symm.trans b) (a.symm.trans b).source := by
  have h {z : ℂ} (hz : z ≠ 0) :
      flipP (↑z) ∈ chartP0.source ∧ chartP0 (flipP (↑z)) = z⁻¹ := by
    rw [flipP_coe hz]
    exact ⟨mem_range_self _, rfl⟩
  have hne {z : ℂ} (hz : flipP (↑z) ∈ chartP0.source) : z ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hz
    exact OnePoint.coe_ne_infty t (ht.trans flipP_zero)
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hn (z : ℂ) (hz : z ∈ (chartP0.symm.trans chartP1).source) : z ≠ 0 :=
      hne hz.2
    intro z hz
    exact ((contDiffAt_id.inv (hn z hz)).contDiffWithinAt).congr
      (fun t ht ↦ (h (hn t ht)).2) (h (hn z hz)).2
  · have hn (z : ℂ) (hz : z ∈ (chartP1.symm.trans chartP0).source) : z ≠ 0 :=
      hne hz.2
    intro z hz
    exact ((contDiffAt_id.inv (hn z hz)).contDiffWithinAt).congr
      (fun t ht ↦ (h (hn t ht)).2) (h (hn z hz)).2

local instance : IsManifold 𝓘(ℂ, ℂ) ω P :=
  twoCharts_isManifold _ _ chartP_cover
    (chartP_transition _ _ (Or.inl ⟨rfl, rfl⟩))
    (chartP_transition _ _ (Or.inr ⟨rfl, rfl⟩))

local instance : SecondCountableTopology P :=
  ChartedSpace.secondCountable_of_sigmaCompact ℂ P

private def inLine (x : P) (v : V) : Prop :=
  x.elim (v.1 = 0) (fun z ↦ v.2 = z * v.1)

private lemma inLine_zero (x : P) : inLine x (0 : V) := by
  cases x using OnePoint.rec with
  | infty => rfl
  | coe z => change (0 : ℂ) = z * 0; simp

private lemma inLine_flip (x : P) (v : V) (h : inLine x v) :
    inLine (flipP x) v.swap := by
  cases x using OnePoint.rec with
  | infty =>
    rw [flipP_infty]
    change v.1 = 0 * v.2
    change v.1 = 0 at h
    simpa using h
  | coe z =>
    change v.2 = z * v.1 at h
    by_cases hz : z = 0
    · subst z
      rw [flipP_zero]
      change v.2 = 0
      simpa using h
    · rw [flipP_coe hz]
      change v.1 = z⁻¹ * v.2
      rw [h, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

private abbrev B := {p : P × V // inLine p.1 p.2}
private abbrev A := P × V

private def flipB (q : B) : B :=
  ⟨(flipP q.val.1, q.val.2.swap), inLine_flip _ _ q.property⟩

private lemma flipB_flipB (q : B) : flipB (flipB q) = q := by
  apply Subtype.ext
  exact Prod.ext (flipP_flipP _) rfl

private lemma continuous_flipB : Continuous flipB := by
  apply Continuous.subtype_mk
  exact (continuous_flipP.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    ((continuous_snd.comp continuous_subtype_val).snd.prodMk
      (continuous_snd.comp continuous_subtype_val).fst)

private def flipBHomeo : B ≃ₜ B where
  toFun := flipB
  invFun := flipB
  left_inv := flipB_flipB
  right_inv := flipB_flipB
  continuous_toFun := continuous_flipB
  continuous_invFun := continuous_flipB

private def chartB0 : OpenPartialHomeomorph B V where
  toFun := fun q ↦ (chartP0 q.val.1, q.val.2.1)
  invFun := fun z ↦ ⟨(↑z.1, (z.2, z.1 * z.2)), rfl⟩
  source := (fun q : B ↦ q.val.1) ⁻¹' chartP0.source
  target := univ
  map_source' := fun _ _ ↦ mem_univ _
  map_target' := fun z _ ↦ mem_range_self z.1
  left_inv' := by
    rintro ⟨⟨x,v⟩, h⟩ hx
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, (↑z : P) = x := hx
    apply Subtype.ext
    show ((↑z : P), (v.1, z * v.1)) = (↑z, v)
    exact Prod.ext rfl (Prod.ext rfl h.symm)
  right_inv' := fun _ _ ↦ rfl
  open_source := chartP0.open_source.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine (chartP0.continuousOn.comp
      (continuous_fst.comp continuous_subtype_val).continuousOn (fun _ h ↦ h)).prodMk ?_
    exact (continuous_snd.comp continuous_subtype_val).fst.continuousOn
  continuousOn_invFun := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    exact (OnePoint.continuous_coe.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_fst.mul continuous_snd))

private def chartB1 : OpenPartialHomeomorph B V :=
  flipBHomeo.transOpenPartialHomeomorph chartB0

private lemma chartB_cover (q : B) : q ∈ chartB0.source ∨ q ∈ chartB1.source :=
  chartP_cover q.val.1

local instance : ChartedSpace V B := twoCharts chartB0 chartB1 chartB_cover

private lemma chartB_transition (a b : OpenPartialHomeomorph B V)
    (hab : (a = chartB0 ∧ b = chartB1) ∨ (a = chartB1 ∧ b = chartB0)) :
    ContDiffOn ℂ ω (a.symm.trans b) (a.symm.trans b).source := by
  have hne {z : ℂ} (hz : flipP (↑z) ∈ chartP0.source) : z ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hz
    exact OnePoint.coe_ne_infty t (ht.trans flipP_zero)
  have h {z : V} (hz : z.1 ≠ 0) :
      (chartP0 (flipP (↑z.1)), z.1 * z.2) = (z.1⁻¹, z.1 * z.2) := by
    rw [flipP_coe hz]
    rfl
  have hd (z : V) (hz : z.1 ≠ 0) :
      ContDiffAt ℂ ω (fun t : V ↦ (t.1⁻¹, t.1 * t.2)) z :=
    (contDiffAt_fst.inv hz).prodMk (contDiffAt_fst.mul contDiffAt_snd)
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hn (z : V) (hz : z ∈ (chartB0.symm.trans chartB1).source) : z.1 ≠ 0 :=
      hne hz.2
    intro z hz
    exact (hd z (hn z hz)).contDiffWithinAt.congr
      (fun t ht ↦ h (hn t ht)) (h (hn z hz))
  · have hn (z : V) (hz : z ∈ (chartB1.symm.trans chartB0).source) : z.1 ≠ 0 :=
      hne hz.2
    intro z hz
    exact (hd z (hn z hz)).contDiffWithinAt.congr
      (fun t ht ↦ h (hn t ht)) (h (hn z hz))

local instance : IsManifold 𝓘(ℂ, V) ω B :=
  twoCharts_isManifold _ _ chartB_cover
    (chartB_transition _ _ (Or.inl ⟨rfl, rfl⟩))
    (chartB_transition _ _ (Or.inr ⟨rfl, rfl⟩))

local instance : ChartedSpace (ℂ × V) A := prodChartedSpace ℂ P V V

local instance : IsManifold 𝓘(ℂ, ℂ × V) ω A := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod P V

private def f (x : P) : B := ⟨(x, 0), inLine_zero x⟩
private def g : B → A := Subtype.val

private lemma continuous_f : Continuous f :=
  (continuous_id.prodMk continuous_const).subtype_mk _

private lemma isEmbedding_f : IsEmbedding f :=
  (isEmbedding_graph continuous_const).of_comp continuous_f continuous_subtype_val

private lemma isEmbedding_g : IsEmbedding g := IsEmbedding.subtypeVal

private abbrev IP := 𝓘(ℂ, ℂ)
private abbrev IV := 𝓘(ℂ, V)
private abbrev IA := IP.prod IV
private abbrev IAself := 𝓘(ℂ, ℂ × V)

local instance : IsManifold IA ω A := IsManifold.prod P V

private lemma chartP0_mem : chartP0 ∈ atlas ℂ P := Or.inl rfl
private lemma chartP1_mem : chartP1 ∈ atlas ℂ P := Or.inr rfl
private lemma chartB0_mem : chartB0 ∈ atlas V B := Or.inl rfl
private lemma chartB1_mem : chartB1 ∈ atlas V B := Or.inr rfl

private lemma smoothChart {M H : Type*} [TopologicalSpace M]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [ChartedSpace H M]
    [IsManifold 𝓘(ℂ, H) ω M] {a : OpenPartialHomeomorph M H}
    (ha : a ∈ atlas H M) {x : M} (hx : x ∈ a.source) :
    ContMDiffAt 𝓘(ℂ, H) 𝓘(ℂ, H) ω a x :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ha) hx

private lemma smoothChartInv {M H : Type*} [TopologicalSpace M]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [ChartedSpace H M]
    [IsManifold 𝓘(ℂ, H) ω M] {a : OpenPartialHomeomorph M H}
    (ha : a ∈ atlas H M) (ht : a.target = univ) :
    ContMDiff 𝓘(ℂ, H) 𝓘(ℂ, H) ω a.symm :=
  fun x ↦ contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ha)
    (ht ▸ mem_univ x)

private lemma smoothInChart {M H N K W : Type*} [TopologicalSpace M]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [ChartedSpace H M]
    [IsManifold 𝓘(ℂ, H) ω M] [TopologicalSpace N] [TopologicalSpace K]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [ChartedSpace K N]
    {J : ModelWithCorners ℂ W K} [IsManifold J ω N]
    {a : OpenPartialHomeomorph M H} (ha : a ∈ atlas H M)
    {b : M → N} (hb : ContMDiff 𝓘(ℂ, H) J ω (b ∘ a.symm))
    {x : M} (hx : x ∈ a.source) :
    ContMDiffAt 𝓘(ℂ, H) J ω b x := by
  apply ((hb (a x)).comp x (smoothChart ha hx)).congr_of_eventuallyEq
  filter_upwards [a.open_source.mem_nhds hx] with y hy
  exact (congrArg b (a.left_inv hy)).symm

private lemma contMDiff_f : ContMDiff IP IV ω f := by
  have hv : ContMDiff IP IV ω (fun z : ℂ ↦ (z, (0 : ℂ))) :=
    (show ContDiff ℂ ω (fun z : ℂ ↦ (z, (0 : ℂ))) by fun_prop).contMDiff
  intro x
  rcases chartP_cover x with hx | hx
  · apply smoothInChart chartP0_mem _ hx
    have H : (f ∘ chartP0.symm) = (chartB0.symm ∘ fun z : ℂ ↦ (z, 0)) := by
      funext z
      apply Subtype.ext
      change ((↑z : P), ((0 : ℂ), 0)) = (↑z, (0, z * 0))
      simp
    rw [H]
    exact (smoothChartInv chartB0_mem rfl).comp hv
  · apply smoothInChart chartP1_mem _ hx
    have H : (f ∘ chartP1.symm) = (chartB1.symm ∘ fun z : ℂ ↦ (z, 0)) := by
      funext z
      apply Subtype.ext
      change (flipP (↑z), ((0 : ℂ), 0)) = (flipP (↑z), (z * 0, 0))
      simp
    rw [H]
    exact (smoothChartInv chartB1_mem rfl).comp hv

private lemma contMDiff_g : ContMDiff IV IA ω g := by
  have hfst : ContMDiff IV IP ω (Prod.fst : V → ℂ) :=
    (show ContDiff ℂ ω (Prod.fst : V → ℂ) from contDiff_fst).contMDiff
  intro q
  rcases chartB_cover q with hq | hq
  · apply smoothInChart chartB0_mem _ hq
    exact ((smoothChartInv chartP0_mem rfl).comp hfst).prodMk
      (show ContDiff ℂ ω (fun z : V ↦ (z.2, z.1 * z.2)) by fun_prop).contMDiff
  · apply smoothInChart chartB1_mem _ hq
    exact ((smoothChartInv chartP1_mem rfl).comp hfst).prodMk
      (show ContDiff ℂ ω (fun z : V ↦ (z.1 * z.2, z.2)) by fun_prop).contMDiff

private def p : B → V := Prod.snd ∘ g
private def r : B → P := Prod.fst ∘ g

private lemma contMDiff_p : ContMDiff IV IV ω p := contMDiff_snd.comp contMDiff_g
private lemma contMDiff_r : ContMDiff IV IP ω r := contMDiff_fst.comp contMDiff_g

private lemma mfderiv_f_injective (x : P) :
    Injective (mfderiv IP IV f x) := by
  have hcomp := mfderiv_comp x
    (contMDiff_r.mdifferentiableAt (by simp) : MDifferentiableAt IV IP r (f x))
    (contMDiff_f.mdifferentiableAt (by simp) : MDifferentiableAt IP IV f x)
  change mfderiv IP IP id x = _ at hcomp
  rw [mfderiv_id] at hcomp
  intro u v huv
  have h := congrArg (fun t : V ↦ mfderiv IV IP r (f x) t) huv
  change ((mfderiv IV IP r (f x)).comp (mfderiv IP IV f x)) u =
    ((mfderiv IV IP r (f x)).comp (mfderiv IP IV f x)) v at h
  rwa [← hcomp] at h

private lemma mfderiv_g_injective (q : B) :
    Injective (mfderiv IV IA g q) := by
  have hg : MDifferentiableAt IV IA g q := contMDiff_g.mdifferentiableAt (by simp)
  have aux {a : OpenPartialHomeomorph B V} (ha : a ∈ atlas V B) (hq : q ∈ a.source)
      (b : A → V) (hb : MDifferentiableAt IA IV b (g q))
      (H : b ∘ g = a) : Injective (mfderiv IV IA g q) := by
    have he := (mdifferentiable_of_mem_atlas (I := IV) ha).mfderiv_injective hq
    rw [← H, mfderiv_comp q hb hg] at he
    exact fun u v huv ↦ he (congrArg (mfderiv IA IV b (g q)) huv)
  have hp1 : MDifferentiable (𝓘(ℂ, V)) IP (Prod.fst : V → ℂ) :=
    (show Differentiable ℂ (Prod.fst : V → ℂ) from differentiable_fst).mdifferentiable
  have hp2 : MDifferentiable (𝓘(ℂ, V)) IP (Prod.snd : V → ℂ) :=
    (show Differentiable ℂ (Prod.snd : V → ℂ) from differentiable_snd).mdifferentiable
  rcases chartB_cover q with hq | hq
  · apply aux chartB0_mem hq (fun a ↦ (chartP0 a.1, a.2.1)) _ rfl
    exact ((mdifferentiableAt_atlas (I := IP) chartP0_mem hq).comp (g q)
      (mdifferentiableAt_fst (I' := IV))).prodMk_space
      (hp1.mdifferentiableAt.comp (g q) (mdifferentiableAt_snd (I := IP)))
  · apply aux chartB1_mem hq (fun a ↦ (chartP1 a.1, a.2.2)) _ rfl
    exact ((mdifferentiableAt_atlas (I := IP) chartP1_mem hq).comp (g q)
      (mdifferentiableAt_fst (I' := IV))).prodMk_space
      (hp2.mdifferentiableAt.comp (g q) (mdifferentiableAt_snd (I := IP)))

private lemma embed_f : HolomorphicEmbedding (E := ℂ) (F := V) f :=
  ⟨isEmbedding_f, contMDiff_f.mdifferentiable (by simp), mfderiv_f_injective⟩

private lemma embed_g : HolomorphicEmbedding (E := V) (F := ℂ × V) g := by
  refine ⟨isEmbedding_g, ?_, ?_⟩
  · change MDifferentiable IV 𝓘(ℂ, ℂ × V) g
    rw [modelWithCornersSelf_prod]
    exact contMDiff_g.mdifferentiable (by simp)
  · change ∀ x, Injective (mfderiv IV 𝓘(ℂ, ℂ × V) g x)
    rw [modelWithCornersSelf_prod]
    exact mfderiv_g_injective

private abbrev qSub (x : P) := normalSubspace (E := ℂ) (F := V) f x
private abbrev NF (x : P) := NormalFiber (E := ℂ) (F := V) f x

private lemma dcomp_prod (x : P) (u : TangentSpace IP x) :
    mfderiv IP IA (g ∘ f) x u = (u, 0) := by
  change mfderiv IP IA (fun y : P ↦ (y, (0 : V))) x u = (u, 0)
  rw [mfderiv_prod_left]
  rfl

private lemma dcomp_self (x : P) (u : TangentSpace IP x) :
    mfderiv IP IAself (g ∘ f) x u = (u, 0) := by
  unfold IAself
  rw [modelWithCornersSelf_prod]
  exact dcomp_prod x u

private lemma dg_df (x : P) (u : TangentSpace IP x) :
    mfderiv IV IA g (f x) (mfderiv IP IV f x u) = (u, 0) := by
  have hg : MDifferentiableAt IV IA g (f x) := contMDiff_g.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt IP IV f x := contMDiff_f.mdifferentiableAt (by simp)
  exact (mfderiv_comp_apply x hg hf u).symm.trans (dcomp_prod x u)

private lemma dp_eq (x : P) (v : TangentSpace IV (f x)) :
    mfderiv IV IV p (f x) v = (mfderiv IV IA g (f x) v).2 := by
  have hg : MDifferentiableAt IV IA g (f x) := contMDiff_g.mdifferentiableAt (by simp)
  unfold p
  rw [mfderiv_comp _ (mdifferentiableAt_snd (I := IP) (I' := IV)) hg, mfderiv_snd]
  rfl

private def projNormal (x : P) : NF x →ₗ[ℂ] V :=
  (qSub x).liftQ (mfderiv IV IV p (f x)).toLinearMap (by
    rintro _ ⟨u, rfl⟩
    change mfderiv IV IV p (f x) (mfderiv IP IV f x u) = 0
    rw [dp_eq, dg_df]
    rfl)

private lemma projNormal_rep (x : P) (v : TangentSpace IV (f x)) :
    projNormal x ((qSub x).mkQ v) = mfderiv IV IV p (f x) v := rfl

private lemma projNormal_injective (x : P) : Injective (projNormal x) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  obtain ⟨v, rfl⟩ := (qSub x).mkQ_surjective z
  rw [projNormal_rep, dp_eq] at hz
  apply (Submodule.Quotient.mk_eq_zero _).2
  refine ⟨(mfderiv IV IA g (f x) v).1, mfderiv_g_injective (f x) ?_⟩
  exact (dg_df x ((mfderiv IV IA g (f x) v).1)).trans (Prod.ext rfl hz.symm)

private def zeroP : P := ↑(0 : ℂ)

private lemma zeroP_in_chart : f zeroP ∈ chartB0.source := mem_range_self 0
private lemma infty_in_chart : f OnePoint.infty ∈ chartB1.source := ⟨0, rfl⟩

private lemma dp_chart_zero {a : OpenPartialHomeomorph B V}
    (ha : a ∈ atlas V B) {x : P} (hx : f x ∈ a.source) (hax : a (f x) = 0)
    {k : V → V} {L : V →L[ℂ] V} (hk : HasFDerivAt k L 0)
    (he : ∀ q ∈ a.source, p q = k (a q)) (v : TangentSpace IV (f x)) :
    mfderiv IV IV p (f x) v = L (mfderiv IV IV a (f x) v) := by
  have hEq : p =ᶠ[𝓝 (f x)] k ∘ a :=
    Filter.mem_of_superset (a.open_source.mem_nhds hx) fun q hq ↦ he q hq
  have hk' : HasMFDerivAt IV IV k (a (f x)) L := hax ▸ hk.hasMFDerivAt
  rw [hEq.mfderiv_eq, mfderiv_comp _ hk'.mdifferentiableAt
    (mdifferentiableAt_atlas ha hx), hk'.mfderiv]
  rfl

private lemma mul_hasFDerivAt_zero :
    HasFDerivAt (fun t : V ↦ t.1 * t.2) (0 : V →L[ℂ] ℂ) 0 := by
  have h₁ : HasFDerivAt (Prod.fst : V → ℂ) (ContinuousLinearMap.fst ℂ ℂ ℂ) 0 :=
    hasFDerivAt_fst
  have h₂ : HasFDerivAt (Prod.snd : V → ℂ) (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 :=
    hasFDerivAt_snd
  have h := h₁.mul h₂
  change HasFDerivAt (fun t : V ↦ t.1 * t.2)
    ((0 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ + (0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) 0 at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro t
  change (0 : ℂ) = 0 * t.2 + 0 * t.1
  simp

private lemma dp_zeroP (v : TangentSpace IV (f zeroP)) : mfderiv IV IV p (f zeroP) v =
    ((mfderiv IV IV chartB0 (f zeroP) v).2, 0) := by
  have h₂ : HasFDerivAt (Prod.snd : V → ℂ) (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 :=
    hasFDerivAt_snd
  exact dp_chart_zero chartB0_mem zeroP_in_chart rfl
    (h₂.prodMk mul_hasFDerivAt_zero) (by
      rintro ⟨⟨x, v⟩, h⟩ hx
      obtain ⟨z, rfl⟩ : ∃ z : ℂ, (↑z : P) = x := hx
      exact Prod.ext rfl h) v

private lemma dp_infty (v : TangentSpace IV (f OnePoint.infty)) :
    mfderiv IV IV p (f OnePoint.infty) v =
    (0, (mfderiv IV IV chartB1 (f OnePoint.infty) v).2) := by
  have h₂ : HasFDerivAt (Prod.snd : V → ℂ) (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 :=
    hasFDerivAt_snd
  exact dp_chart_zero chartB1_mem infty_in_chart rfl
    (mul_hasFDerivAt_zero.prodMk h₂) (by
      intro q hq
      have hline := (flipB q).property
      obtain ⟨z, hz⟩ : ∃ z : ℂ, (↑z : P) = (flipB q).val.1 := hq
      rw [← hz] at hline
      change q.val.2.1 = z * q.val.2.2 at hline
      have hchart : chartP0 (flipB q).val.1 = z :=
        (congrArg chartP0 hz).symm
      exact Prod.ext (hline.trans (congrArg (fun t : ℂ ↦ t * q.val.2.2) hchart.symm)) rfl) v

private lemma normalSection_vanish (s : ∀ x : P, NF x)
    (hs : ∀ x : P, HolomorphicNormalSectionAt (E := ℂ) (F := V) (G := ℂ) f id s x)
    (x : P) : s x = 0 := by
  let a : P → V := fun y ↦ projNormal y (s y)
  have ht : ContMDiff IV.tangent IV.tangent 1 (tangentMap IV IV p) :=
    contMDiff_p.contMDiff_tangentMap le_top
  have hT : MDifferentiable IV.tangent IV
      (fun v : TangentBundle IV B ↦ mfderiv IV IV p v.1 v.2) :=
    ((contMDiff_snd_tangentBundle_modelSpace V IV).comp ht).mdifferentiable one_ne_zero
  have ha : MDifferentiable IP IV a := by
    intro y
    obtain ⟨U, ho, hy, v, hv, hq⟩ := hs y
    apply (hT.mdifferentiableAt.comp y ((hv y hy).mdifferentiableAt (ho.mem_nhds hy))).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hy] with z hz
    change projNormal z (s z) = mfderiv IV IV p (f z) (v z)
    exact (congrArg (projNormal z) (hq z hz).symm).trans (projNormal_rep z (v z))
  have hz : (a zeroP).2 = 0 := by
    obtain ⟨v, hv⟩ := (qSub zeroP).mkQ_surjective (s zeroP)
    change (projNormal zeroP (s zeroP)).2 = 0
    rw [← hv, projNormal_rep, dp_zeroP]
  have hi : (a OnePoint.infty).1 = 0 := by
    obtain ⟨v, hv⟩ := (qSub OnePoint.infty).mkQ_surjective (s OnePoint.infty)
    change (projNormal OnePoint.infty (s OnePoint.infty)).1 = 0
    rw [← hv, projNormal_rep, dp_infty]
  apply projNormal_injective x
  rw [map_zero]
  exact Prod.ext ((congrArg Prod.fst (ha.apply_eq_of_compactSpace x _)).trans hi)
    ((congrArg Prod.snd (ha.apply_eq_of_compactSpace x _)).trans hz)


private lemma nonzero_lift : ∃ q : NF zeroP, q ≠ 0 := by
  have hc := mdifferentiable_of_mem_atlas (I := IV) chartB0_mem
  obtain ⟨v, hv⟩ := hc.mfderiv_surjective zeroP_in_chart (0, 1)
  refine ⟨(qSub zeroP).mkQ v, ?_⟩
  intro h
  have hz := congrArg (projNormal zeroP) h
  rw [map_zero, projNormal_rep, dp_zeroP] at hz
  exact one_ne_zero ((congrArg Prod.snd hv).symm.trans (congrArg Prod.fst hz))

private abbrev cSub (x : P) := normalSubspace (E := ℂ) (F := ℂ × V) (g ∘ f) x
private abbrev NC (x : P) := NormalFiber (E := ℂ) (F := ℂ × V) (g ∘ f) x

private def compSection (v : V) (x : P) : NC x :=
  (cSub x).mkQ (0, v)

private lemma compSection_holomorphic (v : V) (x : P) :
    HolomorphicNormalSectionAt (E := ℂ) (F := ℂ × V) (G := ℂ)
      (g ∘ f) id (compSection v) x := by
  refine ⟨univ, isOpen_univ, mem_univ _, fun _ ↦ (0, v), ?_, fun _ _ ↦ rfl⟩
  have hS : ContMDiff IP (IP.tangent.prod IV.tangent) 1
      (fun y : P ↦ ((⟨y, 0⟩ : TangentBundle IP P), (⟨0, v⟩ : TangentBundle IV V))) :=
    (Bundle.contMDiff_zeroSection ℂ (TangentSpace IP : P → Type)).prodMk contMDiff_const
  have hT : ContMDiff (IP.tangent.prod IV.tangent) IA.tangent 1
      (equivTangentBundleProd IP P IV V).symm := contMDiff_equivTangentBundleProd_symm
  have h : MDifferentiableOn IP IA.tangent
      (fun y : P ↦ (⟨(y, 0), (0, v)⟩ : TangentBundle IA A)) univ :=
    ((hT.comp hS).mdifferentiable one_ne_zero).mdifferentiableOn
  change MDifferentiableOn IP 𝓘(ℂ, ℂ × V).tangent
    (fun y : P ↦ (⟨(y, 0), (0, v)⟩ : TangentBundle 𝓘(ℂ, ℂ × V) A)) univ
  have transfer (J K : ModelWithCorners ℂ (ℂ × V) (ℂ × V)) (hJK : J = K)
      [IsManifold J ω A] [IsManifold K ω A]
      (hK : MDifferentiableOn IP K.tangent
        (fun y : P ↦ (⟨(y, 0), (0, v)⟩ : TangentBundle K A)) univ) :
      MDifferentiableOn IP J.tangent
        (fun y : P ↦ (⟨(y, 0), (0, v)⟩ : TangentBundle J A)) univ := by
    subst K
    exact hK
  exact @transfer IAself IA modelWithCornersSelf_prod
    (by rw [show IAself = IA from modelWithCornersSelf_prod]; exact IsManifold.prod P V)
    (IsManifold.prod P V) h

private lemma compSection_reaches (x : P) (q : NC x) : ∃ v : V, compSection v x = q := by
  obtain ⟨w, rfl⟩ := (cSub x).mkQ_surjective q
  refine ⟨w.2, ?_⟩
  have hmem : ((w.1, (0 : V)) : TangentSpace IAself ((g ∘ f) x)) ∈ cSub x :=
    ⟨w.1, dcomp_self x w.1⟩
  have hz : (cSub x).mkQ (w.1, (0 : V)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hmem
  calc
    compSection w.2 x = (cSub x).mkQ (w.1, 0) + (cSub x).mkQ (0, w.2) := by
      rw [hz, zero_add]
      rfl
    _ = (cSub x).mkQ w := by
      let u : TangentSpace IAself ((g ∘ f) x) := (w.1, 0)
      let v : TangentSpace IAself ((g ∘ f) x) := (0, w.2)
      exact ((cSub x).mkQ.map_add u v).symm.trans
        (congrArg (cSub x).mkQ (Prod.ext (add_zero _) (zero_add _)))

section Lift

universe u v u' v'

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

private def liftEquiv : ULift.{u} H ≃L[ℂ] H := ContinuousLinearEquiv.ulift

private def liftChart (a : OpenPartialHomeomorph M H) :
    OpenPartialHomeomorph (ULift.{v} M) (ULift.{u} H) :=
  (Homeomorph.ulift.transOpenPartialHomeomorph a).transHomeomorph liftEquiv.symm.toHomeomorph

local instance liftCharted : ChartedSpace (ULift.{u} H) (ULift.{v} M) where
  atlas := liftChart '' atlas H M
  chartAt x := liftChart (chartAt H x.down)
  mem_chart_source x := mem_chart_source H x.down
  chart_mem_atlas x := ⟨_, chart_mem_atlas H x.down, rfl⟩

private lemma liftChart_transition [IsManifold 𝓘(ℂ, H) ω M]
    {a b : OpenPartialHomeomorph M H} (ha : a ∈ atlas H M) (hb : b ∈ atlas H M) :
    ContDiffOn ℂ ω ((liftChart.{u, v} a).symm.trans (liftChart.{u, v} b))
      ((liftChart.{u, v} a).symm.trans (liftChart.{u, v} b)).source := by
  have h : ContDiffOn ℂ ω (a.symm.trans b) (a.symm.trans b).source :=
    by simpa only [contDiffPregroupoid, mfld_simps, inter_univ] using
      ((contDiffGroupoid ω 𝓘(ℂ, H)).compatible ha hb).1
  have hh := liftEquiv.{u}.symm.contDiff.comp_contDiffOn
    (h.comp liftEquiv.{u}.contDiff.contDiffOn
      (show MapsTo liftEquiv.{u} ((liftChart.{u, v} a).symm.trans (liftChart.{u, v} b)).source
        (a.symm.trans b).source from fun _ hx ↦ hx))
  exact hh

local instance liftManifold [IsManifold 𝓘(ℂ, H) ω M] :
    IsManifold 𝓘(ℂ, ULift.{u} H) ω (ULift.{v} M) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  simpa only [mfld_simps, inter_univ] using liftChart_transition.{u, v} ha hb

private def liftDiffeo :
    M ≃ₘ^ω⟮𝓘(ℂ, H), 𝓘(ℂ, ULift.{u} H)⟯ ULift.{v} M where
  toEquiv := Equiv.ulift.symm
  contMDiff_toFun x := by
    refine contMDiffAt_iff.2 ⟨continuous_uliftUp.continuousAt, ?_⟩
    apply liftEquiv.{u}.symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((chartAt H x).open_target.mem_nhds
      ((chartAt H x).map_source (mem_chart_source H x)))] with z hz
    exact congrArg liftEquiv.{u}.symm ((chartAt H x).right_inv hz)
    exact congrArg (fun y ↦ liftEquiv.{u}.symm (chartAt H x y))
      ((chartAt H x).left_inv (mem_chart_source H x))
  contMDiff_invFun x := by
    refine contMDiffAt_iff.2 ⟨continuous_uliftDown.continuousAt, ?_⟩
    apply liftEquiv.{u}.contDiff.contDiffWithinAt.congr_of_eventuallyEq
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((liftChart.{u, v} (chartAt H x.down)).open_target.mem_nhds
        ((liftChart (chartAt H x.down)).map_source (mem_chart_source H x.down)))] with z hz
    exact (chartAt H x.down).right_inv hz
    exact congrArg (fun y : ULift.{v} M ↦ chartAt H x.down y.down)
      ((liftChart.{u, v} (chartAt H x.down)).left_inv (mem_chart_source H x.down))

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
  {N : Type} [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold 𝓘(ℂ, H) ω M] [IsManifold 𝓘(ℂ, K) ω N]

private abbrev liftMap (b : M → N) (x : ULift.{v} M) : ULift.{v'} N := ⟨b x.down⟩

private abbrev liftD (x : M) :
    TangentSpace 𝓘(ℂ, H) x ≃L[ℂ] TangentSpace 𝓘(ℂ, ULift.{u} H) (ULift.up.{v} x) :=
  (liftDiffeo (H := H)).mfderivToContinuousLinearEquiv (by simp) x

omit [IsManifold 𝓘(ℂ, H) ω M] [IsManifold 𝓘(ℂ, K) ω N] in
private lemma liftMap_mdifferentiable {b : M → N}
    (hb : MDifferentiable 𝓘(ℂ, H) 𝓘(ℂ, K) b) :
    MDifferentiable 𝓘(ℂ, ULift.{u} H) 𝓘(ℂ, ULift.{u'} K) (liftMap.{v, v'} b) :=
  (liftDiffeo.contMDiff.mdifferentiable (by simp)).comp
    (hb.comp (liftDiffeo.symm.contMDiff.mdifferentiable (by simp)))

omit [IsManifold 𝓘(ℂ, H) ω M] [IsManifold 𝓘(ℂ, K) ω N] in
private lemma lift_deriv {b : M → N} (hb : MDifferentiable 𝓘(ℂ, H) 𝓘(ℂ, K) b)
    (x : M) (t : TangentSpace 𝓘(ℂ, H) x) :
    mfderiv 𝓘(ℂ, ULift.{u} H) 𝓘(ℂ, ULift.{u'} K) (liftMap.{v, v'} b) ⟨x⟩
      (liftD.{u, v} x t) = liftD.{u', v'} (b x) (mfderiv 𝓘(ℂ, H) 𝓘(ℂ, K) b x t) := by
  have hM : MDifferentiable 𝓘(ℂ, H) 𝓘(ℂ, ULift.{u} H)
      (liftDiffeo.{u, v} (H := H) : M → ULift.{v} M) :=
    liftDiffeo.contMDiff.mdifferentiable (by simp)
  have hN : MDifferentiable 𝓘(ℂ, K) 𝓘(ℂ, ULift.{u'} K)
      (liftDiffeo.{u', v'} (H := K) : N → ULift.{v'} N) :=
    liftDiffeo.contMDiff.mdifferentiable (by simp)
  exact (mfderiv_comp_apply x ((liftMap_mdifferentiable hb).mdifferentiableAt) hM.mdifferentiableAt t).symm.trans
    (mfderiv_comp_apply x hN.mdifferentiableAt hb.mdifferentiableAt t)

private lemma liftEmbedding {b : M → N} (hb : HolomorphicEmbedding (E := H) (F := K) b) :
    HolomorphicEmbedding (E := ULift.{u} H) (F := ULift.{u'} K) (liftMap.{v, v'} b) := by
  refine ⟨Homeomorph.ulift.symm.isEmbedding.comp (hb.1.comp Homeomorph.ulift.isEmbedding),
    liftMap_mdifferentiable hb.2.1, ?_⟩
  rintro ⟨x⟩ a c h
  obtain ⟨s, rfl⟩ := (liftD.{u, v} x).surjective a
  obtain ⟨t, rfl⟩ := (liftD.{u, v} x).surjective c
  have hst := (lift_deriv hb.2.1 x s).symm.trans (h.trans (lift_deriv hb.2.1 x t))
  exact congrArg (liftD.{u, v} x) (hb.2.2 x ((liftD.{u', v'} (b x)).injective hst))

private lemma liftSub {b : M → N} (hb : MDifferentiable 𝓘(ℂ, H) 𝓘(ℂ, K) b) (x : M) :
    (normalSubspace (E := H) (F := K) b x).map (liftD.{u', v'} (b x)).toLinearEquiv.toLinearMap =
      normalSubspace (E := ULift.{u} H) (F := ULift.{u'} K) (liftMap.{v, v'} b) ⟨x⟩ := by
  ext w
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨liftD.{u, v} x t, lift_deriv hb x t⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := (liftD.{u, v} x).surjective t
    exact ⟨mfderiv 𝓘(ℂ, H) 𝓘(ℂ, K) b x s, ⟨s, rfl⟩, (lift_deriv hb x s).symm⟩

private def liftQ {b : M → N} (hb : MDifferentiable 𝓘(ℂ, H) 𝓘(ℂ, K) b) (x : M) :
    NormalFiber (E := H) (F := K) b x ≃ₗ[ℂ]
      NormalFiber (E := ULift.{u} H) (F := ULift.{u'} K) (liftMap.{v, v'} b) ⟨x⟩ :=
  Submodule.Quotient.equiv _ _ (liftD.{u', v'} (b x)).toLinearEquiv (liftSub hb x)

private lemma liftSection {b : M → N} (hb : MDifferentiable 𝓘(ℂ, H) 𝓘(ℂ, K) b)
    {s : ∀ x : M, NormalFiber (E := H) (F := K) b x} {x : M}
    (hs : HolomorphicNormalSectionAt (E := H) (F := K) (G := H) b id s x) :
    HolomorphicNormalSectionAt (E := ULift.{u} H) (F := ULift.{u'} K) (G := ULift.{u} H)
      (liftMap.{v, v'} b) id (fun z ↦ liftQ hb z.down (s z.down)) ⟨x⟩ := by
  obtain ⟨U, ho, hx, w, hw, hq⟩ := hs
  have hd : MDifferentiable 𝓘(ℂ, ULift.{u} H) 𝓘(ℂ, H) (ULift.down : ULift.{v} M → M) :=
    (liftDiffeo.{u, v} (H := H) (M := M)).symm.contMDiff.mdifferentiable (by simp)
  have ht : MDifferentiable 𝓘(ℂ, K).tangent 𝓘(ℂ, ULift.{u'} K).tangent
      (tangentMap _ _ (ULift.up : N → ULift.{v'} N)) :=
    ((liftDiffeo.{u', v'} (H := K) (M := N)).contMDiff.contMDiff_tangentMap
      (m := 1) le_top).mdifferentiable one_ne_zero
  refine ⟨ULift.down ⁻¹' U, ho.preimage continuous_uliftDown, hx,
    fun z ↦ liftD.{u', v'} (b z.down) (w z.down), ?_, ?_⟩
  · exact ht.comp_mdifferentiableOn (hw.comp hd.mdifferentiableOn fun _ hz ↦ hz)
  · intro z hz
    exact congrArg (liftQ hb z.down) (hq z.down hz)

private lemma liftD_down (x : M) (t : TangentSpace 𝓘(ℂ, ULift.{u} H) (ULift.up.{v} x)) :
    mfderiv 𝓘(ℂ, ULift.{u} H) 𝓘(ℂ, H) (ULift.down : ULift.{v} M → M) ⟨x⟩ t =
      (liftD.{u, v} x).symm t := by
  obtain ⟨w, rfl⟩ := (liftD.{u, v} x).surjective t
  let d := liftDiffeo.{u, v} (H := H) (M := M)
  have h := mfderiv_comp_apply x (d.symm.contMDiff.mdifferentiableAt (by simp))
    (d.contMDiff.mdifferentiableAt (by simp)) w
  have heq : (⇑d.symm ∘ ⇑d) = id := funext d.symm_apply_apply
  rw [heq, mfderiv_id] at h
  exact h.symm.trans ((liftD.{u, v} x).symm_apply_apply w).symm

private lemma unliftSection {b : M → N} (hb : MDifferentiable 𝓘(ℂ, H) 𝓘(ℂ, K) b)
    {s : ∀ z : ULift.{v} M, NormalFiber (E := ULift.{u} H) (F := ULift.{u'} K)
      (liftMap.{v, v'} b) z} {x : M}
    (hs : HolomorphicNormalSectionAt (E := ULift.{u} H) (F := ULift.{u'} K) (G := ULift.{u} H)
      (liftMap.{v, v'} b) id s ⟨x⟩) :
    HolomorphicNormalSectionAt (E := H) (F := K) (G := H) b id
      (fun y ↦ (liftQ hb y).symm (s ⟨y⟩)) x := by
  obtain ⟨U, ho, hx, w, hw, hq⟩ := hs
  have hd : MDifferentiable 𝓘(ℂ, H) 𝓘(ℂ, ULift.{u} H) (ULift.up : M → ULift.{v} M) :=
    (liftDiffeo.{u, v} (H := H) (M := M)).contMDiff.mdifferentiable (by simp)
  have ht : MDifferentiable 𝓘(ℂ, ULift.{u'} K).tangent 𝓘(ℂ, K).tangent
      (tangentMap _ _ (ULift.down : ULift.{v'} N → N)) :=
    ((liftDiffeo.{u', v'} (H := K) (M := N)).symm.contMDiff.contMDiff_tangentMap
      (m := 1) le_top).mdifferentiable one_ne_zero
  refine ⟨ULift.up ⁻¹' U, ho.preimage continuous_uliftUp, hx,
    fun y ↦ mfderiv 𝓘(ℂ, ULift.{u'} K) 𝓘(ℂ, K) ULift.down ⟨b y⟩ (w ⟨y⟩), ?_, ?_⟩
  · exact ht.comp_mdifferentiableOn (hw.comp hd.mdifferentiableOn fun _ hy ↦ hy)
  · intro y hy
    apply (liftQ hb y).injective
    rw [LinearEquiv.apply_symm_apply]
    have hh := congrArg (fun t ↦ (normalSubspace (E := ULift.{u} H) (F := ULift.{u'} K)
        (liftMap.{v, v'} b) (ULift.up y)).mkQ ((liftD.{u', v'} (b y)) t))
      (liftD_down (b y) (w ⟨y⟩))
    exact hh.trans ((congrArg _ ((liftD.{u', v'} (b y)).apply_symm_apply (w ⟨y⟩))).trans
      (hq ⟨y⟩ hy))

local instance [FiniteDimensional ℂ H] : FiniteDimensional ℂ (ULift.{u} H) :=
  FiniteDimensional.of_injective liftEquiv.toLinearEquiv.toLinearMap liftEquiv.injective

local instance [SecondCountableTopology M] : SecondCountableTopology (ULift.{v} M) :=
  Homeomorph.ulift.secondCountableTopology

universe ue uf ug ux uy uz

private theorem liftedDisproof : ¬ (type_of% @OMA.S_mo_403078.main.{ue, uf, ug, ux, uy, uz}) := by
  intro h
  let : SecondCountableTopology B := isEmbedding_g.secondCountableTopology
  obtain ⟨e, he⟩ := h (E := ULift.{ue} ℂ) (F := ULift.{uf} V) (G := ULift.{ug} (ℂ × V))
    (liftMap.{ux, uy} f) (liftMap.{uy, uz} g) (liftEmbedding embed_f) (liftEmbedding embed_g)
  obtain ⟨q, hq⟩ := nonzero_lift
  let x : ULift.{ux} P := ⟨zeroP⟩
  have hb := embed_g.2.1.comp embed_f.2.1
  let t := (e x).symm (liftQ embed_f.2.1 zeroP q, 0)
  let Q (y : P) : NC y ≃ₗ[ℂ]
      NormalFiber (E := ULift.{ue} ℂ) (F := ULift.{ug} (ℂ × V))
        (liftMap.{ux, uz} (g ∘ f)) (ULift.up y) := liftQ hb y
  obtain ⟨v, hv⟩ := compSection_reaches zeroP ((Q zeroP).symm t)
  let s := fun z : ULift.{ux} P ↦ Q z.down (compSection v z.down)
  have hs (y : P) := liftSection hb (compSection_holomorphic v y)
  have hw (y : P) := unliftSection embed_f.2.1 ((he s (ULift.up y)).mp (hs y)).1
  have hz := normalSection_vanish _ hw zeroP
  have hsx : s x = t := (congrArg (Q zeroP) hv).trans ((Q zeroP).apply_symm_apply t)
  let R : NF zeroP ≃ₗ[ℂ] NormalFiber (E := ULift.{ue} ℂ) (F := ULift.{uf} V)
      (liftMap.{ux, uy} f) x := liftQ embed_f.2.1 zeroP
  change R.symm (e x (s x)).1 = 0 at hz
  have hex : (e x (s x)).1 = R q := by
    rw [hsx]
    exact congrArg Prod.fst ((e x).apply_symm_apply (R q, 0))
  rw [hex, LinearEquiv.symm_apply_apply] at hz
  exact hq hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403078.main) := by
  exact liftedDisproof

end Lift

end
