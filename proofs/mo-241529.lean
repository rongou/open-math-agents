import OMAStatements.S_mo_241529

open Function Set Topology OMA.S_mo_241529
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace OMA.PermutationBundle

private theorem orbitMk_eq_iff {H X : Type*} [Group H] [MulAction H X] {x y : X} :
    orbitMk H x = orbitMk H y ↔ ∃ h : H, h • y = x :=
  Quotient.eq''.trans MulAction.mem_orbit_iff

private theorem openQuot {H X : Type*} [Group H] [MulAction H X]
    [TopologicalSpace X] [ContinuousConstSMul H X] :
    IsOpenQuotientMap (orbitMk H : X → Orb H X) :=
  MulAction.isOpenQuotientMap_quotientMk

private theorem orbitMap_continuous {H X Y : Type*} [Group H]
    [MulAction H X] [MulAction H Y] [TopologicalSpace X] [TopologicalSpace Y]
    [ContinuousConstSMul H X] {f : X → Y} (hf : ∀ (h : H) x, f (h • x) = h • f x)
    (hc : Continuous f) : Continuous (orbitMap f hf) :=
  (openQuot (H := H) (X := X)).continuous_comp_iff.mp (continuous_quot_mk.comp hc)

private theorem projectiveHausdorff : T2Space RealProjectivePlane := by
  let M := Fin 3 → ℝ
  let D := {v : M // v ≠ 0}
  let q : D → RealProjectivePlane := Projectivization.mk' ℝ
  have hq : IsOpenQuotientMap q := by
    let : MulAction ℝˣ D := inferInstance
    let : ContinuousConstSMul ℝˣ D :=
      ⟨fun a => (continuous_const_smul a).comp continuous_subtype_val |>.subtype_mk _⟩
    have hqeq (x y : D) : q x = q y ↔ ∃ a : ℝˣ, a • y = x :=
      (Projectivization.mk_eq_mk_iff ℝ x.val y.val x.property y.property).trans
        ⟨fun ⟨a, h⟩ => ⟨a, Subtype.ext h⟩,
          fun ⟨a, h⟩ => ⟨a, congrArg Subtype.val h⟩⟩
    refine ⟨Quotient.mk''_surjective, continuous_quot_mk, ?_⟩
    intro U hU
    change IsOpen (q ⁻¹' (q '' U))
    have hs : q ⁻¹' (q '' U) = ⋃ a : ℝˣ, (fun x : D => a • x) '' U := by
      ext x
      constructor
      · rintro ⟨y, hy, he⟩
        obtain ⟨a,ha⟩ := (hqeq x y).mp he.symm
        exact mem_iUnion.mpr ⟨a,y,hy,ha⟩
      · intro h
        obtain ⟨a,y,hy,ha⟩ := mem_iUnion.mp h
        exact ⟨y,hy,(hqeq x y).mpr ⟨a,ha⟩ |>.symm⟩
    rw [hs]
    exact isOpen_iUnion fun a => isOpenMap_smul a U hU
  rw [t2_iff_isClosed_diagonal, ← (hq.prodMap hq).isQuotientMap.isClosed_preimage]
  have hm : (Prod.map q q) ⁻¹' diagonal RealProjectivePlane =
      ⋂ (i : Fin 3) (j : Fin 3), {p : D × D | p.1.val i * p.2.val j = p.1.val j * p.2.val i} := by
    ext p
    rcases p with ⟨x,y⟩
    change (Projectivization.mk ℝ x.val x.property = Projectivization.mk ℝ y.val y.property) ↔ _
    rw [Projectivization.mk_eq_mk_iff']
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha⟩ i j
      rw [← ha]
      change (a * y.val i) * y.val j = (a * y.val j) * y.val i
      ring
    · intro h
      obtain ⟨i, hi⟩ : ∃ i, y.val i ≠ 0 := by
        by_contra! hn
        exact y.property (funext hn)
      refine ⟨x.val i / y.val i, funext fun j => ?_⟩
      change (x.val i / y.val i) * y.val j = x.val j
      rw [div_mul_eq_mul_div, div_eq_iff hi]
      exact h i j
  rw [hm]
  have h₁ (i : Fin 3) : Continuous (fun p : D × D => p.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have h₂ (i : Fin 3) : Continuous (fun p : D × D => p.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((h₁ i).mul (h₂ j)) ((h₁ j).mul (h₂ i))

private theorem compactOrbitHausdorff {G Z : Type*} [Group G] [MulAction G Z]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace Z] [T2Space Z]
    [ContinuousSMul G Z] : T2Space (Orb G Z) := by
  let q : Z → Orb G Z := orbitMk G
  rw [t2_iff_isClosed_diagonal, ← ((openQuot (H := G) (X := Z)).prodMap
    (openQuot (H := G) (X := Z))).isQuotientMap.isClosed_preimage]
  have hr : (Prod.map q q) ⁻¹' diagonal (Orb G Z) =
      Prod.snd '' {p : G × (Z × Z) | p.1 • p.2.2 = p.2.1} := by
    ext p
    change (orbitMk G p.1 = orbitMk G p.2) ↔ _
    rw [orbitMk_eq_iff]
    exact ⟨fun ⟨g, hg⟩ => ⟨(g,p), hg, rfl⟩,
      fun ⟨⟨g,w⟩, hg, hw⟩ => ⟨g, hw ▸ hg⟩⟩
  rw [hr]
  exact isClosedMap_snd_of_compactSpace _ (isClosed_eq (by fun_prop) (by fun_prop))

/-- Separate the nonidentity translates of a point and intersect the resulting neighborhoods. -/
private theorem openSlice {H Z : Type*} [Group H] [Finite H] [TopologicalSpace Z]
    [T2Space Z] [MulAction H Z] [ContinuousConstSMul H Z]
    (free : ∀ (h : H) (z : Z), h • z = z → h = 1) (z : Z) :
    ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      ∀ (h : H) (x : Z), x ∈ U → h • x ∈ U → h = 1 := by
  classical
  have hsep (h : {h : H // h ≠ 1}) :
      ∃ A B : Set Z, IsOpen A ∧ IsOpen B ∧ z ∈ A ∧ (h.val • z) ∈ B ∧ Disjoint A B :=
    t2_separation (fun heq => h.property (free h.val z heq.symm))
  choose A B hA hB hzA hzB hd using hsep
  let U := ⋂ h, A h ∩ (fun x => h.val • x) ⁻¹' B h
  refine ⟨U, isOpen_iInter_of_finite fun h => (hA h).inter
    ((hB h).preimage (continuous_const_smul h.val)), mem_iInter.mpr fun h => ⟨hzA h, hzB h⟩,
    ?_⟩
  intro h x hx hh
  by_contra hn
  let a : {h : H // h ≠ 1} := ⟨h,hn⟩
  exact (disjoint_left.mp (hd a)) ((mem_iInter.mp hh a).1) ((mem_iInter.mp hx a).2)

private theorem associated {H Z V : Type*} [Group H] [Finite H]
    [TopologicalSpace Z] [T2Space Z] [MulAction H Z] [ContinuousConstSMul H Z]
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [MulAction H V] [ContinuousConstSMul H V]
    (free : ∀ (h : H) (z : Z), h • z = z → h = 1)
    (linear : ∀ h : H, ∃ L : V ≃ₗ[ℝ] V, ∀ v, L v = h • v) :
    Associated H Z V := by
  refine ⟨orbitMap_continuous _ continuous_fst, ?_, ?_, ?_⟩
  · intro z
    constructor
    · intro v w h
      obtain ⟨a, ha⟩ := orbitMk_eq_iff.mp (congrArg Subtype.val h)
      have h1 := free a z (congrArg Prod.fst ha)
      exact (congrArg Prod.snd ha).symm.trans (by rw [h1, one_smul])
    · rintro ⟨t, ht⟩
      obtain ⟨⟨x,v⟩, rfl⟩ := (openQuot (H := H) (X := Z × V)).surjective t
      obtain ⟨a, ha⟩ := orbitMk_eq_iff.mp ht
      have ha' : a • z = x := ha
      exact ⟨a⁻¹ • v, Subtype.ext (orbitMk_eq_iff.mpr
        ⟨a⁻¹, Prod.ext (by change a⁻¹ • x = z; rw [← ha', inv_smul_smul]) rfl⟩)⟩
  · intro z
    obtain ⟨U, hU, hz, hu⟩ := openSlice free z
    have hup := hU.isOpenEmbedding_subtypeVal
    have hprod : IsOpenMap (fun p : U × V => (p.1.val,p.2)) :=
      hup.isOpenMap.prodMap IsOpenMap.id
    refine ⟨U, hU, hz,
      IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((openQuot (H := H)).continuous.comp continuous_subtype_val) ?_
        ((openQuot (H := H)).isOpenMap.comp hup.isOpenMap),
      IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((openQuot (H := H)).continuous.comp (continuous_subtype_val.prodMap continuous_id)) ?_
        ((openQuot (H := H)).isOpenMap.comp hprod), ?_⟩
    · intro x y he
      obtain ⟨a, ha⟩ := orbitMk_eq_iff.mp he
      have h1 := hu a y.val y.property (ha.symm ▸ x.property)
      exact Subtype.ext (ha.symm.trans (by rw [h1, one_smul]))
    · intro x y he
      obtain ⟨a, ha⟩ := orbitMk_eq_iff.mp he
      have hz' : a • y.1.val = x.1.val := congrArg Prod.fst ha
      have h1 := hu a y.1.val y.1.property (hz'.symm ▸ x.1.property)
      exact Prod.ext (Subtype.ext (hz'.symm.trans (by rw [h1, one_smul])))
        ((congrArg Prod.snd ha).symm.trans (by rw [h1, one_smul]))
    · ext t
      constructor
      · rintro ⟨⟨u,v⟩, rfl⟩
        exact ⟨u.val, u.property, rfl⟩
      · obtain ⟨⟨x,v⟩, rfl⟩ := (openQuot (H := H) (X := Z × V)).surjective t
        rintro ⟨u, hu', he⟩
        obtain ⟨a, ha⟩ := orbitMk_eq_iff.mp he
        exact ⟨(⟨u,hu'⟩, a • v), orbitMk_eq_iff.mpr ⟨a, Prod.ext ha rfl⟩⟩
  · intro z z' he
    obtain ⟨a, ha⟩ := orbitMk_eq_iff.mp he.symm
    obtain ⟨L, hL⟩ := linear a
    exact ⟨L, fun v => (orbitMk_eq_iff.mpr ⟨a, Prod.ext ha (hL v).symm⟩).symm⟩

private theorem equivariantPullback {H Z Y V : Type*} [Group H] [Finite H]
    [TopologicalSpace Z] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace V]
    [MulAction H Z] [MulAction H Y] [MulAction H V]
    [ContinuousConstSMul H Z] [ContinuousConstSMul H Y] [ContinuousConstSMul H V]
    (r : Z → Y) (hr : ∀ (h : H) z, r (h • z) = h • r z) (hc : Continuous r)
    (free : ∀ (h : H) (y : Y), h • y = y → h = 1) :
    IsHomeomorph (comparison (V := V) r hr) := by
  let j := comparison (V := V) r hr
  have hj : Bijective j := by
    constructor
    · intro a b
      obtain ⟨⟨x,v⟩, rfl⟩ := (openQuot (H := H) (X := Z × V)).surjective a
      obtain ⟨⟨z,w⟩, rfl⟩ := (openQuot (H := H) (X := Z × V)).surjective b
      intro he
      have h₁ : orbitMk H x = orbitMk H z := congrArg (fun p => p.val.1) he
      have h₂ : orbitMk H (r x,v) = orbitMk H (r z,w) := congrArg (fun p => p.val.2) he
      obtain ⟨a, ha⟩ := orbitMk_eq_iff.mp h₁
      obtain ⟨b, hb⟩ := orbitMk_eq_iff.mp h₂
      have hg : a • r z = b • r z := (hr a z).symm.trans ((congrArg r ha).trans (congrArg Prod.fst hb).symm)
      have h1 := free (b⁻¹ * a) (r z) (by rw [mul_smul, hg, inv_smul_smul])
      have hab : a = b := by simpa using (congrArg (b * ·) h1)
      have hb' : b • w = v := congrArg Prod.snd hb
      rw [← hab] at hb'
      exact orbitMk_eq_iff.mpr ⟨a, Prod.ext ha hb'⟩
    · rintro ⟨⟨a,b⟩, hm⟩
      obtain ⟨x,rfl⟩ := (openQuot (H := H) (X := Z)).surjective a
      obtain ⟨⟨y,v⟩,rfl⟩ := (openQuot (H := H) (X := Y × V)).surjective b
      obtain ⟨a,ha⟩ := orbitMk_eq_iff.mp hm
      exact ⟨orbitMk H (x,a • v), Subtype.ext (Prod.ext rfl
        (orbitMk_eq_iff.mpr ⟨a, Prod.ext ha rfl⟩))⟩
  have hjc : Continuous j := ((orbitMap_continuous _ continuous_fst).prodMk
    (orbitMap_continuous _ (hc.prodMap continuous_id))).subtype_mk _
  have hjo : IsOpenMap j := by
    classical
    apply (openQuot (H := H) (X := Z × V)).isOpenMap_iff.mpr
    intro U hU
    let Q : Z × (Y × V) → Orb H Z × Orb H (Y × V) :=
      Prod.map (orbitMk H) (orbitMk H)
    -- Inside the pullback, exclude all graphs of the nonidentity translates of `r`.
    let O : Set (Z × (Y × V)) :=
      ((fun p => (p.1,p.2.2)) ⁻¹' U) ∩
        ⋂ a : {a : H // a ≠ 1}, {p | p.2.1 ≠ a.val • r p.1}
    have hO : IsOpen O := (hU.preimage (by fun_prop)).inter
      (isOpen_iInter_of_finite fun a =>
        (isClosed_eq (continuous_fst.comp continuous_snd)
          ((continuous_const_smul a.val).comp (hc.comp continuous_fst))).isOpen_compl)
    have hQ : IsOpenMap Q := (openQuot (H := H) (X := Z)).isOpenMap.prodMap
      (openQuot (H := H) (X := Y × V)).isOpenMap
    have himg : (j ∘ orbitMk H) '' U = Subtype.val ⁻¹' (Q '' O) := by
      ext p
      constructor
      · rintro ⟨⟨x,v⟩, hx, rfl⟩
        refine ⟨(x,(r x,v)), ⟨hx, mem_iInter.mpr fun a h => a.property
          (free a.val (r x) h.symm)⟩, rfl⟩
      · rintro ⟨⟨x,y,v⟩, ⟨hx, hy⟩, hp⟩
        have eq : orbitMk H (r x) = orbitMk H y := by
          have hh := p.property
          rw [← hp] at hh
          exact hh
        obtain ⟨a,ha⟩ := orbitMk_eq_iff.mp eq.symm
        have h1 : a = 1 := by
          by_contra hn
          exact (mem_iInter.mp hy ⟨a,hn⟩) ha.symm
        rw [h1, one_smul] at ha
        refine ⟨(x,v), hx, Subtype.ext ?_⟩
        rw [← hp]
        change (orbitMk H x, orbitMk H (r x,v)) = (orbitMk H x, orbitMk H (y,v))
        rw [ha]
    rw [himg]
    exact (hQ _ hO).preimage continuous_subtype_val
  exact (Equiv.ofBijective j hj |>.toHomeomorphOfContinuousOpen hjc hjo).isHomeomorph

private theorem orbitPresentation {H X B : Type*} [Group H] [MulAction H X]
    [TopologicalSpace X] [ContinuousConstSMul H X] [TopologicalSpace B]
    (f : X → B) (hf : IsOpenQuotientMap f)
    (h : ∀ x y, f x = f y ↔ orbitMk H x = orbitMk H y) :
    ∃ e : Orb H X ≃ₜ B, ∀ x, e (orbitMk H x) = f x := by
  let u : Orb H X → B :=
    Quotient.lift f fun x y hr => (h x y).2 (Quotient.sound hr)
  have hb : Bijective u := by
    refine ⟨?_, fun b => let ⟨x, hx⟩ := hf.surjective b; ⟨orbitMk H x, hx⟩⟩
    intro x y
    obtain ⟨x,rfl⟩ := (openQuot (H := H) (X := X)).surjective x
    obtain ⟨y,rfl⟩ := (openQuot (H := H) (X := X)).surjective y
    exact (h x y).1
  refine ⟨(Equiv.ofBijective u hb).toHomeomorphOfContinuousOpen
    ((openQuot (H := H) (X := X)).continuous_comp_iff.mp hf.continuous)
    ((openQuot (H := H) (X := X)).isOpenMap_iff.mpr hf.isOpenMap), fun _ => rfl⟩

private theorem diagram {G E P : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace E] [T2Space E] [MulAction G E] [ContinuousSMul G E]
    [TopologicalSpace P] [T2Space P] [MulAction G P] [ContinuousSMul G P]
    (free : ∀ (g : G) (e : E), g • e = e → g = 1) (k : ℕ) :
    Diagram G E P k := by
  let X := Config P k
  let H := Perm k
  let V := Coord k
  let : MulAction G X := configAction G P k
  let : MulAction H (E × X) := actOnSecond
  let Y := Orb G (E × X)
  let : MulAction H Y := quotientAction
    (fun (_g : G) (_h : H) (_x : E × X) => rfl)
  change Associated H (E × X) V ∧ Associated H Y V ∧ _
  have : ContinuousSMul G X := by
    constructor
    have hi (i : Fin k) : Continuous (fun p : G × X => p.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    exact (continuous_pi fun i => continuous_fst.smul (hi i)).subtype_mk _
  have : ContinuousConstSMul H X := by
    constructor
    intro σ
    have hi (i : Fin k) : Continuous (fun x : X => x.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (continuous_pi fun i => hi (σ.symm i)).subtype_mk _
  have : ContinuousConstSMul H V :=
    ⟨fun σ => continuous_pi fun i => continuous_apply (σ.symm i)⟩
  have : ContinuousConstSMul H (E × X) :=
    ⟨fun σ => continuous_fst.prodMk ((continuous_const_smul σ).comp continuous_snd)⟩
  have : T2Space Y := compactOrbitHausdorff
  have : ContinuousConstSMul H Y := by
    constructor
    intro σ
    exact (openQuot (H := G) (X := E × X)).continuous_comp_iff.mp
      ((openQuot (H := G) (X := E × X)).continuous.comp (continuous_const_smul σ))
  have hX (σ : H) (x : X) (hx : σ • x = x) : σ = 1 := by
    have hi (i : Fin k) : σ.symm i = i :=
      x.property (congrArg (fun c : X => c.val i) hx)
    have hσ : σ.symm = 1 := Equiv.ext hi
    exact (Equiv.symm_symm σ).symm.trans (congrArg Equiv.symm hσ)
  have hZ (σ : H) (z : E × X) (hz : σ • z = z) : σ = 1 :=
    hX σ z.2 (congrArg Prod.snd hz)
  have hY (σ : H) (y : Y) (hy : σ • y = y) : σ = 1 := by
    obtain ⟨z, rfl⟩ := (openQuot (H := G) (X := E × X)).surjective y
    change orbitMk G (σ • z) = orbitMk G z at hy
    obtain ⟨g,hg⟩ := orbitMk_eq_iff.mp hy
    have hg1 : g = 1 := free g z.1 (congrArg Prod.fst hg)
    rw [hg1, one_smul] at hg
    exact hZ σ z hg.symm
  have hlin (σ : H) : ∃ L : V ≃ₗ[ℝ] V, ∀ v, L v = σ • v := by
    refine ⟨{ toFun := fun v => v ∘ σ.symm
              invFun := fun v => v ∘ σ
              left_inv := fun v => funext fun i => congrArg v (σ.symm_apply_apply i)
              right_inv := fun v => funext fun i => congrArg v (σ.apply_symm_apply i)
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }, fun _ => rfl⟩
  refine ⟨associated hZ hlin, associated hY hlin, ?_, ?_, ?_, fun _ _ => rfl⟩
  · refine Exists.imp (fun _ h a x => h (a,x))
      (orbitPresentation (H := H) (X := E × X) (Prod.map id (orbitMk H))
        (IsOpenQuotientMap.id.prodMap (openQuot (H := H) (X := X))) ?_)
    intro x y
    rw [orbitMk_eq_iff]
    constructor
    · intro h
      obtain ⟨a,ha⟩ := orbitMk_eq_iff.mp (congrArg Prod.snd h)
      exact ⟨a, Prod.ext (congrArg Prod.fst h).symm ha⟩
    · rintro ⟨a,ha⟩
      exact Prod.ext (congrArg Prod.fst ha).symm
        (orbitMk_eq_iff.mpr ⟨a, congrArg Prod.snd ha⟩)
  · let f : (E × X) × V → E × Orb H (X × V) :=
      Prod.map id (orbitMk H) ∘ Homeomorph.prodAssoc E X V
    have hf : IsOpenQuotientMap f :=
      (IsOpenQuotientMap.id.prodMap (openQuot (H := H) (X := X × V))).comp
        ⟨(Homeomorph.prodAssoc E X V).surjective, (Homeomorph.prodAssoc E X V).continuous,
          (Homeomorph.prodAssoc E X V).isOpenMap⟩
    refine Exists.imp (fun _ h a x v => h ((a,x),v)) (orbitPresentation (H := H) f hf ?_)
    intro x y
    rw [orbitMk_eq_iff]
    constructor
    · intro h
      obtain ⟨a,ha⟩ := orbitMk_eq_iff.mp (congrArg Prod.snd h)
      exact ⟨a, Prod.ext (Prod.ext (congrArg Prod.fst h).symm (congrArg Prod.fst ha))
        (congrArg (Prod.snd : X × V → V) ha)⟩
    · rintro ⟨a,ha⟩
      exact Prod.ext (congrArg (fun t : (E × X) × V => t.1.1) ha).symm
        (orbitMk_eq_iff.mpr ⟨a, Prod.ext (congrArg (fun t : (E × X) × V => t.1.2) ha)
          (congrArg (Prod.snd : (E × X) × V → V) ha)⟩)
  · exact equivariantPullback (orbitMk G) (fun _ _ => rfl)
      (openQuot (H := G) (X := E × X)).continuous hY

end OMA.PermutationBundle

theorem OMA.solution : type_of% @OMA.S_mo_241529.main := by
  let : T2Space RealProjectivePlane := OMA.PermutationBundle.projectiveHausdorff
  exact fun _ _ _ _ _ _ _ _ _ _ _ h k => OMA.PermutationBundle.diagram h k
