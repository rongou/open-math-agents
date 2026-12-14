import OMAStatements.S_mo_415279

/-
Crux. For every universe u, every X Y : TopCat.{u}, and every p : X ⟶ Y,
assume that for every k : ℕ, every s : SimplexCategory.toTop.{u}.obj (.mk k) ⟶ Y,
and every n : ℕ, (integralHomology.{u} n).map (pullback.fst s p) is an isomorphism.
Then for every n : ℕ, (integralHomology.{u} n).map p is an isomorphism.

Use the category of topological simplices over Y, with all commuting continuous
maps as morphisms. In degree n, the singular chains of the pullbacks are generated
by the graphs of the global n-simplices of X in their respective model objects.
Every local generator factors through its graph by a unique morphism over Y.
The corresponding facts for Y use the identity simplices as model generators.
This gives degreewise projective diagrams whose colimits are the global chains.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial


namespace OMA.BundleDescent

universe u

open OMA.S_mo_415279

noncomputable section

private abbrev simplex (n : ℕ) := SimplexCategory.toTop.{u}.obj (.mk n)

private abbrev Models (Y : TopCat.{u}) :=
  InducedCategory (Over Y) (fun s : Σ n : ℕ, simplex n ⟶ Y => Over.mk s.2)

private abbrev cover {X Y : TopCat.{u}} (p : X ⟶ Y) : Models Y ⥤ TopCat.{u} where
  obj a := pullback a.2 p
  map {a b} f := pullback.lift (pullback.fst a.2 p ≫ f.hom.left) (pullback.snd a.2 p) (by
    rw [Category.assoc]
    change pullback.fst a.2 p ≫ (f.hom.left ≫ (Over.mk b.2).hom) = _
    rw [Over.w f.hom]
    exact pullback.condition)
  map_id a := by
    apply pullback.hom_ext
    · simp
    · simp
  map_comp {a b c} f g := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rfl
    · simp only [Category.assoc, pullback.lift_snd]

private lemma cover_map_snd {X Y : TopCat.{u}} (p : X ⟶ Y)
    {a b : Models Y} (f : a ⟶ b) :
    (cover p).map f ≫ pullback.snd b.2 p = pullback.snd a.2 p :=
  pullback.lift_snd _ _ _

private lemma cover_map_fst {X Y : TopCat.{u}} (p : X ⟶ Y)
    {a b : Models Y} (f : a ⟶ b) :
    (cover p).map f ≫ pullback.fst b.2 p = pullback.fst a.2 p ≫ f.hom.left :=
  pullback.lift_fst _ _ _

private def coverTo {X Y : TopCat.{u}} (p : X ⟶ Y) :
    cover p ⟶ (Functor.const (Models Y)).obj X where
  app a := pullback.snd a.2 p
  naturality a b f := by
    change _ = pullback.snd a.2 p ≫ 𝟙 X
    rw [Category.comp_id]
    exact cover_map_snd p f

private abbrev base {Y : TopCat.{u}} : Models Y ⥤ TopCat.{u} :=
  inducedFunctor _ ⋙ Over.forget Y

private def baseTo (Y : TopCat.{u}) : base ⟶ (Functor.const (Models Y)).obj Y where
  app a := a.2
  naturality a b f := by
    change f.hom.left ≫ b.2 = a.2 ≫ 𝟙 Y
    simpa using Over.w f.hom

private def coverProj {X Y : TopCat.{u}} (p : X ⟶ Y) : cover p ⟶ base where
  app a := pullback.fst a.2 p
  naturality a b f := by
    exact cover_map_fst p f

private lemma cover_square {X Y : TopCat.{u}} (p : X ⟶ Y) (a : Models Y) :
    (coverProj p).app a ≫ (baseTo Y).app a = (coverTo p).app a ≫ p :=
  pullback.condition

private structure Basis {J : Type u} [Category.{u} J] {Z D : TopCat.{u}}
    {F : J ⥤ TopCat.{u}} (c : F ⟶ (Functor.const J).obj Z) where
  model : (D ⟶ Z) → J
  gen : ∀ x, D ⟶ F.obj (model x)
  image : ∀ x, gen x ≫ c.app (model x) = x
  bij : ∀ a, Function.Bijective
    (fun q : Σ x, model x ⟶ a => gen q.1 ≫ F.map q.2)

private lemma Basis.image_factor {J : Type u} [Category.{u} J] {Z D : TopCat.{u}}
    {F : J ⥤ TopCat.{u}} {c : F ⟶ (Functor.const J).obj Z}
    (b : Basis (D := D) c) (a : J) (q : Σ x, b.model x ⟶ a) :
    (b.gen q.1 ≫ F.map q.2) ≫ c.app a = q.1 := by
  rw [Category.assoc, c.naturality]
  simpa using b.image q.1

private def coverBasis {X Y : TopCat.{u}} (p : X ⟶ Y) (n : ℕ) :
    Basis (D := simplex n) (coverTo p) where
  model x := ⟨n, x ≫ p⟩
  gen x := pullback.lift (𝟙 _) x (by simp)
  image x := pullback.lift_snd _ _ _
  bij a := by
    constructor
    · rintro ⟨x, f⟩ ⟨y, g⟩ h
      have he : x = y := by
        have h' := congrArg (fun (m : simplex n ⟶ (cover p).obj a) =>
          m ≫ pullback.snd a.2 p) h
        change (pullback.lift (𝟙 _) x _ ≫ (cover p).map f) ≫ pullback.snd a.2 p =
          (pullback.lift (𝟙 _) y _ ≫ (cover p).map g) ≫ pullback.snd a.2 p at h'
        rw [Category.assoc, Category.assoc, cover_map_snd, cover_map_snd] at h'
        exact (pullback.lift_snd _ _ _).symm.trans (h'.trans (pullback.lift_snd _ _ _))
      subst y
      congr 1
      apply InducedCategory.hom_ext
      apply Over.OverMorphism.ext
      have h' := congrArg (fun (m : simplex n ⟶ (cover p).obj a) =>
        m ≫ pullback.fst a.2 p) h
      change (pullback.lift (𝟙 _) x _ ≫ (cover p).map f) ≫ pullback.fst a.2 p =
        (pullback.lift (𝟙 _) x _ ≫ (cover p).map g) ≫ pullback.fst a.2 p at h'
      rw [Category.assoc, Category.assoc, cover_map_fst, cover_map_fst] at h'
      simpa only [pullback.lift_fst_assoc, Category.id_comp] using h' 
    · intro s
      let x := s ≫ pullback.snd a.2 p
      let b : Models Y := ⟨n, x ≫ p⟩
      let f : b ⟶ a := InducedCategory.homMk (X := b) (Y := a)
        (Over.homMk (s ≫ pullback.fst a.2 p) (by
          change (s ≫ pullback.fst a.2 p) ≫ a.2 = x ≫ p
          rw [Category.assoc, Category.assoc]
          exact congrArg (fun k => s ≫ k) (pullback.condition (f := a.2) (g := p)))
        )
      refine ⟨⟨x, f⟩, ?_⟩
      change pullback.lift (𝟙 _) x _ ≫ (cover p).map f = s
      apply pullback.hom_ext
      · change (pullback.lift (𝟙 _) x _ ≫ (cover p).map f) ≫ pullback.fst a.2 p =
          s ≫ pullback.fst a.2 p
        rw [Category.assoc, cover_map_fst, pullback.lift_fst_assoc, Category.id_comp]
        rfl
      · change (pullback.lift (𝟙 _) x _ ≫ (cover p).map f) ≫ pullback.snd a.2 p =
          s ≫ pullback.snd a.2 p
        rw [Category.assoc, cover_map_snd]
        exact pullback.lift_snd _ _ _

private def baseBasis (Y : TopCat.{u}) (n : ℕ) :
    Basis (D := simplex n) (baseTo Y) where
  model x := ⟨n, x⟩
  gen _ := 𝟙 _
  image _ := Category.id_comp _
  bij a := by
    constructor
    · rintro ⟨x, f⟩ ⟨y, g⟩ h
      change 𝟙 _ ≫ f.hom.left = 𝟙 _ ≫ g.hom.left at h
      simp only [Category.id_comp] at h
      have he : x = y := (Over.w f.hom).symm.trans
        ((congrArg (fun k => k ≫ a.2) h).trans (Over.w g.hom))
      subst y
      congr 1
      exact InducedCategory.hom_ext (Over.OverMorphism.ext h)
    · intro s
      let b : Models Y := ⟨n, s ≫ a.2⟩
      let f : b ⟶ a := InducedCategory.homMk (X := b) (Y := a) (Over.homMk s rfl)
      exact ⟨⟨s ≫ a.2, f⟩, Category.id_comp s⟩

private abbrev Groups := AddCommGrpCat.{u}
private abbrev coeff : Groups.{u} := integralCoefficients.{u}
private abbrev chains : TopCat.{u} ⥤ ChainComplex Groups.{u} ℕ :=
  (singularChainComplexFunctor.{u} Groups.{u}).obj coeff.{u}
private abbrev degree (n : ℕ) : TopCat.{u} ⥤ Groups.{u} :=
  chains ⋙ HomologicalComplex.eval _ _ n

private abbrev inc {n : ℕ} {Z : TopCat.{u}} (s : simplex n ⟶ Z) :
    coeff.{u} ⟶ (degree n).obj Z := (TopCat.toSSet.obj Z).ιChainComplex (ULift.up s)

private lemma inc_map {n : ℕ} {Z W : TopCat.{u}} (s : simplex n ⟶ Z) (f : Z ⟶ W) :
    inc s ≫ (degree n).map f = inc (s ≫ f) :=
  SSet.ι_chainComplexMap_f (TopCat.toSSet.obj Z) (TopCat.toSSet.obj W)
    (TopCat.toSSet.map f) coeff.{u} (n := n) (ULift.up s)

private lemma inc_ext {n : ℕ} {Z : TopCat.{u}} {M : Groups.{u}}
    {f g : (degree n).obj Z ⟶ M} (h : ∀ s, inc s ≫ f = inc s ≫ g) : f = g := by
  apply SSet.chainComplex_hom_ext
  rintro ⟨s⟩
  exact h s

private abbrev chainDesc {n : ℕ} {Z : TopCat.{u}} {M : Groups.{u}}
    (f : (simplex n ⟶ Z) → (coeff.{u} ⟶ M)) : (degree n).obj Z ⟶ M :=
  Sigma.desc (fun s : (TopCat.toSSet.obj Z) _⦋n⦌ => f s.down)

private lemma inc_desc {n : ℕ} {Z : TopCat.{u}} {M : Groups.{u}}
    (f : (simplex n ⟶ Z) → (coeff.{u} ⟶ M)) (s : simplex n ⟶ Z) :
    inc s ≫ chainDesc f = f s :=
  Sigma.ι_desc _ _

private lemma coeff_projective : Projective (coeff.{u} : Groups.{u}) := by
  constructor
  intro U V f e he
  obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective e).mp he (f ⟨1⟩)
  let g : coeff.{u} ⟶ U := AddCommGrpCat.ofHom
    { toFun := fun z => z.down • x
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul x a.down b.down }
  refine ⟨g, ?_⟩
  ext z
  change e (z.down • x) = f z
  have hz : z.down • (ULift.up (1 : ℤ) : coeff.{u}) = z := by
    apply ULift.ext
    change z.down • (1 : ℤ) = z.down
    rw [zsmul_eq_mul, mul_one]
    rfl
  rw [map_zsmul, hx, ← map_zsmul, hz]

section Basis

variable {J : Type u} [Category.{u} J] {Z : TopCat.{u}} {n : ℕ}
  {F : J ⥤ TopCat.{u}} {c : F ⟶ (Functor.const J).obj Z}
  (b : Basis (D := simplex n) c)

private lemma Basis.nat_ext {N : J ⥤ Groups.{u}} {η η' : F ⋙ degree n ⟶ N}
    (h : ∀ x, inc (b.gen x) ≫ η.app (b.model x) = inc (b.gen x) ≫ η'.app (b.model x)) :
    η = η' := by
  apply NatTrans.ext
  funext a
  apply inc_ext
  intro s
  obtain ⟨⟨x, f⟩, rfl⟩ := (b.bij a).2 s
  calc
    _ = (inc (b.gen x) ≫ η.app (b.model x)) ≫ N.map f := by
      rw [Category.assoc, ← η.naturality, ← Category.assoc]
      exact congrArg (fun k => k ≫ η.app a) (inc_map (b.gen x) (F.map f)).symm
    _ = (inc (b.gen x) ≫ η'.app (b.model x)) ≫ N.map f := by rw [h x]
    _ = _ := by
      rw [Category.assoc, ← η'.naturality, ← Category.assoc]
      exact congrArg (fun k => k ≫ η'.app a) (inc_map (b.gen x) (F.map f))

private def Basis.extensionApp {N : J ⥤ Groups.{u}}
    (g : ∀ x, coeff.{u} ⟶ N.obj (b.model x)) (a : J) :
    (F ⋙ degree n).obj a ⟶ N.obj a :=
  chainDesc (fun s =>
    let q := (Equiv.ofBijective _ (b.bij a)).symm s
    g q.1 ≫ N.map q.2)

private lemma Basis.extensionApp_spec {N : J ⥤ Groups.{u}}
    (g : ∀ x, coeff.{u} ⟶ N.obj (b.model x)) (a : J) (x : simplex n ⟶ Z) (f : b.model x ⟶ a) :
    inc (b.gen x ≫ F.map f) ≫ b.extensionApp g a = g x ≫ N.map f := by
  rw [Basis.extensionApp, inc_desc]
  let E := Equiv.ofBijective _ (b.bij a)
  have h : E.symm (b.gen x ≫ F.map f) = ⟨x, f⟩ := E.symm_apply_apply ⟨x, f⟩
  exact congrArg (fun q : Σ x, b.model x ⟶ a => g q.1 ≫ N.map q.2) h

private def Basis.extension {N : J ⥤ Groups.{u}}
    (g : ∀ x, coeff.{u} ⟶ N.obj (b.model x)) : F ⋙ degree n ⟶ N where
  app a := b.extensionApp g a
  naturality a a' f := by
    apply inc_ext
    intro s
    obtain ⟨⟨x, j⟩, rfl⟩ := (b.bij a).2 s
    change inc (b.gen x ≫ F.map j) ≫ ((degree n).map (F.map f) ≫ b.extensionApp g a') =
      inc (b.gen x ≫ F.map j) ≫ (b.extensionApp g a ≫ N.map f)
    rw [← Category.assoc, inc_map, Category.assoc (b.gen x), ← F.map_comp,
      b.extensionApp_spec, ← Category.assoc, b.extensionApp_spec, N.map_comp, Category.assoc]

private lemma Basis.extension_spec {N : J ⥤ Groups.{u}}
    (g : ∀ x, coeff.{u} ⟶ N.obj (b.model x)) (x : simplex n ⟶ Z) :
    inc (b.gen x) ≫ (b.extension g).app (b.model x) = g x := by
  change inc (b.gen x) ≫ b.extensionApp g (b.model x) = g x
  have h := b.extensionApp_spec g _ x (𝟙 _)
  rw [F.map_id, N.map_id, Category.comp_id, Category.comp_id] at h
  exact h

include b in
private lemma Basis.projective : Projective (F ⋙ degree n) := by
  constructor
  intro E N f e he
  letI := coeff_projective
  letI (a : J) : Epi (e.app a) := (NatTrans.epi_iff_epi_app _).mp he a
  let g (x : simplex n ⟶ Z) := Projective.factorThru
    (inc (b.gen x) ≫ f.app (b.model x)) (e.app (b.model x))
  refine ⟨b.extension g, b.nat_ext ?_⟩
  intro x
  rw [NatTrans.comp_app, ← Category.assoc, b.extension_spec]
  exact Projective.factorThru_comp _ _

private abbrev degreeCocone : Cocone (F ⋙ degree n) where
  pt := (degree n).obj Z
  ι := {
    app a := (degree n).map (c.app a)
    naturality a a' f := by
      change (degree n).map (F.map f) ≫ (degree n).map (c.app a') =
        (degree n).map (c.app a) ≫ 𝟙 _
      rw [Category.comp_id, ← (degree n).map_comp]
      have h := c.naturality f
      change F.map f ≫ c.app a' = c.app a ≫ 𝟙 Z at h
      exact congrArg (degree n).map (h.trans (Category.comp_id (c.app a))) }

private def Basis.degreeIsColimit : IsColimit (degreeCocone (c := c) (n := n)) where
  desc t := chainDesc (fun x => inc (b.gen x) ≫ t.ι.app (b.model x))
  fac t a := by
    apply inc_ext
    intro s
    obtain ⟨⟨x, j⟩, rfl⟩ := (b.bij a).2 s
    change inc (b.gen x ≫ F.map j) ≫ ((degree n).map (c.app a) ≫ _) = _
    have hn := t.ι.naturality j
    change (degree n).map (F.map j) ≫ t.ι.app a = t.ι.app (b.model x) ≫ 𝟙 _ at hn
    rw [← Category.assoc, inc_map, b.image_factor a ⟨x, j⟩, inc_desc,
      ← inc_map, Category.assoc, hn, Category.comp_id]
  uniq t m hm := by
    apply inc_ext
    intro x
    rw [inc_desc]
    have h := hm (b.model x)
    change (degree n).map (c.app (b.model x)) ≫ m = _ at h
    rw [← h, ← Category.assoc, inc_map, b.image]
    rfl

end Basis

section Complex

variable {J : Type u} [Category.{u} J]

private abbrev diagramComplex (F : J ⥤ TopCat.{u}) :
    ChainComplex (J ⥤ Groups.{u}) ℕ where
  X n := F ⋙ degree n
  d i j := {
    app a := (chains.obj (F.obj a)).d i j
    naturality a a' f := (chains.map (F.map f)).comm i j }
  shape i j h := NatTrans.ext (funext (fun a => (chains.obj (F.obj a)).shape i j h))
  d_comp_d' i j k _ _ := NatTrans.ext (funext (fun a => (chains.obj (F.obj a)).d_comp_d i j k))

private def diagramMap {F G : J ⥤ TopCat.{u}} (η : F ⟶ G) :
    diagramComplex F ⟶ diagramComplex G where
  f n := Functor.whiskerRight η (degree n)
  comm' i j _ := NatTrans.ext (funext (fun a => (chains.map (η.app a)).comm i j))

private instance additive_colim : (colim : (J ⥤ Groups.{u}) ⥤ Groups.{u}).Additive := by
  constructor
  intro A B f g
  apply colimit.hom_ext
  intro a
  change colimit.ι A a ≫ colimMap (f + g) = colimit.ι A a ≫ (colimMap f + colimMap g)
  simp only [ι_colimMap, Preadditive.comp_add, NatTrans.app_add, Preadditive.add_comp]

private abbrev chainColim :
    ChainComplex (J ⥤ Groups.{u}) ℕ ⥤ ChainComplex Groups.{u} ℕ :=
  (colim : (J ⥤ Groups.{u}) ⥤ Groups.{u}).mapHomologicalComplex (.down ℕ)

private def globalMap {Z : TopCat.{u}} {F : J ⥤ TopCat.{u}}
    (c : F ⟶ (Functor.const J).obj Z) :
    chainColim.obj (diagramComplex F) ⟶ chains.obj Z where
  f n := colimit.desc _ (degreeCocone (c := c) (n := n))
  comm' i j _ := by
    apply colimit.hom_ext
    intro a
    change colimit.ι (F ⋙ degree i) a ≫
      (colimit.desc _ (degreeCocone (c := c) (n := i)) ≫ (chains.obj Z).d i j) =
      colimit.ι (F ⋙ degree i) a ≫
        (colimMap ((diagramComplex F).d i j) ≫ colimit.desc _ (degreeCocone (c := c) (n := j)))
    erw [← Category.assoc, colimit.ι_desc, ← Category.assoc, ι_colimMap,
      Category.assoc, colimit.ι_desc]
    exact (chains.map (c.app a)).comm i j

private lemma globalMap_iso {Z : TopCat.{u}} {F : J ⥤ TopCat.{u}}
    (c : F ⟶ (Functor.const J).obj Z) (b : ∀ n, Basis (D := simplex n) c) :
    IsIso (globalMap c) := by
  haveI (n : ℕ) : IsIso ((globalMap c).f n) :=
    (IsColimit.coconePointUniqueUpToIso (colimit.isColimit (F ⋙ degree n))
      (b n).degreeIsColimit).isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

private lemma global_naturality {Z Z' : TopCat.{u}} {F G : J ⥤ TopCat.{u}}
    (c : F ⟶ (Functor.const J).obj Z) (c' : G ⟶ (Functor.const J).obj Z')
    (η : F ⟶ G) (p : Z ⟶ Z') (h : ∀ a, η.app a ≫ c'.app a = c.app a ≫ p) :
    chainColim.map (diagramMap η) ≫ globalMap c' = globalMap c ≫ chains.map p := by
  apply HomologicalComplex.hom_ext
  intro n
  apply colimit.hom_ext
  intro a
  change colimit.ι (F ⋙ degree n) a ≫
    (colimMap (Functor.whiskerRight η (degree n)) ≫ colimit.desc _ (degreeCocone (c := c'))) =
    colimit.ι (F ⋙ degree n) a ≫ (colimit.desc _ (degreeCocone (c := c)) ≫ (degree n).map p)
  rw [← Category.assoc, ι_colimMap, Category.assoc, colimit.ι_desc,
    ← Category.assoc, colimit.ι_desc]
  change (degree n).map (η.app a) ≫ (degree n).map (c'.app a) =
    (degree n).map (c.app a) ≫ (degree n).map p
  rw [← (degree n).map_comp, ← (degree n).map_comp, h]

end Complex

private lemma simplex_descent {X Y : TopCat.{u}} (p : X ⟶ Y)
    (h : ∀ (k : ℕ) (s : simplex k ⟶ Y) (n : ℕ),
      IsIso ((integralHomology.{u} n).map (pullback.fst s p))) :
    ∀ n : ℕ, IsIso ((integralHomology.{u} n).map p) := by
  let f := diagramMap (coverProj p)
  have hq : QuasiIso f := by
    apply (HomologicalComplex.quasiIso_iff_evaluation f).2
    intro a
    apply (quasiIso_iff _).2
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).2
    exact h a.1 a.2 n
  letI (n : ℕ) : Projective ((diagramComplex (cover p)).X n) := (coverBasis p n).projective
  letI (n : ℕ) : Projective ((diagramComplex (base (Y := Y))).X n) := (baseBasis Y n).projective
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective f).1 hq
  haveI : QuasiIso (chainColim.map f) :=
    he ▸ (Functor.mapHomotopyEquiv colim e).quasiIso_hom
  letI := globalMap_iso (coverTo p) (coverBasis p)
  letI := globalMap_iso (baseTo Y) (baseBasis Y)
  haveI : QuasiIso (globalMap (coverTo p) ≫ chains.map p) := by
    rw [← global_naturality (coverTo p) (baseTo Y) (coverProj p) p (cover_square p)]
    change QuasiIso (chainColim.map f ≫ globalMap (baseTo Y))
    infer_instance
  haveI : QuasiIso (chains.map p) :=
    quasiIso_of_comp_left (globalMap (coverTo p)) _
  intro n
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).1
    (inferInstance : QuasiIsoAt (chains.map p) n)

end
end OMA.BundleDescent

open Set Bundle Topology Metric
open scoped unitInterval

namespace OMA.BundleHomology

universe u v w z

variable {A : Type u} {X : Type v} {Y : Type w} {F : Type z}
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]

private abbrev Pull (p : C(X, Y)) (g : C(A, Y)) := {q : A × X // p q.2 = g q.1}

private def preservesBase (p : C(X, Y)) {g h : C(A, Y)} (e : Pull p g ≃ₜ Pull p h) : Prop :=
  ∀ q : Pull p g, (e.toEquiv.toFun q).val.1 = q.val.1

noncomputable section

variable (p : C(X, Y)) (g h : C(A, Y)) (e : Trivialization F p) {U K : Set A}

private def movePoint (hh : MapsTo h U e.baseSet) (heq : EqOn g h Uᶜ)
    (q : Pull p g) : Pull p h := by
  classical
  refine ⟨(q.1.1, if q.1.1 ∈ U then e.lift q.1.2 (h q.1.1) else q.1.2), ?_⟩
  dsimp
  split
  · exact e.proj_lift (hh ‹_›)
  · exact q.2.trans (heq ‹_›)

private lemma continuous_movePoint (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hg : MapsTo g U e.baseSet) (hh : MapsTo h U e.baseSet) (heq : EqOn g h Kᶜ) :
    Continuous (movePoint p g h e hh (heq.mono (compl_subset_compl.mpr hKU))) := by
  classical
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_fst.comp continuous_subtype_val
  let V : Set (Pull p g) := (fun q : Pull p g => q.1.1) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_fst.comp continuous_subtype_val)
  have hloc : ContinuousOn (fun q : Pull p g => e.lift q.1.2 (h q.1.1)) V := by
    let arg : Pull p g → X := fun q => q.1.2
    have harg : MapsTo arg V e.source := fun q hq =>
      e.mem_source.mpr (by rw [q.2]; exact hg hq)
    have harg' : Continuous arg := continuous_snd.comp continuous_subtype_val
    unfold Bundle.Trivialization.lift
    apply e.continuousOn_invFun.comp
    · exact (h.continuous.comp
        (continuous_fst.comp continuous_subtype_val)).continuousOn.prodMk
          ((e.continuousOn_toFun.comp harg'.continuousOn harg).snd)
    · exact fun q hq => e.mem_target.mpr (hh hq)
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q.1.1 ∈ U
  · apply (hloc.continuousAt (hV.mem_nhds hq)).congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds hq] with r hr
    change r.1.1 ∈ U at hr
    simp [movePoint, hr]
  · have hKo : IsOpen ((fun q : Pull p g => q.1.1) ⁻¹' Kᶜ) :=
      hK.isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val)
    apply (continuous_snd.comp continuous_subtype_val).continuousAt.congr_of_eventuallyEq
    filter_upwards [hKo.mem_nhds (show q.1.1 ∈ Kᶜ from fun hk => hq (hKU hk))] with r hr
    change r.1.1 ∈ Kᶜ at hr
    by_cases hru : r.1.1 ∈ U
    · have hproj : h r.1.1 = p r.1.2 := (heq hr).symm.trans r.2.symm
      simp [movePoint, hru, hproj, e.lift_self (by rw [r.2]; exact hg hru)]
    · simp [movePoint, hru]

private lemma movePoint_inverse (hg : MapsTo g U e.baseSet) (hh : MapsTo h U e.baseSet)
    (heq : EqOn g h Uᶜ) (q : Pull p g) :
    movePoint p h g e hg heq.symm (movePoint p g h e hh heq q) = q := by
  classical
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · by_cases hq : q.1.1 ∈ U
    · change (if q.1.1 ∈ U then e.lift
        (if q.1.1 ∈ U then e.lift q.1.2 (h q.1.1) else q.1.2)
        (g q.1.1) else _) = q.1.2
      simp only [if_pos hq]
      unfold Bundle.Trivialization.lift
      change e.toOpenPartialHomeomorph.symm
        (g q.1.1, (e (e.toOpenPartialHomeomorph.symm (h q.1.1, (e q.1.2).2))).2) = q.1.2
      rw [e.apply_symm_apply' (hh hq), ← q.2]
      exact e.symm_apply_mk_proj (e.mem_source.mpr (by rw [q.2]; exact hg hq))
    · simp [movePoint, hq]

private def moveOver (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hg : MapsTo g U e.baseSet) (hh : MapsTo h U e.baseSet) (heq : EqOn g h Kᶜ) :
    {m : Pull p g ≃ₜ Pull p h // preservesBase p m} := by
  let eq := heq.mono (compl_subset_compl.mpr hKU)
  refine ⟨{
    toFun := movePoint p g h e hh eq
    invFun := movePoint p h g e hg eq.symm
    left_inv := movePoint_inverse p g h e hg hh eq
    right_inv := movePoint_inverse p h g e hh hg eq.symm
    continuous_toFun := continuous_movePoint p g h e hU hK hKU hg hh heq
    continuous_invFun := continuous_movePoint p h g e hU hK hKU hh hg heq.symm
  }, fun _ => rfl⟩

variable {p} {g h}

private lemma over_trans {r : C(A, Y)}
    (e₁ : {m : Pull p g ≃ₜ Pull p h // preservesBase p m})
    (e₂ : {m : Pull p h ≃ₜ Pull p r // preservesBase p m}) :
    Nonempty {m : Pull p g ≃ₜ Pull p r // preservesBase p m} :=
  ⟨⟨e₁.1.trans e₂.1, fun q => (e₂.2 (e₁.1 q)).trans (e₁.2 q)⟩⟩

private def atTime (H : C(A × I, Y)) (t : I) : C(A, Y) :=
  H.comp ⟨fun a => (a, t), continuous_id.prodMk continuous_const⟩

private lemma transport_slab {ι : Type*} [Fintype ι]
    (H : C(A × I, Y)) (U : ι → Set A) (ho : ∀ i, IsOpen (U i))
    (T : ι → Trivialization F p)
    (hchart : ∀ i a, a ∈ U i → ∀ t, H (a, t) ∈ (T i).baseSet)
    (ρ : PartitionOfUnity ι A) (hρ : ρ.IsSubordinate U) :
    Nonempty {m : Pull p (atTime H 0) ≃ₜ Pull p (atTime H 1) // preservesBase p m} := by
  classical
  let gS (s : Finset ι) : C(A, Y) :=
    H.comp ⟨fun a => (a, projIcc 0 1 zero_le_one (∑ i ∈ s, ρ i a)),
      continuous_id.prodMk (continuous_projIcc.comp
        (continuous_finset_sum s (fun i _ => (ρ i).continuous)))⟩
  have he (s : Finset ι) :
      Nonempty {m : Pull p (gS ∅) ≃ₜ Pull p (gS s) // preservesBase p m} := by
    induction s using Finset.induction with
    | empty => exact ⟨⟨Homeomorph.refl _, fun _ => rfl⟩⟩
    | @insert i s hi ih =>
      obtain ⟨m⟩ := ih
      have heq : EqOn (gS s) (gS (insert i s)) (tsupport (ρ i : A → ℝ))ᶜ := by
        intro a ha
        have hz : ρ i a = 0 :=
          Function.notMem_support.mp (fun hm => ha (subset_closure hm))
        change H (a, projIcc 0 1 zero_le_one (∑ j ∈ s, ρ j a)) =
          H (a, projIcc 0 1 zero_le_one (∑ j ∈ insert i s, ρ j a))
        rw [Finset.sum_insert hi, hz, zero_add]
      exact over_trans m (moveOver p _ _ (T i) (ho i) isClosed_closure (hρ i)
        (fun a ha => hchart i a ha _) (fun a ha => hchart i a ha _) heq)
  have h0 : gS ∅ = atTime H 0 := by
    ext a
    change H (a, projIcc 0 1 zero_le_one (∑ i ∈ (∅ : Finset ι), ρ i a)) = H (a, 0)
    rw [Finset.sum_empty, projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ I from (0 : I).2)]
    rfl
  have h1 : gS Finset.univ = atTime H 1 := by
    ext a
    change H (a, projIcc 0 1 zero_le_one (∑ i, ρ i a)) = H (a, 1)
    rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ a),
      projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ I from (1 : I).2)]
    rfl
  rw [← h0, ← h1]
  exact he Finset.univ

private lemma transport {B : Type*} [MetricSpace B] [CompactSpace B]
    (H : C(B × I, Y)) (htriv : ∀ y, ∃ e : Trivialization F p, y ∈ e.baseSet) :
    Nonempty {m : Pull p (atTime H 0) ≃ₜ Pull p (atTime H 1) // preservesBase p m} := by
  classical
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (c := fun e : Trivialization F p => H ⁻¹' e.baseSet) isCompact_univ
    (fun e => e.open_baseSet.preimage H.continuous) (by
      intro q _
      obtain ⟨e, he⟩ := htriv (H q)
      exact mem_iUnion.mpr ⟨e, he⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let time (k : ℕ) (t : I) : I := projIcc 0 1 zero_le_one ((↑k + (t : ℝ)) / (↑n + 1))
  have htime (k : ℕ) (t : I) : dist (time k t) (time k 0) < δ := by
    calc
      _ ≤ 1 * dist (((k : ℝ) + (t : ℝ)) / ((n : ℝ) + 1)) (((k : ℝ) + 0) / ((n : ℝ) + 1)) := by
        exact (LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1)).dist_le_mul _ _
      _ = (t : ℝ) / ((n : ℝ) + 1) := by
        rw [one_mul, Real.dist_eq, ← sub_div, add_sub_add_left_eq_sub, sub_zero,
          abs_of_nonneg (div_nonneg t.2.1 (by positivity))]
      _ ≤ 1 / ((n : ℝ) + 1) := div_le_div_of_nonneg_right t.2.2 (by positivity)
      _ < δ := hn
  have hstep (k : ℕ) :
      Nonempty {m : Pull p (atTime H (time k 0)) ≃ₜ Pull p (atTime H (time (k + 1) 0)) //
        preservesBase p m} := by
    let Hk : C(B × I, Y) :=
      H.comp ⟨fun q => (q.1, time k q.2), continuous_fst.prodMk
        (continuous_projIcc.comp (by fun_prop))⟩
    choose e he using fun a : B => hball (a, time k 0) (mem_univ _)
    have hcover : (univ : Set B) ⊆ ⋃ a : B, ball a δ := by
      intro a _
      exact mem_iUnion.mpr ⟨a, mem_ball_self hδ⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ : B => isOpen_ball) hcover
    let U (i : s) := ball (i : B) δ
    have hU : univ ⊆ ⋃ i : s, U i := by
      intro a _
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_univ a))
      obtain ⟨hsi, hai⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i, hsi⟩, hai⟩
    obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U (fun _ => isOpen_ball) hU
    have hnext : atTime Hk 1 = atTime H (time (k + 1) 0) := by
      ext a
      change H (a, time k 1) = H (a, time (k + 1) 0)
      simp [time, Nat.cast_add]
    rw [← hnext]
    exact transport_slab Hk U (fun _ => isOpen_ball) (fun i => e i)
      (fun i a ha t => he i (show (a, time k t) ∈ ball (↑i, time k 0) δ by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨ha, htime k t⟩)) ρ hρ
  have hiter (k : ℕ) :
      Nonempty {m : Pull p (atTime H (time 0 0)) ≃ₜ Pull p (atTime H (time k 0)) //
        preservesBase p m} := by
    induction k with
    | zero => exact ⟨⟨Homeomorph.refl _, fun _ => rfl⟩⟩
    | succ k ih =>
      obtain ⟨a⟩ := ih
      obtain ⟨b⟩ := hstep k
      exact over_trans a b
  have hstart : time 0 0 = 0 := by simp [time]
  have hend : time (n + 1) 0 = 1 := by
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [time, Nat.cast_add, hpos]
  rw [← hstart, ← hend]
  exact hiter (n + 1)

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open OMA.S_mo_415279
open scoped Simplicial ContinuousMap

private def pullFst (p : C(X, Y)) (g : C(A, Y)) : C(Pull p g, A) :=
  ⟨fun q => q.val.1, continuous_fst.comp continuous_subtype_val⟩

private def constPull (p : C(X, Y)) (A : Type*) [TopologicalSpace A]
    (e : Trivialization F p) {y : Y} (hy : y ∈ e.baseSet) :
    Pull p (ContinuousMap.const A y) ≃ₜ A × F where
  toFun q := (q.val.1, (e q.val.2).2)
  invFun q := ⟨(q.1, e.toOpenPartialHomeomorph.symm (y, q.2)), e.proj_symm_apply' hy⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change e.toOpenPartialHomeomorph.symm (y, (e q.val.2).2) = q.val.2
      have hq : p q.val.2 = y := q.2
      calc
        _ = e.toOpenPartialHomeomorph.symm (p q.val.2, (e q.val.2).2) :=
          congrArg (fun a => e.toOpenPartialHomeomorph.symm (a, (e q.val.2).2)) hq.symm
        _ = _ := e.symm_apply_mk_proj (e.mem_source.mpr (hq.symm ▸ hy))
  right_inv q := by
    apply Prod.ext
    · rfl
    · change (e (e.toOpenPartialHomeomorph.symm (y, q.2))).2 = q.2
      rw [e.apply_symm_apply' hy]
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk <|
    (e.continuousOn_toFun.comp_continuous
      (continuous_snd.comp continuous_subtype_val)
      (fun q => e.mem_source.mpr ((show p q.val.2 = y from q.2).symm ▸ hy))).snd
  continuous_invFun := Continuous.subtype_mk
    (continuous_fst.prodMk (e.continuousOn_invFun.comp_continuous
      (continuous_const.prodMk continuous_snd) (fun _ => e.mem_target.mpr hy))) _

private def isoHomologyOfHomotopy {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₕ N) (n : ℕ) :
    (integralHomology.{u} n).obj (TopCat.of M) ≅ (integralHomology.{u} n).obj (TopCat.of N) where
  hom := (integralHomology.{u} n).map (TopCat.ofHom e.toFun)
  inv := (integralHomology.{u} n).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp, ← (integralHomology.{u} n).map_id (TopCat.of M)]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (g := 𝟙 (TopCat.of M))
      e.left_inv.some _ _
  inv_hom_id := by
    rw [← Functor.map_comp, ← (integralHomology.{u} n).map_id (TopCat.of N)]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (g := 𝟙 (TopCat.of N))
      e.right_inv.some _ _

private def projHomotopyEquiv (A F : Type u) [TopologicalSpace A] [TopologicalSpace F]
    [ContractibleSpace A] : (A × F) ≃ₕ F := by
  let a := (id_nullhomotopic A).choose
  have ha := (id_nullhomotopic A).choose_spec
  refine {
    toFun := ContinuousMap.snd
    invFun := (ContinuousMap.const F a).prodMk (ContinuousMap.id F)
    left_inv := ?_
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩
  }
  exact ⟨ha.some.symm.prodMap (ContinuousMap.Homotopy.refl _)⟩

private lemma augmentation_naturality {M N : TopCat.{u}} (f : M ⟶ N) :
    (integralHomology.{u} 0).map f ≫ N.singularHomology₀ε integralCoefficients.{u} =
      M.singularHomology₀ε integralCoefficients.{u} := by
  let S := TopCat.toSSet.obj M
  let T := TopCat.toSSet.obj N
  let R := integralCoefficients.{u}
  let g := TopCat.toSSet.map f
  let K := S.chainComplex R
  let L := T.chainComplex R
  change HomologicalComplex.homologyMap (SSet.chainComplexMap g R) 0 ≫ T.homology₀ε R =
    S.homology₀ε R
  rw [← cancel_epi (K.homologyπ 0), HomologicalComplex.homologyπ_naturality_assoc]
  rw [← cancel_epi K.cycles₀Iso.inv]
  apply SSet.chainComplex_hom_ext
  intro x
  have hlift : S.ιChainComplex x ≫ K.cycles₀Iso.inv =
      K.liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) := by
    rw [← cancel_mono (K.iCycles 0)]
    simp [K, Category.assoc]
  simp only [← Category.assoc, hlift]
  simp only [Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    SSet.ι_chainComplexMap_f]
  rw [SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε,
    SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]

private lemma projection_model {B X Y F : Type u} [MetricSpace B] [CompactSpace B]
    [ContractibleSpace B] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
    (p : C(X, Y)) (g : C(B, Y))
    (htriv : ∀ y, ∃ e : Trivialization F p, y ∈ e.baseSet)
    (h₀ : IsIso ((TopCat.of F).singularHomology₀ε integralCoefficients.{u}))
    (hpos : ∀ n : ℕ, IsZero ((integralHomology.{u} (n + 1)).obj (TopCat.of F))) :
    ∀ n, IsIso ((integralHomology.{u} n).map (TopCat.ofHom (pullFst p g))) := by
  obtain ⟨b, hb⟩ := id_nullhomotopic B
  let H : C(B × I, Y) := g.comp (hb.some.toContinuousMap.comp (Homeomorph.prodComm B I))
  have hstart : atTime H 0 = g := by ext a; exact congrArg g (hb.some.map_zero_left a)
  have hend : atTime H 1 = ContinuousMap.const B (g b) := by
    ext a
    exact congrArg g (hb.some.map_one_left a)
  obtain ⟨m⟩ := transport H htriv
  rw [hstart, hend] at m
  obtain ⟨e, he⟩ := htriv (g b)
  let E : Pull p g ≃ₜ B × F := m.1.trans (constPull p B e he)
  let eF : Pull p g ≃ₕ F := E.toHomotopyEquiv.trans (projHomotopyEquiv B F)
  let P : TopCat.{u} := TopCat.of (Pull p g)
  let D : TopCat.{u} := TopCat.of B
  let Q : TopCat.{u} := TopCat.of (ULift.{u} Unit)
  let eQ : B ≃ₕ ULift.{u} Unit :=
    (ContractibleSpace.hequiv_unit B).some.trans Homeomorph.ulift.symm.toHomotopyEquiv
  intro n
  cases n with
  | zero =>
    letI : IsIso ((TopCat.of F).singularHomology₀ε integralCoefficients.{u}) := h₀
    have hε : (integralHomology.{u} 0).map (TopCat.ofHom eF.toFun) ≫
        (TopCat.of F).singularHomology₀ε integralCoefficients.{u} =
        P.singularHomology₀ε integralCoefficients.{u} := augmentation_naturality _
    haveI : IsIso ((integralHomology.{u} 0).map (TopCat.ofHom eF.toFun)) :=
      (isoHomologyOfHomotopy eF 0).isIso_hom
    haveI : IsIso (P.singularHomology₀ε integralCoefficients.{u}) := by
      rw [← hε]
      exact IsIso.comp_isIso' (isoHomologyOfHomotopy eF 0).isIso_hom h₀
    haveI : IsIso (D.singularHomology₀ε integralCoefficients.{u}) := inferInstance
    let f := (integralHomology.{u} 0).map (TopCat.ofHom (pullFst p g))
    have hf : f ≫ D.singularHomology₀ε integralCoefficients.{u} = P.singularHomology₀ε integralCoefficients.{u} :=
      augmentation_naturality _
    haveI : IsIso (f ≫ D.singularHomology₀ε integralCoefficients.{u}) := by
      rw [hf]
      infer_instance
    exact IsIso.of_isIso_comp_right f (D.singularHomology₀ε integralCoefficients.{u})
  | succ n =>
    have hp := (hpos n).of_iso (isoHomologyOfHomotopy eF (n + 1))
    have hq : IsZero ((integralHomology.{u} (n + 1)).obj Q) :=
      isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ _ (Nat.succ_ne_zero _)
    have hd := hq.of_iso (isoHomologyOfHomotopy eQ (n + 1))
    exact ⟨⟨hd.to_ _, hp.eq_of_src _ _, hd.eq_of_src _ _⟩⟩

private lemma fiber_pathConnected (M : TopCat.{u})
    (h₀ : IsIso (M.singularHomology₀ε integralCoefficients.{max u v})) :
    PathConnectedSpace M := by
  classical
  let R := integralCoefficients.{max u v}
  let l : (∐ fun _ : ZerothHomotopy M => R) ⟶ R := Sigma.desc (fun _ => 𝟙 R)
  let i := M.singularHomology₀Iso R
  have hEq : i.hom ≫ l = M.singularHomology₀ε R :=
    TopCat.singularHomology₀Iso_sigma_desc_id M R
  haveI : IsIso (i.hom ≫ l) := hEq.symm ▸ h₀
  haveI : IsIso l := IsIso.of_isIso_comp_left i.hom l
  have hne : (𝟙 R) ≠ 0 := by
    intro h
    have h' := ConcreteCategory.congr_hom h (ULift.up (1 : ℤ))
    change ULift.up (1 : ℤ) = ULift.up 0 at h'
    exact one_ne_zero (congrArg ULift.down h')
  apply pathConnectedSpace_iff_zerothHomotopy.mpr
  constructor
  · by_contra h
    letI : IsEmpty (ZerothHomotopy M) := not_nonempty_iff.mp h
    have hz : l = 0 := by
      apply Limits.Sigma.hom_ext
      intro x
      exact isEmptyElim x
    apply hne
    calc
      𝟙 R = inv l ≫ l := (IsIso.inv_hom_id l).symm
      _ = 0 := by
        calc
          inv l ≫ l = inv l ≫ 0 := congrArg (fun k => inv l ≫ k) hz
          _ = 0 := comp_zero
  · constructor
    intro x y
    by_contra h
    let j : (∐ fun _ : ZerothHomotopy M => R) ⟶ R :=
      Sigma.desc (fun z => if z = x then 𝟙 R else 0)
    have he : Sigma.ι (fun _ : ZerothHomotopy M => R) x =
        Sigma.ι (fun _ : ZerothHomotopy M => R) y := by
      rw [← cancel_mono l]
      change Sigma.ι _ x ≫ Sigma.desc (fun _ => 𝟙 R) =
        Sigma.ι _ y ≫ Sigma.desc (fun _ => 𝟙 R)
      rw [Sigma.ι_desc, Sigma.ι_desc]
    have hj := congrArg (fun k => k ≫ j) he
    change Sigma.ι _ x ≫ Sigma.desc (fun z => if z = x then 𝟙 R else 0) =
      Sigma.ι _ y ≫ Sigma.desc (fun z => if z = x then 𝟙 R else 0) at hj
    rw [Sigma.ι_desc, Sigma.ι_desc, if_pos rfl, if_neg (Ne.symm h)] at hj
    exact hne hj

private lemma map_iso_of_factor {C D : Type*} [Category C] [Category D]
    (H : C ⥤ D) {U V W : C} (j : U ≅ V) (f : V ⟶ W) (p : U ⟶ W)
    (h : j.hom ≫ f = p) (hf : IsIso (H.map f)) : IsIso (H.map p) := by
  rw [← h, H.map_comp]
  exact IsIso.comp_isIso' (H.mapIso j).isIso_hom hf

private lemma pullback_projection {B X Y F : Type u}
    [MetricSpace B] [CompactSpace B] [ContractibleSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
    (p : C(X, Y)) (g : C(B, Y)) (htriv : ∀ y, ∃ e : Trivialization F p, y ∈ e.baseSet)
    (h₀ : IsIso ((TopCat.of F).singularHomology₀ε integralCoefficients.{u}))
    (hpos : ∀ n : ℕ, IsZero ((integralHomology.{u} (n + 1)).obj (TopCat.of F))) (n : ℕ) :
    IsIso ((integralHomology.{u} n).map (pullback.fst (TopCat.ofHom g) (TopCat.ofHom p))) := by
  let D : TopCat.{u} := TopCat.of B
  let s : D ⟶ TopCat.of Y := TopCat.ofHom g
  let Q := TopCat.of {q : B × X // g q.1 = p q.2}
  let e : Q ≃ₜ Pull p g := Homeomorph.setCongr (by ext; exact eq_comm)
  let j := TopCat.pullbackIsoProdSubtype s (TopCat.ofHom p)
  let i : Q ≅ TopCat.of (Pull p g) := TopCat.isoOfHomeo e
  let f : TopCat.of (Pull p g) ⟶ D := TopCat.ofHom (pullFst p g)
  have he : TopCat.pullbackFst s (TopCat.ofHom p) = i.hom ≫ f := rfl
  have hf : pullback.fst s (TopCat.ofHom p) = j.hom ≫ i.hom ≫ f :=
    (TopCat.pullbackIsoProdSubtype_hom_fst s (TopCat.ofHom p)).symm.trans
      (congrArg (fun k => j.hom ≫ k) he)
  have hlocal : IsIso ((integralHomology.{u} n).map f) :=
    projection_model p g htriv h₀ hpos n
  exact map_iso_of_factor (integralHomology.{u} n) (j ≪≫ i) f
    (pullback.fst s (TopCat.ofHom p)) ((Category.assoc j.hom i.hom f).trans hf.symm)
    hlocal

set_option maxHeartbeats 250000 in
private lemma simplex_projection {X Y F : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
    (p : C(X, Y)) (htriv : ∀ y, ∃ e : Trivialization F p, y ∈ e.baseSet)
    (h₀ : IsIso ((TopCat.of F).singularHomology₀ε integralCoefficients.{u}))
    (hpos : ∀ n : ℕ, IsZero ((integralHomology.{u} (n + 1)).obj (TopCat.of F)))
    (k : ℕ) (s : SimplexCategory.toTop.{u}.obj (.mk k) ⟶ TopCat.of Y) (n : ℕ) :
    IsIso ((integralHomology.{u} n).map (pullback.fst s (TopCat.ofHom p))) := by
  let D := SimplexCategory.toTop.{u}.obj (.mk k)
  let S := stdSimplex ℝ (Fin (k + 1))
  let B := ULift.{u} S
  let m : MetricSpace B := (Homeomorph.ulift : B ≃ₜ S).isEmbedding.comapMetricSpace ULift.down
  haveI : CompactSpace B := inferInstanceAs (CompactSpace (ULift S))
  haveI : ContractibleSpace S := (convex_stdSimplex ℝ _).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ (0 : Fin (k + 1))⟩
  haveI : ContractibleSpace B := (Homeomorph.ulift : B ≃ₜ S).toHomotopyEquiv.contractibleSpace
  exact @pullback_projection B X Y F m inferInstance inferInstance _ _ _ p s.hom htriv h₀ hpos n

end
end OMA.BundleHomology

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open OMA.S_mo_415279 OMA.BundleHomology OMA.BundleDescent

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_415279.main := by
  intro X Y F _ _ _ _ _ _ _ _ _ dx dy df _ _ _ _ _ _ f _ htriv h₀ hpos
  have ht : ∀ y, ∃ e : Bundle.Trivialization F f, y ∈ e.baseSet := by
    intro y
    obtain ⟨e, he, _, _⟩ := htriv y
    exact ⟨e, he⟩
  haveI : PathConnectedSpace (TopCat.of F) := fiber_pathConnected (TopCat.of F) h₀
  exact simplex_descent (TopCat.ofHom f) (simplex_projection f ht inferInstance hpos)
