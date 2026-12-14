import OMAStatements.S_mo_419215

namespace OMA.P_mo_419215

open OMA.S_mo_419215

private theorem functor_ext_rfl {C D : SmallCat} {F G : Functor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ (X Y : C.Obj) (f : C.Hom X Y),
      hobj ▸ F.map f = G.map f) : F = G := by
  cases F with
  | mk Fo Fm Fmi Fmc =>
    cases G with
    | mk Go Gm Gmi Gmc =>
      dsimp only at hobj hmap
      subst hobj
      have hm : @Fm = @Gm := funext fun X => funext fun Y => funext fun f => hmap X Y f
      subst hm
      rfl

private theorem natTrans_ext {C D : SmallCat} {F G : Functor C D}
    {α β : NatTrans F G}
    (h : ∀ X : C.Obj, α.app X = β.app X) : α = β := by
  cases α with
  | mk aa an =>
    cases β with
    | mk ba bn =>
      have ha : aa = ba := funext h
      subst ha
      rfl

private theorem sketchHom_ext {s t : Sketch} {F G : SketchHom s t}
    (h : F.functor = G.functor) : F = G := by
  cases F with
  | mk Ff Fc Fcc =>
    cases G with
    | mk Gf Gc Gcc =>
      dsimp only at h
      subst h
      rfl

private theorem cone_ext_same_obj {J C : SmallCat} {c1 c2 : Cone J C}
    (hobj : c1.diag.obj = c2.diag.obj)
    (hmap : ∀ (j k : J.Obj) (w : J.Hom j k), hobj ▸ c1.diag.map w = c2.diag.map w)
    (hapex : c1.apex = c2.apex)
    (hleg : ∀ j : J.Obj, hobj ▸ hapex ▸ c1.leg j = c2.leg j) : c1 = c2 := by
  cases c1 with
  | mk d1 a1 l1 cm1 =>
    cases c2 with
    | mk d2 a2 l2 cm2 =>
      cases d1 with
      | mk d1o d1m d1mi d1mc =>
        cases d2 with
        | mk d2o d2m d2mi d2mc =>
          dsimp only at hobj hmap hapex hleg
          subst hobj
          subst hapex
          have hm : @d1m = @d2m := funext fun j => funext fun k => funext fun w => hmap j k w
          subst hm
          have hl : l1 = l2 := funext hleg
          subst hl
          rfl

private theorem cocone_ext_same_obj {J C : SmallCat} {c1 c2 : Cocone J C}
    (hobj : c1.diag.obj = c2.diag.obj)
    (hmap : ∀ (j k : J.Obj) (w : J.Hom j k), hobj ▸ c1.diag.map w = c2.diag.map w)
    (hapex : c1.apex = c2.apex)
    (hleg : ∀ j : J.Obj, hobj ▸ hapex ▸ c1.leg j = c2.leg j) : c1 = c2 := by
  cases c1 with
  | mk d1 a1 l1 cm1 =>
    cases c2 with
    | mk d2 a2 l2 cm2 =>
      cases d1 with
      | mk d1o d1m d1mi d1mc =>
        cases d2 with
        | mk d2o d2m d2mi d2mc =>
          dsimp only at hobj hmap hapex hleg
          subst hobj
          subst hapex
          have hm : @d1m = @d2m := funext fun j => funext fun k => funext fun w => hmap j k w
          subst hm
          have hl : l1 = l2 := funext hleg
          subst hl
          rfl

private theorem natTrans_cast_app {s t u : Sketch}
    {H1 H2 : s.cat.Obj → SketchHom t u} (hH : H1 = H2)
    {a1 a2 : s.cat.Obj} (α : NatTrans (H1 a1).functor (H1 a2).functor)
    (b : t.cat.Obj)
    (h1 : (H1 a1).functor.obj b = (H2 a1).functor.obj b)
    (h2 : (H1 a2).functor.obj b = (H2 a2).functor.obj b) :
    (hH ▸ α : NatTrans (H2 a1).functor (H2 a2).functor).app b = h1 ▸ h2 ▸ α.app b := by
  subst hH
  rfl

private def sketchUncurryFunctor (s t u : Sketch) (G : SketchHom s (homSketch t u)) :
    Functor (tensorSketch s t).cat u.cat where
  obj p := (G.functor.obj p.1).functor.obj p.2
  map {p q} f :=
    u.cat.comp ((G.functor.obj p.1).functor.map f.2) ((G.functor.map f.1).app q.2)
  map_id p := by
    dsimp only [tensorSketch, prodCat]
    rw [(G.functor.obj p.1).functor.map_id, u.cat.id_comp, G.functor.map_id]
    rfl
  map_comp {p q r} f g := by
    dsimp only [tensorSketch, prodCat]
    rw [(G.functor.obj p.1).functor.map_comp, G.functor.map_comp]
    dsimp only [homSketch, homSketchCat, natTransComp]
    rw [u.cat.comp_assoc, u.cat.comp_assoc]
    congr 1
    rw [← u.cat.comp_assoc, (G.functor.map f.1).naturality g.2, u.cat.comp_assoc]

private def sketchUncurry (s t u : Sketch) (G : SketchHom s (homSketch t u)) :
    SketchHom (tensorSketch s t) u where
  functor := sketchUncurryFunctor s t u G
  pres_cones {J} c hc := by
    rcases hc with ⟨a, c', hc', rfl⟩ | ⟨b, c', hc', rfl⟩
    · have heq : mapCone (sketchUncurryFunctor s t u G)
            (mapCone (leftSlice s.cat t.cat a) c') =
          mapCone (G.functor.obj a).functor c' :=
        cone_ext_same_obj rfl
          (fun j k w => by
            dsimp only [mapCone, functorComp, leftSlice, sketchUncurryFunctor]
            rw [G.functor.map_id]
            exact u.cat.comp_id _)
          rfl
          (fun j => by
            dsimp only [mapCone, functorComp, leftSlice, sketchUncurryFunctor]
            rw [G.functor.map_id]
            exact u.cat.comp_id _)
      exact heq.symm ▸ (G.functor.obj a).pres_cones c' hc'
    · have heq : mapCone (sketchUncurryFunctor s t u G)
            (mapCone (rightSlice s.cat t.cat b) c') =
          mapCone (evalFunctor t u b) (mapCone G.functor c') :=
        cone_ext_same_obj rfl
          (fun j k w => by
            dsimp only [mapCone, functorComp, rightSlice, sketchUncurryFunctor, evalFunctor]
            rw [(G.functor.obj (c'.diag.obj j)).functor.map_id, u.cat.id_comp])
          rfl
          (fun j => by
            dsimp only [mapCone, functorComp, rightSlice, sketchUncurryFunctor, evalFunctor]
            rw [(G.functor.obj c'.apex).functor.map_id, u.cat.id_comp])
      exact heq.symm ▸ G.pres_cones c' hc' b
  pres_cocones {J} c hc := by
    rcases hc with ⟨a, c', hc', rfl⟩ | ⟨b, c', hc', rfl⟩
    · have heq : mapCocone (sketchUncurryFunctor s t u G)
            (mapCocone (leftSlice s.cat t.cat a) c') =
          mapCocone (G.functor.obj a).functor c' :=
        cocone_ext_same_obj rfl
          (fun j k w => by
            dsimp only [mapCocone, functorComp, leftSlice, sketchUncurryFunctor]
            rw [G.functor.map_id]
            exact u.cat.comp_id _)
          rfl
          (fun j => by
            dsimp only [mapCocone, functorComp, leftSlice, sketchUncurryFunctor]
            rw [G.functor.map_id]
            exact u.cat.comp_id _)
      exact heq.symm ▸ (G.functor.obj a).pres_cocones c' hc'
    · have heq : mapCocone (sketchUncurryFunctor s t u G)
            (mapCocone (rightSlice s.cat t.cat b) c') =
          mapCocone (evalFunctor t u b) (mapCocone G.functor c') :=
        cocone_ext_same_obj rfl
          (fun j k w => by
            dsimp only [mapCocone, functorComp, rightSlice, sketchUncurryFunctor, evalFunctor]
            rw [(G.functor.obj (c'.diag.obj j)).functor.map_id, u.cat.id_comp])
          rfl
          (fun j => by
            dsimp only [mapCocone, functorComp, rightSlice, sketchUncurryFunctor, evalFunctor]
            rw [(G.functor.obj (c'.diag.obj j)).functor.map_id, u.cat.id_comp])
      exact heq.symm ▸ G.pres_cocones c' hc' b

private theorem part1 (s t u : Sketch) : Function.Bijective (sketchCurry s t u) := by
  have hleft : ∀ F : SketchHom (tensorSketch s t) u,
      sketchUncurry s t u (sketchCurry s t u F) = F := by
    intro F
    apply sketchHom_ext
    exact functor_ext_rfl rfl fun p q f => by
      dsimp only [sketchUncurry, sketchUncurryFunctor, sketchCurry, functorComp, leftSlice]
      have hmc := F.functor.map_comp
        ((s.cat.id p.1, f.2) : (tensorSketch s t).cat.Hom (p.1, p.2) (p.1, q.2))
        ((f.1, t.cat.id q.2) : (tensorSketch s t).cat.Hom (p.1, q.2) (q.1, q.2))
      rw [← hmc]
      congr 1
      exact Prod.ext (s.cat.id_comp f.1) (t.cat.comp_id f.2)
  have hright : ∀ G : SketchHom s (homSketch t u),
      sketchCurry s t u (sketchUncurry s t u G) = G := by
    intro G
    apply sketchHom_ext
    have hobj : (sketchCurry s t u (sketchUncurry s t u G)).functor.obj = G.functor.obj := by
      funext a
      apply sketchHom_ext
      exact functor_ext_rfl rfl fun b1 b2 g => by
        dsimp only [sketchCurry, sketchUncurry, sketchUncurryFunctor, functorComp, leftSlice]
        rw [G.functor.map_id]
        exact u.cat.comp_id _
    refine functor_ext_rfl hobj fun a1 a2 f => ?_
    apply natTrans_ext
    intro b
    have hcast := natTrans_cast_app hobj
      ((sketchCurry s t u (sketchUncurry s t u G)).functor.map f) b rfl rfl
    refine hcast.trans ?_
    dsimp only [sketchCurry, sketchUncurry, sketchUncurryFunctor, leftSlice]
    rw [(G.functor.obj a1).functor.map_id, u.cat.id_comp]
  constructor
  · intro F1 F2 h
    rw [← hleft F1, ← hleft F2, h]
  · intro G
    exact ⟨sketchUncurry s t u G, hright G⟩

private theorem part2 (s t : Sketch) :
    sketchComp (tensorSymm s t) (tensorSymm t s) = sketchId (tensorSketch s t) ∧
    sketchComp (tensorUnitRight s) (tensorUnitRightInv s) = sketchId (tensorSketch s unitSketch) ∧
    sketchComp (tensorUnitRightInv s) (tensorUnitRight s) = sketchId s := by
  refine ⟨?_, ?_, ?_⟩
  · apply sketchHom_ext
    exact functor_ext_rfl rfl fun _ _ _ => rfl
  · apply sketchHom_ext
    have hobj : (sketchComp (tensorUnitRight s) (tensorUnitRightInv s)).functor.obj =
        (sketchId (tensorSketch s unitSketch)).functor.obj := by
      funext p
      cases p with
      | mk a u => cases u; rfl
    exact functor_ext_rfl hobj fun p q f => by
      cases p with
      | mk a1 u1 =>
        cases q with
        | mk a2 u2 =>
          cases u1; cases u2
          cases f with
          | mk fa fu =>
            cases fu
            have hobj_rfl : hobj = rfl := rfl
            rw [hobj_rfl]
            rfl
  · apply sketchHom_ext
    exact functor_ext_rfl rfl fun _ _ _ => rfl

private theorem part3 (s t : Sketch) (G : SketchHom s t) (F : TypeFunctor t.cat)
    (hF : IsModel t F) : IsModel s (pullbackTypeFunctor G.functor F) := by
  constructor
  · intro J c hc
    exact hF.1 J (mapCone G.functor c) (G.pres_cones c hc)
  · intro J c hc
    exact hF.2 J (mapCocone G.functor c) (G.pres_cocones c hc)

private theorem part4 (s t : Sketch) (F : TypeFunctor (prodCat s.cat t.cat)) :
    IsModel (tensorSketch s t) F ↔
      (∀ a : s.cat.Obj, IsModel t (pullbackTypeFunctor (leftSlice s.cat t.cat a) F)) ∧
      (∀ b : t.cat.Obj, IsModel s (pullbackTypeFunctor (rightSlice s.cat t.cat b) F)) := by
  constructor
  · intro hF
    constructor
    · intro a
      let L : SketchHom t (tensorSketch s t) :=
        { functor := leftSlice s.cat t.cat a
          pres_cones := fun c hc => Or.inl ⟨a, c, hc, rfl⟩
          pres_cocones := fun c hc => Or.inl ⟨a, c, hc, rfl⟩ }
      exact part3 t (tensorSketch s t) L F hF
    · intro b
      let R : SketchHom s (tensorSketch s t) :=
        { functor := rightSlice s.cat t.cat b
          pres_cones := fun c hc => Or.inr ⟨b, c, hc, rfl⟩
          pres_cocones := fun c hc => Or.inr ⟨b, c, hc, rfl⟩ }
      exact part3 s (tensorSketch s t) R F hF
  · rintro ⟨hL, hR⟩
    constructor
    · intro J c hc
      rcases hc with ⟨a, c', hc', rfl⟩ | ⟨b, c', hc', rfl⟩
      · exact (hL a).1 J c' hc'
      · exact (hR b).1 J c' hc'
    · intro J c hc
      rcases hc with ⟨a, c', hc', rfl⟩ | ⟨b, c', hc', rfl⟩
      · exact (hL a).2 J c' hc'
      · exact (hR b).2 J c' hc'

private theorem part5 :
    IsModel prodCoprodSketch stdModel ∧
    PreservesLimits prodCoprodSketch badColimModel ∧
    ¬ IsModel prodCoprodSketch badColimModel ∧
    PreservesColimits prodCoprodSketch badLimModel ∧
    ¬ IsModel prodCoprodSketch badLimModel := by
  have hstd_lim : PreservesLimits prodCoprodSketch stdModel := by
    intro J c hc
    rcases hc with ⟨hJ, hc⟩
    subst hJ; subst hc
    intro W p _
    refine ⟨fun w => (p false w, p true w), ?_, ?_⟩
    · intro j w
      cases j <;> rfl
    · intro h' hh'
      funext w
      exact Prod.ext (hh' false w) (hh' true w)
  have hstd_colim : PreservesColimits prodCoprodSketch stdModel := by
    intro J c hc
    rcases hc with ⟨hJ, hc⟩
    subst hJ; subst hc
    intro W q _
    refine ⟨fun x => match x with | Sum.inl a => q false a | Sum.inr b => q true b, ?_, ?_⟩
    · intro j x
      cases j <;> rfl
    · intro h' hh'
      funext x
      cases x with
      | inl a => exact hh' false a
      | inr b => exact hh' true b
  have hbadColim_lim : PreservesLimits prodCoprodSketch badColimModel := by
    intro J c hc
    rcases hc with ⟨hJ, hc⟩
    subst hJ; subst hc
    intro W p _
    refine ⟨fun w => (p false w, p true w), ?_, ?_⟩
    · intro j w
      cases j <;> rfl
    · intro h' hh'
      funext w
      exact Prod.ext (hh' false w) (hh' true w)
  have hbadColim_not : ¬ IsModel prodCoprodSketch badColimModel := by
    intro hM
    have hcol := hM.2 pairIndexCat pcsCoprodCocone ⟨rfl, rfl⟩
    let q : ∀ j : pairIndexCat.Obj, badColimModel.obj (pcsCoprodCocone.diag.obj j) → Bool :=
      fun j _ => j
    have hcomm : ∀ {j k : pairIndexCat.Obj} (u : pairIndexCat.Hom j k)
        (x : badColimModel.obj (pcsCoprodCocone.diag.obj j)),
        q k (badColimModel.map (pcsCoprodCocone.diag.map u) x) = q j x := by
      intro j k u x
      cases u with
      | up hjk => subst hjk; rfl
    rcases hcol Bool q hcomm with ⟨h, hh, _⟩
    have hf : h () = false := hh false false
    have ht : h () = true := hh true Nat.zero
    exact Bool.noConfusion (hf.symm.trans ht)
  have hbadLim_colim : PreservesColimits prodCoprodSketch badLimModel := by
    intro J c hc
    rcases hc with ⟨hJ, hc⟩
    subst hJ; subst hc
    intro W q _
    refine ⟨fun x => match x with | Sum.inl a => q false a | Sum.inr b => q true b, ?_, ?_⟩
    · intro j x
      cases j <;> rfl
    · intro h' hh'
      funext x
      cases x with
      | inl a => exact hh' false a
      | inr b => exact hh' true b
  have hbadLim_not : ¬ IsModel prodCoprodSketch badLimModel := by
    intro hM
    have hlim := hM.1 pairIndexCat pcsProdCone ⟨rfl, rfl⟩
    let p : ∀ j : pairIndexCat.Obj, Unit → badLimModel.obj (pcsProdCone.diag.obj j) :=
      fun j _ =>
        match j with
        | false => true
        | true => Nat.zero
    have hcomm : ∀ {j k : pairIndexCat.Obj} (u : pairIndexCat.Hom j k) (w : Unit),
        badLimModel.map (pcsProdCone.diag.map u) (p j w) = p k w := by
      intro j k u w
      cases u with
      | up hjk =>
        subst hjk
        cases j <;> rfl
    rcases hlim Unit p hcomm with ⟨h, hh, _⟩
    have hcontra : false = true := hh false ()
    exact Bool.noConfusion hcontra
  exact ⟨⟨hstd_lim, hstd_colim⟩, hbadColim_lim, hbadColim_not, hbadLim_colim, hbadLim_not⟩

end OMA.P_mo_419215

theorem OMA.solution : type_of% @OMA.S_mo_419215.main :=
  ⟨OMA.P_mo_419215.part1,
   OMA.P_mo_419215.part2,
   OMA.P_mo_419215.part3,
   OMA.P_mo_419215.part4,
   OMA.P_mo_419215.part5⟩
