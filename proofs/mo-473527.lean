import OMAStatements.S_mo_473527

namespace OMA.P_mo_473527

open OMA.S_mo_473527

/-! ## Helper Lemmas for `SmallCat.castHom` -/

private lemma castHom_rfl (C : SmallCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.castHom rfl rfl f = f := rfl

private lemma castHom_castHom (C : SmallCat) {X Y X' Y' X'' Y'' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hX' : X' = X'') (hY' : Y' = Y'') (f : C.Hom X Y) :
    C.castHom hX' hY' (C.castHom hX hY f) = C.castHom (hX.trans hX') (hY.trans hY') f := by
  cases hX; cases hY; cases hX'; cases hY'; rfl

private lemma comp_castHom_middle (C : SmallCat) {X Y Z X' Y' Z' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.castHom rfl hZ g) (C.castHom hX rfl f) =
      C.comp (C.castHom hY hZ g) (C.castHom hX hY f) := by
  cases hX; cases hY; cases hZ; rfl

private lemma castHom_comp (C : SmallCat) {X Y Z X' Y' Z' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.castHom hX hZ (C.comp g f) = C.comp (C.castHom hY hZ g) (C.castHom hX hY f) := by
  cases hX; cases hY; cases hZ; rfl

private lemma castHom_id (C : SmallCat) {X X' : C.Obj} (hX : X = X') :
    C.castHom hX hX (C.id X) = C.id X' := by
  cases hX; rfl

private lemma map_castHom {C D : SmallCat} (F : SmallFunctor C D) {X Y X' Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) :
    F.map (C.castHom hX hY f) = D.castHom (congrArg F.obj hX) (congrArg F.obj hY) (F.map f) := by
  cases hX; cases hY; rfl

private lemma comp_castHom_id_right (C : SmallCat) {X Y Z : C.Obj}
    (h : X = Y) (f : C.Hom Y Z) :
    C.comp f (C.castHom rfl h (C.id X)) = C.castHom h.symm rfl f := by
  cases h; exact C.comp_id f

private lemma comp_castHom_id_right_symm (C : SmallCat) {X Y Z : C.Obj}
    (h : Y = X) (f : C.Hom Y Z) :
    C.comp f (C.castHom h rfl (C.id Y)) = C.castHom h rfl f := by
  cases h; exact C.comp_id f

private lemma comp_castHom_id_left (C : SmallCat) {X Y Z : C.Obj}
    (h : Y = Z) (f : C.Hom X Y) :
    C.comp (C.castHom rfl h (C.id Y)) f = C.castHom rfl h f := by
  cases h; exact C.id_comp f

private lemma comp_castHom_id_left_symm (C : SmallCat) {X Y Z : C.Obj}
    (h : Z = Y) (f : C.Hom X Y) :
    C.comp (C.castHom h rfl (C.id Z)) f = C.castHom rfl h.symm f := by
  cases h; exact C.id_comp f

private lemma castHom_eq_iff (C : SmallCat) {X Y X' Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) (g : C.Hom X' Y') :
    C.castHom hX hY f = g ↔ f = C.castHom hX.symm hY.symm g := by
  cases hX; cases hY; rfl

private lemma strictMod_ext {K : StrictTwoCat} {F G : TwoPresheaf K}
    {α β : StrictNatTrans F G} {m₁ m₂ : StrictMod α β}
    (h : ∀ A x, m₁.comp A x = m₂.comp A x) : m₁ = m₂ := by
  cases m₁; cases m₂
  simp only [StrictMod.mk.injEq]
  funext A x
  exact h A x

private lemma laxMod_ext {K : StrictTwoCat} {F G : TwoPresheaf K}
    {α β : LaxNatTrans F G} {m₁ m₂ : LaxMod α β}
    (h : ∀ A x, m₁.comp A x = m₂.comp A x) : m₁ = m₂ := by
  cases m₁; cases m₂
  simp only [LaxMod.mk.injEq]
  funext A x
  exact h A x

private lemma colaxMod_ext {K : StrictTwoCat} {F G : TwoPresheaf K}
    {α β : ColaxNatTrans F G} {m₁ m₂ : ColaxMod α β}
    (h : ∀ A x, m₁.comp A x = m₂.comp A x) : m₁ = m₂ := by
  cases m₁; cases m₂
  simp only [ColaxMod.mk.injEq]
  funext A x
  exact h A x

/-! ## Part (1): Strict 2-Yoneda Isomorphism -/

def strictYonedaEquiv (K : StrictTwoCat) (X : K.Obj) (F : TwoPresheaf K)
    (x y : (F.obj X).Obj) :
    StrictMod (yonStrict X F x) (yonStrict X F y) ≃ (F.obj X).Hom x y where
  toFun m :=
    (F.obj X).castHom (F.map1_id_obj X x) (F.map1_id_obj X y) (m.comp X (K.id1 X))
  invFun u := {
    comp := fun A f => (F.map1 f).map u
    nat := fun A {f g} θ => (F.map2_nat θ u).symm
    mod_coh := fun {A B} f g => by
      have h := F.map1_comp_map g f u
      exact ((castHom_eq_iff (F.obj A) (F.map1_comp_obj g f x) (F.map1_comp_obj g f y) _ _).mp h).symm
  }
  left_inv m := by
    apply strictMod_ext
    intro A f
    dsimp only [yonStrict]
    have hmap := map_castHom (F.map1 f) (F.map1_id_obj X x) (F.map1_id_obj X y) (m.comp X (K.id1 X))
    rw [hmap]
    have hcoh := m.mod_coh f (K.id1 X)
    dsimp only [yonStrict, yonedaObj] at hcoh
    have haux : ∀ {g : (K.HomCat A X).Obj} (hg : g = f)
        {a b : (F.obj A).Obj}
        (ha₁ : a = (F.map1 g).obj x) (hb₁ : b = (F.map1 g).obj y)
        (ha₂ : a = (F.map1 f).obj x) (hb₂ : b = (F.map1 f).obj y)
        (v : (F.obj A).Hom a b),
        (F.obj A).castHom ha₁ hb₁ v = m.comp A g →
        (F.obj A).castHom ha₂ hb₂ v = m.comp A f := by
      intro g hg a b ha₁ hb₁ ha₂ hb₂ v heq
      cases hg; cases ha₁; cases hb₁; exact heq
    exact haux (K.id1_comp1 f) _ _ _ _ _ hcoh
  right_inv u := F.map1_id_map X u

/-! ## Part (3): Lax Yoneda Adjunction (lali: `yonLax ⊣ ev_X`) -/

def laxYonedaEquiv (K : StrictTwoCat) (X : K.Obj) (F : TwoPresheaf K)
    (x : (F.obj X).Obj) (α : LaxNatTrans (yonedaObj K X) F) :
    LaxMod (yonLax X F x) α ≃ (F.obj X).Hom x ((α.comp X).obj (K.id1 X)) where
  toFun m :=
    (F.obj X).castHom (F.map1_id_obj X x) rfl (m.comp X (K.id1 X))
  invFun u := {
    comp := fun A f =>
      (F.obj A).comp
        ((F.obj A).castHom rfl (congrArg (α.comp A).obj (K.id1_comp1 f)) (α.nat f (K.id1 X)))
        ((F.map1 f).map u)
    nat := fun A {f g} θ => by
      dsimp only [yonLax, strictToLax, yonStrict]
      rw [(F.obj A).assoc, ← F.map2_nat θ u, ← (F.obj A).assoc, ← (F.obj A).assoc]
      congr 1
      have h1 := α.nat_map2 θ (K.id1 X)
      have h2 := K.whiskerLeft_id1 θ
      have haux : ∀ {f' g' : (K.HomCat A X).Obj}
          (hf : f' = f) (hg : g' = g)
          (ψ : (K.HomCat A X).Hom f' g')
          (n₁ : (F.obj A).Hom ((F.map1 f).obj ((α.comp X).obj (K.id1 X))) ((α.comp A).obj f'))
          (n₂ : (F.obj A).Hom ((F.map1 g).obj ((α.comp X).obj (K.id1 X))) ((α.comp A).obj g')),
          (K.HomCat A X).castHom hf hg ψ = θ →
          (F.obj A).comp ((α.comp A).map ψ) n₁ =
            (F.obj A).comp n₂ (F.map2 θ ((α.comp X).obj (K.id1 X))) →
          (F.obj A).comp ((F.obj A).castHom rfl (congrArg (α.comp A).obj hg) n₂)
            (F.map2 θ ((α.comp X).obj (K.id1 X))) =
          (F.obj A).comp ((α.comp A).map θ)
            ((F.obj A).castHom rfl (congrArg (α.comp A).obj hf) n₁) := by
        intro f' g' hf hg ψ n₁ n₂ hψ heq
        cases hf; cases hg; cases hψ
        exact heq.symm
      exact haux (K.id1_comp1 f) (K.id1_comp1 g) _ _ _ h2 h1
    mod_coh := fun {A B} f g => by
      dsimp only [yonLax, strictToLax, yonStrict]
      rw [(F.obj A).assoc, comp_castHom_id_right (F.obj A) (F.map1_comp_obj g f x).symm]
      rw [(F.map1 f).map_comp, ← (F.obj A).assoc]
      rw [comp_castHom_middle (F.obj A) (F.map1_comp_obj g f x) (F.map1_comp_obj g f ((α.comp X).obj (K.id1 X))) (congrArg (α.comp A).obj (K.id1_comp1 (K.comp1 g f)))]
      rw [F.map1_comp_map g f u]
      congr 1
      have hnc := α.nat_comp g f (K.id1 X)
      have haux : ∀ {g' : (K.HomCat B X).Obj} (hg : g' = g)
          {w : (K.HomCat A X).Obj} (hw : w = K.comp1 g' f)
          {a : (F.obj A).Obj} (hab : a = (F.map1 f).obj ((F.map1 g).obj ((α.comp X).obj (K.id1 X))))
          (n_gf : (F.obj A).Hom a ((α.comp A).obj w))
          (n_g : (F.obj B).Hom ((F.map1 g).obj ((α.comp X).obj (K.id1 X))) ((α.comp B).obj g')),
          (F.obj A).castHom hab (congrArg (α.comp A).obj hw) n_gf =
            (F.obj A).comp (α.nat f g') ((F.map1 f).map n_g) →
          (F.obj A).castHom hab (congrArg (α.comp A).obj (hw.trans (congrArg (fun k => K.comp1 k f) hg))) n_gf =
            (F.obj A).comp (α.nat f g)
              ((F.map1 f).map ((F.obj B).castHom rfl (congrArg (α.comp B).obj hg) n_g)) := by
        intro g' hg w hw a hab n_gf n_g heq
        cases hg; cases hw; cases hab
        exact heq
      exact haux (K.id1_comp1 g) (K.comp1_assoc (K.id1 X) g f).symm
        (F.map1_comp_obj g f ((α.comp X).obj (K.id1 X)))
        (α.nat (K.comp1 g f) (K.id1 X)) (α.nat g (K.id1 X)) hnc
  }
  left_inv m := by
    apply laxMod_ext
    intro A f
    dsimp only [yonLax, strictToLax, yonStrict]
    have hmap := map_castHom (F.map1 f) (F.map1_id_obj X x) rfl (m.comp X (K.id1 X))
    rw [hmap]
    have hcoh := m.mod_coh f (K.id1 X)
    dsimp only [yonLax, strictToLax, yonStrict, yonedaObj] at hcoh
    rw [comp_castHom_id_right (F.obj A) (F.map1_comp_obj (K.id1 X) f x).symm] at hcoh
    have haux : ∀ {g : (K.HomCat A X).Obj} (hg : g = f)
        {b : (F.obj A).Obj}
        (hb₁ : (F.map1 g).obj x = b) (hb₂ : b = (F.map1 f).obj x)
        (n : (F.obj A).Hom ((F.map1 f).obj ((α.comp X).obj (K.id1 X))) ((α.comp A).obj g))
        (v : (F.obj A).Hom b ((F.map1 f).obj ((α.comp X).obj (K.id1 X)))),
        (F.obj A).castHom hb₁ rfl (m.comp A g) = (F.obj A).comp n v →
        (F.obj A).comp ((F.obj A).castHom rfl (congrArg (α.comp A).obj hg) n)
          ((F.obj A).castHom hb₂ rfl v) = m.comp A f := by
      intro g hg b hb₁ hb₂ n v heq
      cases hg; cases hb₁; exact heq.symm
    exact haux (K.id1_comp1 f) (F.map1_comp_obj (K.id1 X) f x)
      (congrArg (F.map1 f).obj (F.map1_id_obj X x))
      (α.nat f (K.id1 X)) ((F.map1 f).map (m.comp X (K.id1 X))) hcoh
  right_inv u := by
    have hid := α.nat_id X (K.id1 X)
    have hmap := F.map1_id_map X u
    have haux : ∀ {a c d : (F.obj X).Obj}
        (ha : a = x) (hc : c = (α.comp X).obj (K.id1 X)) (hd : d = (α.comp X).obj (K.id1 X))
        (n : (F.obj X).Hom c d) (v : (F.obj X).Hom a c),
        (F.obj X).castHom hc hd n = (F.obj X).id ((α.comp X).obj (K.id1 X)) →
        (F.obj X).castHom ha hc v = u →
        (F.obj X).castHom ha rfl ((F.obj X).comp ((F.obj X).castHom rfl hd n) v) = u := by
      intro a c d ha hc hd n v hn hv
      cases ha; cases hc; cases hd
      dsimp only [SmallCat.castHom] at hn hv ⊢
      rw [hn, (F.obj X).id_comp, hv]
    exact haux (F.map1_id_obj X x)
      (F.map1_id_obj X ((α.comp X).obj (K.id1 X)))
      (congrArg (α.comp X).obj (K.id1_comp1 (K.id1 X)))
      (α.nat (K.id1 X) (K.id1 X)) ((F.map1 (K.id1 X)).map u) hid hmap

/-! ## Part (2): Pseudo 2-Yoneda Equivalence -/

private def pseudoModIsoOfPointwiseIso {K : StrictTwoCat} {F G : TwoPresheaf K}
    {α β : PseudoNatTrans F G}
    (toMod : LaxMod α.toLaxNatTrans β.toLaxNatTrans)
    (invComp : (A : K.Obj) → (x : (F.obj A).Obj) →
      (G.obj A).Hom ((β.comp A).obj x) ((α.comp A).obj x))
    (hleft : ∀ A x, (G.obj A).comp (invComp A x) (toMod.comp A x) = (G.obj A).id ((α.comp A).obj x))
    (hright : ∀ A x, (G.obj A).comp (toMod.comp A x) (invComp A x) = (G.obj A).id ((β.comp A).obj x)) :
    PseudoModIso α β where
  toMod := toMod
  invMod := {
    comp := invComp
    nat := fun A {x y} u => by
      calc (G.obj A).comp (invComp A y) ((β.comp A).map u)
          = (G.obj A).comp ((G.obj A).comp (invComp A y) ((β.comp A).map u))
              ((G.obj A).id ((β.comp A).obj x)) := ((G.obj A).comp_id _).symm
        _ = (G.obj A).comp ((G.obj A).comp (invComp A y) ((β.comp A).map u))
              ((G.obj A).comp (toMod.comp A x) (invComp A x)) := by rw [hright A x]
        _ = (G.obj A).comp (invComp A y)
              ((G.obj A).comp ((G.obj A).comp ((β.comp A).map u) (toMod.comp A x)) (invComp A x)) := by
              rw [(G.obj A).assoc, (G.obj A).assoc]
        _ = (G.obj A).comp (invComp A y)
              ((G.obj A).comp ((G.obj A).comp (toMod.comp A y) ((α.comp A).map u)) (invComp A x)) := by
              rw [toMod.nat A u]
        _ = (G.obj A).comp ((G.obj A).comp (invComp A y) (toMod.comp A y))
              ((G.obj A).comp ((α.comp A).map u) (invComp A x)) := by
              rw [← (G.obj A).assoc, ← (G.obj A).assoc, (G.obj A).assoc]
        _ = (G.obj A).comp ((G.obj A).id ((α.comp A).obj y))
              ((G.obj A).comp ((α.comp A).map u) (invComp A x)) := by rw [hleft A y]
        _ = (G.obj A).comp ((α.comp A).map u) (invComp A x) := (G.obj A).id_comp _
    mod_coh := fun {A B} f x => by
      calc (G.obj A).comp (invComp A ((F.map1 f).obj x)) (β.nat f x)
          = (G.obj A).comp ((G.obj A).comp (invComp A ((F.map1 f).obj x)) (β.nat f x))
              ((G.obj A).id ((G.map1 f).obj ((β.comp B).obj x))) := ((G.obj A).comp_id _).symm
        _ = (G.obj A).comp ((G.obj A).comp (invComp A ((F.map1 f).obj x)) (β.nat f x))
              ((G.map1 f).map ((G.obj B).id ((β.comp B).obj x))) := by rw [(G.map1 f).map_id]
        _ = (G.obj A).comp ((G.obj A).comp (invComp A ((F.map1 f).obj x)) (β.nat f x))
              ((G.map1 f).map ((G.obj B).comp (toMod.comp B x) (invComp B x))) := by rw [hright B x]
        _ = (G.obj A).comp ((G.obj A).comp (invComp A ((F.map1 f).obj x)) (β.nat f x))
              ((G.obj A).comp ((G.map1 f).map (toMod.comp B x)) ((G.map1 f).map (invComp B x))) := by
              rw [(G.map1 f).map_comp]
        _ = (G.obj A).comp (invComp A ((F.map1 f).obj x))
              ((G.obj A).comp ((G.obj A).comp (β.nat f x) ((G.map1 f).map (toMod.comp B x)))
                ((G.map1 f).map (invComp B x))) := by
              rw [(G.obj A).assoc, (G.obj A).assoc]
        _ = (G.obj A).comp (invComp A ((F.map1 f).obj x))
              ((G.obj A).comp ((G.obj A).comp (toMod.comp A ((F.map1 f).obj x)) (α.nat f x))
                ((G.map1 f).map (invComp B x))) := by
              rw [toMod.mod_coh f x]
        _ = (G.obj A).comp ((G.obj A).comp (invComp A ((F.map1 f).obj x)) (toMod.comp A ((F.map1 f).obj x)))
              ((G.obj A).comp (α.nat f x) ((G.map1 f).map (invComp B x))) := by
              rw [← (G.obj A).assoc, ← (G.obj A).assoc, (G.obj A).assoc]
        _ = (G.obj A).comp ((G.obj A).id ((α.comp A).obj ((F.map1 f).obj x)))
              ((G.obj A).comp (α.nat f x) ((G.map1 f).map (invComp B x))) := by rw [hleft A _]
        _ = (G.obj A).comp (α.nat f x) ((G.map1 f).map (invComp B x)) := (G.obj A).id_comp _
  }
  left_inv := hleft
  right_inv := hright

def pseudoYonedaIso (K : StrictTwoCat) (X : K.Obj) (F : TwoPresheaf K)
    (α : PseudoNatTrans (yonedaObj K X) F) :
    PseudoModIso (yonPseudo X F ((α.comp X).obj (K.id1 X))) α := by
  let t : LaxMod (yonLax X F ((α.comp X).obj (K.id1 X))) α.toLaxNatTrans :=
    (laxYonedaEquiv K X F ((α.comp X).obj (K.id1 X)) α.toLaxNatTrans).symm
      ((F.obj X).id ((α.comp X).obj (K.id1 X)))
  have ht_comp : ∀ A f,
      t.comp A f =
        (F.obj A).castHom rfl (congrArg (α.comp A).obj (K.id1_comp1 f)) (α.nat f (K.id1 X)) := by
    intro A f
    change (F.obj A).comp
        ((F.obj A).castHom rfl (congrArg (α.comp A).obj (K.id1_comp1 f)) (α.nat f (K.id1 X)))
        ((F.map1 f).map ((F.obj X).id ((α.comp X).obj (K.id1 X)))) = _
    rw [(F.map1 f).map_id, (F.obj A).comp_id]
  refine pseudoModIsoOfPointwiseIso t
    (fun A f => (F.obj A).castHom (congrArg (α.comp A).obj (K.id1_comp1 f)) rfl (α.natInv f (K.id1 X)))
    ?_ ?_
  · intro A f
    rw [ht_comp A f]
    have haux : ∀ {a b : (F.obj A).Obj} (hab : a = b)
        (n : (F.obj A).Hom ((F.map1 f).obj ((α.comp X).obj (K.id1 X))) a)
        (ni : (F.obj A).Hom a ((F.map1 f).obj ((α.comp X).obj (K.id1 X)))),
        (F.obj A).comp ni n = (F.obj A).id ((F.map1 f).obj ((α.comp X).obj (K.id1 X))) →
        (F.obj A).comp ((F.obj A).castHom hab rfl ni) ((F.obj A).castHom rfl hab n) =
          (F.obj A).id ((F.map1 f).obj ((α.comp X).obj (K.id1 X))) := by
      intro a b hab n ni h; cases hab; exact h
    exact haux (congrArg (α.comp A).obj (K.id1_comp1 f)) _ _ (α.nat_inv_left f (K.id1 X))
  · intro A f
    rw [ht_comp A f]
    have haux : ∀ {a b : (F.obj A).Obj} (hab : a = b)
        (n : (F.obj A).Hom ((F.map1 f).obj ((α.comp X).obj (K.id1 X))) a)
        (ni : (F.obj A).Hom a ((F.map1 f).obj ((α.comp X).obj (K.id1 X)))),
        (F.obj A).comp n ni = (F.obj A).id a →
        (F.obj A).comp ((F.obj A).castHom rfl hab n) ((F.obj A).castHom hab rfl ni) =
          (F.obj A).id b := by
      intro a b hab n ni h; cases hab; exact h
    exact haux (congrArg (α.comp A).obj (K.id1_comp1 f)) _ _ (α.nat_inv_right f (K.id1 X))

def pseudoModIsoTrans {K : StrictTwoCat} {F G : TwoPresheaf K}
    {α β γ : PseudoNatTrans F G}
    (e₁ : PseudoModIso α β) (e₂ : PseudoModIso β γ) : PseudoModIso α γ :=
  pseudoModIsoOfPointwiseIso
    { comp := fun A x => (G.obj A).comp (e₂.toMod.comp A x) (e₁.toMod.comp A x)
      nat := fun A {x y} u => by
        rw [(G.obj A).assoc, e₁.toMod.nat A u, ← (G.obj A).assoc, e₂.toMod.nat A u, (G.obj A).assoc]
      mod_coh := fun {A B} f x => by
        rw [(G.obj A).assoc, e₁.toMod.mod_coh f x, ← (G.obj A).assoc, e₂.toMod.mod_coh f x,
          (G.obj A).assoc, (G.map1 f).map_comp] }
    (fun A x => (G.obj A).comp (e₁.invMod.comp A x) (e₂.invMod.comp A x))
    (fun A x => by
      rw [(G.obj A).assoc, ← (G.obj A).assoc (e₂.invMod.comp A x), e₂.left_inv A x,
        (G.obj A).id_comp, e₁.left_inv A x])
    (fun A x => by
      rw [(G.obj A).assoc, ← (G.obj A).assoc (e₁.toMod.comp A x), e₁.right_inv A x,
        (G.obj A).id_comp, e₂.right_inv A x])

/-! ## Part (4): Colax Yoneda Adjunction (rali: `ev_X ⊣ yonColax`) -/

def colaxYonedaEquiv (K : StrictTwoCat) (X : K.Obj) (F : TwoPresheaf K)
    (α : ColaxNatTrans (yonedaObj K X) F) (x : (F.obj X).Obj) :
    ColaxMod α (yonColax X F x) ≃ (F.obj X).Hom ((α.comp X).obj (K.id1 X)) x where
  toFun m :=
    (F.obj X).castHom rfl (F.map1_id_obj X x) (m.comp X (K.id1 X))
  invFun u := {
    comp := fun A f =>
      (F.obj A).comp
        ((F.map1 f).map u)
        ((F.obj A).castHom (congrArg (α.comp A).obj (K.id1_comp1 f)) rfl (α.nat f (K.id1 X)))
    nat := fun A {f g} θ => by
      dsimp only [yonColax, strictToColax, yonStrict]
      rw [(F.obj A).assoc, ← (F.obj A).assoc (F.map2 θ x), F.map2_nat θ u, (F.obj A).assoc]
      congr 1
      have h1 := α.nat_map2 θ (K.id1 X)
      have h2 := K.whiskerLeft_id1 θ
      have haux : ∀ {f' g' : (K.HomCat A X).Obj}
          (hf : f' = f) (hg : g' = g)
          (ψ : (K.HomCat A X).Hom f' g')
          (n₁ : (F.obj A).Hom ((α.comp A).obj f') ((F.map1 f).obj ((α.comp X).obj (K.id1 X))))
          (n₂ : (F.obj A).Hom ((α.comp A).obj g') ((F.map1 g).obj ((α.comp X).obj (K.id1 X)))),
          (K.HomCat A X).castHom hf hg ψ = θ →
          (F.obj A).comp (F.map2 θ ((α.comp X).obj (K.id1 X))) n₁ =
            (F.obj A).comp n₂ ((α.comp A).map ψ) →
          (F.obj A).comp ((F.obj A).castHom (congrArg (α.comp A).obj hg) rfl n₂) ((α.comp A).map θ) =
          (F.obj A).comp (F.map2 θ ((α.comp X).obj (K.id1 X)))
            ((F.obj A).castHom (congrArg (α.comp A).obj hf) rfl n₁) := by
        intro f' g' hf hg ψ n₁ n₂ hψ heq
        cases hf; cases hg; cases hψ
        exact heq.symm
      exact haux (K.id1_comp1 f) (K.id1_comp1 g) _ _ _ h2 h1
    mod_coh := fun {A B} f g => by
      dsimp only [yonColax, strictToColax, yonStrict]
      rw [← (F.obj A).assoc]
      rw [comp_castHom_id_left_symm (F.obj A) (F.map1_comp_obj g f x).symm]
      rw [(F.map1 f).map_comp, (F.obj A).assoc]
      rw [comp_castHom_middle (F.obj A) (congrArg (α.comp A).obj (K.id1_comp1 (K.comp1 g f))) (F.map1_comp_obj g f ((α.comp X).obj (K.id1 X))) (F.map1_comp_obj g f x)]
      rw [F.map1_comp_map g f u]
      congr 1
      have hnc := α.nat_comp g f (K.id1 X)
      have haux : ∀ {g' : (K.HomCat B X).Obj} (hg : g' = g)
          {w : (K.HomCat A X).Obj} (hw : w = K.comp1 g' f)
          {a : (F.obj A).Obj} (hab : a = (F.map1 f).obj ((F.map1 g).obj ((α.comp X).obj (K.id1 X))))
          (n_gf : (F.obj A).Hom ((α.comp A).obj w) a)
          (n_g : (F.obj B).Hom ((α.comp B).obj g') ((F.map1 g).obj ((α.comp X).obj (K.id1 X)))),
          (F.obj A).castHom (congrArg (α.comp A).obj hw) hab n_gf =
            (F.obj A).comp ((F.map1 f).map n_g) (α.nat f g') →
          (F.obj A).comp ((F.map1 f).map ((F.obj B).castHom (congrArg (α.comp B).obj hg) rfl n_g))
            (α.nat f g) =
          (F.obj A).castHom (congrArg (α.comp A).obj (hw.trans (congrArg (fun k => K.comp1 k f) hg))) hab n_gf := by
        intro g' hg w hw a hab n_gf n_g heq
        cases hg; cases hw; cases hab
        exact heq.symm
      exact haux (K.id1_comp1 g) (K.comp1_assoc (K.id1 X) g f).symm
        (F.map1_comp_obj g f ((α.comp X).obj (K.id1 X)))
        (α.nat (K.comp1 g f) (K.id1 X)) (α.nat g (K.id1 X)) hnc
  }
  left_inv m := by
    apply colaxMod_ext
    intro A f
    dsimp only [yonColax, strictToColax, yonStrict]
    have hmap := map_castHom (F.map1 f) rfl (F.map1_id_obj X x) (m.comp X (K.id1 X))
    rw [hmap]
    have hcoh := m.mod_coh f (K.id1 X)
    dsimp only [yonColax, strictToColax, yonStrict, yonedaObj] at hcoh
    rw [comp_castHom_id_left_symm (F.obj A) (F.map1_comp_obj (K.id1 X) f x).symm] at hcoh
    have haux : ∀ {g : (K.HomCat A X).Obj} (hg : g = f)
        {b : (F.obj A).Obj}
        (hb₁ : (F.map1 g).obj x = b) (hb₂ : b = (F.map1 f).obj x)
        (n : (F.obj A).Hom ((α.comp A).obj g) ((F.map1 f).obj ((α.comp X).obj (K.id1 X))))
        (v : (F.obj A).Hom ((F.map1 f).obj ((α.comp X).obj (K.id1 X))) b),
        (F.obj A).comp v n = (F.obj A).castHom rfl hb₁ (m.comp A g) →
        (F.obj A).comp ((F.obj A).castHom rfl hb₂ v)
          ((F.obj A).castHom (congrArg (α.comp A).obj hg) rfl n) = m.comp A f := by
      intro g hg b hb₁ hb₂ n v heq
      cases hg; cases hb₁; exact heq
    exact haux (K.id1_comp1 f) (F.map1_comp_obj (K.id1 X) f x)
      (congrArg (F.map1 f).obj (F.map1_id_obj X x))
      (α.nat f (K.id1 X)) ((F.map1 f).map (m.comp X (K.id1 X))) hcoh
  right_inv u := by
    have hid := α.nat_id X (K.id1 X)
    have hmap := F.map1_id_map X u
    have haux : ∀ {a b c : (F.obj X).Obj}
        (ha : a = ((α.comp X).obj (K.id1 X))) (hb : b = ((α.comp X).obj (K.id1 X)))
        (hc : c = x)
        (n : (F.obj X).Hom a b) (v : (F.obj X).Hom b c),
        (F.obj X).castHom ha hb n = (F.obj X).id ((α.comp X).obj (K.id1 X)) →
        (F.obj X).castHom hb hc v = u →
        (F.obj X).castHom rfl hc ((F.obj X).comp v ((F.obj X).castHom ha rfl n)) = u := by
      intro a b c ha hb hc n v hn hv
      cases ha; cases hb; cases hc
      dsimp only [SmallCat.castHom] at hn hv ⊢
      rw [hn, (F.obj X).comp_id, hv]
    exact haux (congrArg (α.comp X).obj (K.id1_comp1 (K.id1 X)))
      (F.map1_id_obj X ((α.comp X).obj (K.id1 X)))
      (F.map1_id_obj X x)
      (α.nat (K.id1 X) (K.id1 X)) ((F.map1 (K.id1 X)).map u) hid hmap

/-! ## Part (5): Non-Degenerate Witness (`walkingTwoCell`) -/

def idStrictToYonPseudo (K : StrictTwoCat) (X : K.Obj) :
    PseudoModIso (strictToPseudo (idStrictNat (yonedaObj K X)))
      (yonPseudo X (yonedaObj K X) (K.id1 X)) :=
  pseudoModIsoOfPointwiseIso
    { comp := fun A f =>
        (K.HomCat A X).castHom rfl (K.id1_comp1 f).symm ((K.HomCat A X).id f)
      nat := fun A {f g} θ => by
        dsimp only [strictToPseudo, idStrictNat, yonPseudo, strictToLax, yonStrict, yonedaObj]
        have h := K.whiskerLeft_id1 θ
        have haux : ∀ {f' g' : (K.HomCat A X).Obj} (hf : f' = f) (hg : g' = g)
            (ψ : (K.HomCat A X).Hom f' g'),
            (K.HomCat A X).castHom hf hg ψ = θ →
            (K.HomCat A X).comp ((K.HomCat A X).castHom rfl hg.symm ((K.HomCat A X).id g)) θ =
            (K.HomCat A X).comp ψ ((K.HomCat A X).castHom rfl hf.symm ((K.HomCat A X).id f)) := by
          intro f' g' hf hg ψ hψ
          cases hf; cases hg; cases hψ
          dsimp only [SmallCat.castHom]
          rw [(K.HomCat A X).id_comp, (K.HomCat A X).comp_id]
        exact haux (K.id1_comp1 f) (K.id1_comp1 g) _ h
      mod_coh := fun {A B} f g => by
        dsimp only [strictToPseudo, idStrictNat, yonPseudo, strictToLax, yonStrict, yonedaObj]
        have haux : ∀ {a b c : (K.HomCat A X).Obj}
            (hab : a = b) (hcb : c = b) (hac : a = c)
            (w : (K.HomCat A X).Hom a c),
            w = (K.HomCat A X).castHom rfl hac ((K.HomCat A X).id a) →
            (K.HomCat A X).comp ((K.HomCat A X).castHom rfl hab ((K.HomCat A X).id a))
              ((K.HomCat A X).id a) =
            (K.HomCat A X).comp ((K.HomCat A X).castHom rfl hcb ((K.HomCat A X).id c)) w := by
          intro a b c hab hcb hac w hw
          cases hab; cases hac; cases hw
          rfl
        have hwh : ∀ {u v : (K.HomCat B X).Obj} (huv : u = v),
            K.whiskerRight ((K.HomCat B X).castHom rfl huv ((K.HomCat B X).id u)) f =
            (K.HomCat A X).castHom rfl (congrArg (fun k => K.comp1 k f) huv)
              ((K.HomCat A X).id (K.comp1 u f)) := by
          intro u v huv; cases huv; exact K.whiskerRight_id u f
        exact haux (K.id1_comp1 (K.comp1 g f)).symm (K.comp1_assoc (K.id1 X) g f)
          (congrArg (fun k => K.comp1 k f) (K.id1_comp1 g).symm) _ (hwh (K.id1_comp1 g).symm) }
    (fun A f => (K.HomCat A X).castHom (K.id1_comp1 f).symm rfl ((K.HomCat A X).id f))
    (fun A f => by
      have haux : ∀ {a b : (K.HomCat A X).Obj} (hab : a = b),
          (K.HomCat A X).comp ((K.HomCat A X).castHom hab rfl ((K.HomCat A X).id a))
            ((K.HomCat A X).castHom rfl hab ((K.HomCat A X).id a)) = (K.HomCat A X).id a := by
        intro a b hab; cases hab; exact (K.HomCat A X).id_comp _
      exact haux (K.id1_comp1 f).symm)
    (fun A f => by
      have haux : ∀ {a b : (K.HomCat A X).Obj} (hab : a = b),
          (K.HomCat A X).comp ((K.HomCat A X).castHom rfl hab ((K.HomCat A X).id a))
            ((K.HomCat A X).castHom hab rfl ((K.HomCat A X).id a)) = (K.HomCat A X).id b := by
        intro a b hab; cases hab; exact (K.HomCat A X).id_comp _
      exact haux (K.id1_comp1 f).symm)

def constTrueLax :
    LaxNatTrans (yonedaObj walkingTwoCell true) (yonedaObj walkingTwoCell true) where
  comp A :=
    match A with
    | false => {
        obj := fun _ => true
        map := fun _ => ()
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl
      }
    | true => {
        obj := fun _ => ()
        map := fun _ => ()
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl
      }
  nat {A B} f x :=
    match A, B, f, x with
    | false, false, _, _ => ()
    | false, true, false, _ => ()
    | false, true, true, _ => ()
    | true, false, e, _ => Empty.elim e
    | true, true, _, _ => ()
  nat_nat {A B} f {x y} u := by
    cases A <;> cases B
    · rfl
    · cases f <;> rfl
    · exact Empty.elim f
    · rfl
  nat_map2 {A B} {f g} θ x := by
    cases A <;> cases B
    · rfl
    · cases f <;> cases g
      · rfl
      · rfl
      · exact Empty.elim θ
      · rfl
    · exact Empty.elim f
    · rfl
  nat_id A x := by
    cases A <;> rfl
  nat_comp {A B C} g f x := by
    cases A <;> cases B <;> cases C
    all_goals first | exact Empty.elim f | exact Empty.elim g | rfl | (cases g <;> rfl) | (cases f <;> rfl)

def constFalseColax :
    ColaxNatTrans (yonedaObj walkingTwoCell true) (yonedaObj walkingTwoCell true) where
  comp A :=
    match A with
    | false => {
        obj := fun _ => false
        map := fun _ => ()
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl
      }
    | true => {
        obj := fun _ => ()
        map := fun _ => ()
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl
      }
  nat {A B} f x :=
    match A, B, f, x with
    | false, false, _, _ => ()
    | false, true, false, _ => ()
    | false, true, true, _ => ()
    | true, false, e, _ => Empty.elim e
    | true, true, _, _ => ()
  nat_nat {A B} f {x y} u := by
    cases A <;> cases B
    · rfl
    · cases f <;> rfl
    · exact Empty.elim f
    · rfl
  nat_map2 {A B} {f g} θ x := by
    cases A <;> cases B
    · rfl
    · cases f <;> cases g
      · rfl
      · rfl
      · exact Empty.elim θ
      · rfl
    · exact Empty.elim f
    · rfl
  nat_id A x := by
    cases A <;> rfl
  nat_comp {A B C} g f x := by
    cases A <;> cases B <;> cases C
    all_goals first | exact Empty.elim f | exact Empty.elim g | rfl


end OMA.P_mo_473527

/-! ## Main Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_473527.main := by
  open OMA.S_mo_473527 OMA.P_mo_473527 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Strict 2-Yoneda isomorphism
    intro K X F
    refine ⟨fun _ => rfl, ?_, fun x y => ⟨strictYonedaEquiv K X F x y⟩⟩
    intro α A f
    exact (α.nat_obj f (K.id1 X)).trans (congrArg (α.comp A).obj (K.id1_comp1 f))
  · -- (2) Pseudo 2-Yoneda equivalence
    intro K X F α
    exact ⟨pseudoYonedaIso K X F α⟩
  · -- (3) Lax Yoneda lali
    intro K X F x α
    exact ⟨laxYonedaEquiv K X F x α⟩
  · -- (4) Colax Yoneda rali
    intro K X F α x
    exact ⟨colaxYonedaEquiv K X F α x⟩
  · -- (5) Non-degenerate counterexample witness (`walkingTwoCell`)
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (5a) Genuine non-identity 2-cell `false => true`
      exact ⟨false, true, Bool.false_ne_true, ⟨()⟩, ⟨fun e => Empty.elim e⟩⟩
    · -- (5b) Every pseudo endomorphism of `y(true)` is isomorphic to `id_{y(true)}`
      intro α
      have h := pseudoYonedaIso walkingTwoCell true (yonedaObj walkingTwoCell true) α
      have hunit : (α.comp true).obj (walkingTwoCell.id1 true) = walkingTwoCell.id1 true := by
        cases ((α.comp true).obj (walkingTwoCell.id1 true))
        rfl
      rw [hunit] at h
      exact ⟨pseudoModIsoTrans (idStrictToYonPseudo walkingTwoCell true) h⟩
    · -- (5c) Lax endomorphism `α` with NO lax modification `α ==> id`
      refine ⟨constTrueLax, ⟨fun m => ?_⟩⟩
      exact Empty.elim (m.comp false false)
    · -- (5d) Colax endomorphism `β` with NO colax modification `id ==> β`
      refine ⟨constFalseColax, ⟨fun m => ?_⟩⟩
      exact Empty.elim (m.comp false true)
