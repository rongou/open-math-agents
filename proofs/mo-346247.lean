import OMAStatements.S_mo_346247

namespace OMA.P_mo_346247

open OMA.S_mo_346247

/-! ## Section 1: Cast and Extensionality Helpers -/

private def castHom {D : SmallCat} {a b a' b' : D.Obj}
    (ha : a = a') (hb : b = b') (f : D.Hom a b) : D.Hom a' b' := by
  cases ha; cases hb; exact f

private def castPhiApex {C : SmallCat} (Φ : LaxSpanFunctor C)
    {x₁ y₁ x₂ y₂ : C.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {f₁ : C.Hom x₁ y₁} {f₂ : C.Hom x₂ y₂}
    (hf : hy ▸ hx ▸ f₁ = f₂) (e : (Φ.map f₁).Apex) : (Φ.map f₂).Apex := by
  cases hx; cases hy; cases hf; exact e

private lemma catFunctor_ext {C D : SmallCat} {F G : CatFunctor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {x y : C.Obj} (f : C.Hom x y),
      (congrFun hobj y) ▸ (congrFun hobj x) ▸ F.map f = G.map f) : F = G := by
  cases F with | mk fo fm f1 f2 =>
  cases G with | mk go gm g1 g2 =>
  dsimp only at hobj hmap
  cases hobj
  have hm : @fm = @gm := by
    funext x y f
    exact hmap f
  cases hm
  rfl

private lemma natTrans_ext {C D : SmallCat} {F G : CatFunctor C D} {θ₁ θ₂ : NatTrans F G}
    (happ : ∀ x, θ₁.app x = θ₂.app x) : θ₁ = θ₂ := by
  cases θ₁ with | mk a1 n1 =>
  cases θ₂ with | mk a2 n2 =>
  have h : a1 = a2 := funext happ
  cases h
  rfl

private lemma laxEndoTrans_ext {E₁ E₂ : LaxSpanEndo} {τ₁ τ₂ : LaxEndoTrans E₁ E₂}
    (hv : ∀ X a, τ₁.vcomp X a = τ₂.vcomp X a)
    (hh : ∀ {X Y : Type} (S : Span X Y) (e : (E₁.hmap S).Apex), τ₁.hcomp S e = τ₂.hcomp S e) :
    τ₁ = τ₂ := by
  cases τ₁ with | mk v1 _ h1 _ _ _ _ _ =>
  cases τ₂ with | mk v2 _ h2 _ _ _ _ _ =>
  have hveq : v1 = v2 := by funext X a; exact hv X a
  have hheq : @h1 = @h2 := by funext X Y S e; exact hh S e
  cases hveq; cases hheq
  rfl

private lemma laxEndoMod_ext {E₁ E₂ : LaxSpanEndo} {τ₁ τ₂ : LaxEndoTrans E₁ E₂}
    {Θ₁ Θ₂ : LaxEndoMod τ₁ τ₂}
    (hm : ∀ X a, Θ₁.mcomp X a = Θ₂.mcomp X a) : Θ₁ = Θ₂ := by
  cases Θ₁ with | mk m1 _ _ _ _ =>
  cases Θ₂ with | mk m2 _ _ _ _ =>
  have h : m1 = m2 := by funext X a; exact hm X a
  cases h
  rfl

/-! ## Section 2: Part (1) — Level-1 Display Equivalence (`Cat / C ≃ LaxFun(C, Span)`) -/

private def totalDisplayIso (D C : SmallCat) (F : CatFunctor D C) :
    CatIsoOver C (totalProj (displayFunctor F)) F where
  toFun :=
    { obj x := x.2.1
      map {x y} m :=
        (congrArg Subtype.val m.2.2) ▸ (congrArg Subtype.val m.2.1) ▸ m.1.2.1.hom
      map_id _ := rfl
      map_comp {x y z} g f := by
        rcases x with ⟨cx, ⟨dx, hdx⟩⟩
        rcases y with ⟨cy, ⟨dy, hdy⟩⟩
        rcases z with ⟨cz, ⟨dz, hdz⟩⟩
        rcases g with ⟨⟨g₀, ⟨⟨d₂, d₃, m₂⟩, hg₁, hg₂, hg₃⟩⟩, hgl, hgr⟩
        rcases f with ⟨⟨f₀, ⟨⟨d₁, d₂', m₁⟩, hf₁, hf₂, hf₃⟩⟩, hfl, hfr⟩
        have h1 : d₁ = dx := congrArg Subtype.val hfl
        have h2 : d₂' = dy := congrArg Subtype.val hfr
        have h3 : d₂ = dy := congrArg Subtype.val hgl
        have h4 : d₃ = dz := congrArg Subtype.val hgr
        cases h1; cases h2; cases h3; cases h4
        rfl }
  invFun :=
    { obj d := ⟨F.obj d, ⟨d, rfl⟩⟩
      map {d₁ d₂} f := ⟨⟨F.map f, ⟨⟨d₁, d₂, f⟩, rfl, rfl, rfl⟩⟩, rfl, rfl⟩
      map_id d := by
        apply Subtype.ext
        dsimp only [totalCat, displayFunctor]
        have haux : ∀ {a b : C.Hom (F.obj d) (F.obj d)} (hab : a = b)
            (pa : DisplayMor F a) (pb : DisplayMor F b),
            pa.1 = pb.1 → (⟨a, pa⟩ : Σ u : C.Hom (F.obj d) (F.obj d), DisplayMor F u) = ⟨b, pb⟩ := by
          intro a b hab pa pb h; cases hab; exact congrArg (Sigma.mk a) (Subtype.ext h)
        exact haux (F.map_id d) _ _ rfl
      map_comp {d₁ d₂ d₃} g f := by
        apply Subtype.ext
        dsimp only [totalCat, displayFunctor]
        have haux : ∀ {a b : C.Hom (F.obj d₁) (F.obj d₃)} (hab : a = b)
            (pa : DisplayMor F a) (pb : DisplayMor F b),
            pa.1 = pb.1 → (⟨a, pa⟩ : Σ u : C.Hom (F.obj d₁) (F.obj d₃), DisplayMor F u) = ⟨b, pb⟩ := by
          intro a b hab pa pb h; cases hab; exact congrArg (Sigma.mk a) (Subtype.ext h)
        exact haux (F.map_comp g f) _ _ rfl }
  left_inv_obj x := by
    rcases x with ⟨c, ⟨d, hd⟩⟩
    cases hd; rfl
  right_inv_obj _ := rfl
  left_inv_map {x x'} f := by
    rcases x with ⟨cx, ⟨dx, hdx⟩⟩
    rcases x' with ⟨cx', ⟨dx', hdx'⟩⟩
    cases hdx; cases hdx'
    rcases f with ⟨⟨f₀, ⟨⟨d₁, d₂, m⟩, hf₁, hf₂, hf₃⟩⟩, hfl, hfr⟩
    have h1 : d₁ = dx := congrArg Subtype.val hfl
    have h2 : d₂ = dx' := congrArg Subtype.val hfr
    cases h1; cases h2
    dsimp only at hf₃ ⊢
    cases hf₃
    rfl
  right_inv_map _ := rfl
  comm_to := by
    refine catFunctor_ext ?_ ?_
    · funext ⟨c, ⟨d, hd⟩⟩; exact hd
    · intro x y m
      rcases x with ⟨cx, ⟨dx, hdx⟩⟩
      rcases y with ⟨cy, ⟨dy, hdy⟩⟩
      cases hdx; cases hdy
      rcases m with ⟨⟨f₀, ⟨⟨d₁, d₂, u⟩, hf₁, hf₂, hf₃⟩⟩, hfl, hfr⟩
      have h1 : d₁ = dx := congrArg Subtype.val hfl
      have h2 : d₂ = dy := congrArg Subtype.val hfr
      cases h1; cases h2
      exact hf₃
  comm_inv := rfl

private def displayTotalIso (C : SmallCat) (Φ : LaxSpanFunctor C) :
    LaxSpanIso (displayFunctor (totalProj Φ)) Φ where
  objEquiv c :=
    { toFun p := p.2 ▸ p.1.2
      invFun a := ⟨⟨c, a⟩, rfl⟩
      left_inv p := by rcases p with ⟨⟨c', a⟩, hc⟩; cases hc; rfl
      right_inv _ := rfl }
  mapEquiv {x y} f :=
    { toFun p := castPhiApex Φ p.2.1 p.2.2.1 p.2.2.2 p.1.hom.1.2
      invFun e :=
        ⟨⟨⟨x, (Φ.map f).left e⟩, ⟨y, (Φ.map f).right e⟩, ⟨⟨f, e⟩, rfl, rfl⟩⟩, rfl, rfl, rfl⟩
      left_inv p := by
        rcases p with ⟨⟨⟨x', ax⟩, ⟨y', ay⟩, ⟨⟨f', e⟩, hl, hr⟩⟩, hx, hy, hf⟩
        dsimp only [totalProj] at hx hy hf hl hr
        cases hx; cases hy
        dsimp only at hf
        cases hf
        apply Subtype.ext
        dsimp only [castPhiApex]
        have haux : ∀ (ax' : Φ.obj x) (ay' : Φ.obj y)
            (hl' : (Φ.map f).left e = ax') (hr' : (Φ.map f).right e = ay'),
            (⟨⟨x, (Φ.map f).left e⟩, ⟨y, (Φ.map f).right e⟩, ⟨⟨f, e⟩, rfl, rfl⟩⟩ : CatMor (totalCat Φ)) =
            ⟨⟨x, ax'⟩, ⟨y, ay'⟩, ⟨⟨f, e⟩, hl', hr'⟩⟩ := by
          intro _ _ hl' hr'; cases hl'; cases hr'; rfl
        exact haux ax ay hl hr
      right_inv _ := rfl }
  left_comm {x y} f e := by
    rcases e with ⟨⟨⟨x', ax⟩, ⟨y', ay⟩, ⟨⟨f', u⟩, hl, hr⟩⟩, hx, hy, hf⟩
    dsimp only [totalProj, displayFunctor] at hx hy hf ⊢
    cases hx; cases hy; dsimp only at hf; cases hf
    exact hl
  right_comm {x y} f e := by
    rcases e with ⟨⟨⟨x', ax⟩, ⟨y', ay⟩, ⟨⟨f', u⟩, hl, hr⟩⟩, hx, hy, hf⟩
    dsimp only [totalProj, displayFunctor] at hx hy hf ⊢
    cases hx; cases hy; dsimp only at hf; cases hf
    exact hr
  unit_comm x a := by
    rcases a with ⟨⟨x', ax⟩, hx⟩
    dsimp only [totalProj, displayFunctor] at hx ⊢
    cases hx; rfl
  mul_comm {x y z} g f e₂ e₁ h := by
    rcases e₂ with ⟨⟨⟨y', ay⟩, ⟨z', az⟩, ⟨⟨g', u₂⟩, h₂l, h₂r⟩⟩, hy, hz, hg⟩
    rcases e₁ with ⟨⟨⟨x', ax⟩, ⟨y'', ay'⟩, ⟨⟨f', u₁⟩, h₁l, h₁r⟩⟩, hx, hy', hf⟩
    have hmid : (⟨y'', ay'⟩ : (totalCat Φ).Obj) = ⟨y', ay⟩ := congrArg Subtype.val h
    cases hmid
    dsimp only [totalProj, displayFunctor] at hx hy hz hg hf ⊢
    cases hx; cases hy; cases hz
    dsimp only at hg hf
    cases hg; cases hf
    rfl

/-! ## Section 3: Part (2a) — 1-Cell Full & Faithful Embedding `CatFunctor C D ≃ LaxEndoTrans` -/

private def pointSquare {X Y : Type} (S : Span X Y) (s : S.Apex) :
    SpanSquare (fun _ : Unit => S.left s) (fun _ : Unit => S.right s) (idSpan Unit) S where
  apex _ := s
  left_comm _ := rfl
  right_comm _ := rfl

private def extractFunctor {C D : SmallCat}
    (τ : LaxEndoTrans (embedCat C) (embedCat D)) : CatFunctor C D where
  obj c := (τ.vcomp Unit (c, ())).1
  map {x y} f :=
    let m := (τ.hcomp (idSpan Unit) (⟨x, y, f⟩, ())).1
    have hdom : m.dom = (τ.vcomp Unit (x, ())).1 :=
      congrArg Prod.fst (τ.hcomp_left (idSpan Unit) (⟨x, y, f⟩, ()))
    have hcod : m.cod = (τ.vcomp Unit (y, ())).1 :=
      congrArg Prod.fst (τ.hcomp_right (idSpan Unit) (⟨x, y, f⟩, ()))
    castHom hdom hcod m.hom
  map_id x := by
    have h := congrArg Prod.fst (τ.hcomp_unit Unit (x, ()))
    dsimp only [embedCat, CatMor.id] at h ⊢
    have haux : ∀ (m : CatMor D) (hdom : m.dom = (τ.vcomp Unit (x, ())).1)
        (hcod : m.cod = (τ.vcomp Unit (x, ())).1),
        m = ⟨(τ.vcomp Unit (x, ())).1, (τ.vcomp Unit (x, ())).1, D.id (τ.vcomp Unit (x, ())).1⟩ →
        castHom hdom hcod m.hom = D.id (τ.vcomp Unit (x, ())).1 := by
      intro m hdom hcod hm; cases hm; rfl
    exact haux _ _ _ h
  map_comp {x y z} g f := by
    have hmul := congrArg Prod.fst
      (τ.hcomp_mul (idSpan Unit) (idSpan Unit) (⟨y, z, g⟩, ()) (⟨x, y, f⟩, ()) rfl)
    have hsq := congrArg Prod.fst
      (τ.hcomp_nat (compSpanIdLeft (idSpan Unit))
        (((embedCat C).mul (idSpan Unit) (idSpan Unit)).apex ⟨((⟨y, z, g⟩, ()), (⟨x, y, f⟩, ())), rfl⟩))
    have hR : (τ.hcomp (idSpan Unit) (⟨x, y, f⟩, ())).1.cod = (τ.vcomp Unit (y, ())).1 :=
      congrArg Prod.fst (τ.hcomp_right (idSpan Unit) (⟨x, y, f⟩, ()))
    have hL : (τ.hcomp (idSpan Unit) (⟨y, z, g⟩, ())).1.dom = (τ.vcomp Unit (y, ())).1 :=
      congrArg Prod.fst (τ.hcomp_left (idSpan Unit) (⟨y, z, g⟩, ()))
    have hcomb : (τ.hcomp (idSpan Unit) (⟨x, z, C.comp g f⟩, ())).1 =
        CatMor.comp (τ.hcomp (idSpan Unit) (⟨y, z, g⟩, ())).1
          (τ.hcomp (idSpan Unit) (⟨x, y, f⟩, ())).1 (hR.trans hL.symm) := by
      dsimp only [embedCat, CatMor.comp, compSpanIdLeft] at hsq hmul ⊢
      exact hsq.trans hmul
    have haux : ∀ (m₂ m₁ m₃ : CatMor D)
        (h₁l : m₁.dom = (τ.vcomp Unit (x, ())).1) (h₁r : m₁.cod = (τ.vcomp Unit (y, ())).1)
        (h₂l : m₂.dom = (τ.vcomp Unit (y, ())).1) (h₂r : m₂.cod = (τ.vcomp Unit (z, ())).1)
        (h₃l : m₃.dom = (τ.vcomp Unit (x, ())).1) (h₃r : m₃.cod = (τ.vcomp Unit (z, ())).1)
        (hmid : m₁.cod = m₂.dom),
        m₃ = CatMor.comp m₂ m₁ hmid →
        castHom h₃l h₃r m₃.hom = D.comp (castHom h₂l h₂r m₂.hom) (castHom h₁l h₁r m₁.hom) := by
      intro m₂ m₁ m₃ h₁l h₁r h₂l h₂r h₃l h₃r hmid heq
      rcases m₁ with ⟨a₁, b₁, u₁⟩
      rcases m₂ with ⟨a₂, b₂, u₂⟩
      cases hmid; cases h₁l; cases h₁r; cases h₂r
      cases heq
      rfl
    exact haux _ _ _ _ _ _ _ _ _ _ hcomb

private def embedFunctorEquiv (C D : SmallCat) :
    CatFunctor C D ≃ LaxEndoTrans (embedCat C) (embedCat D) where
  toFun := embedFunctor
  invFun := extractFunctor
  left_inv F := by
    refine catFunctor_ext rfl ?_
    intro x y f; rfl
  right_inv τ := by
    refine laxEndoTrans_ext ?_ ?_
    · intro X ⟨c, x⟩
      have h := τ.vcomp_nat (fun _ : Unit => x) (c, ())
      exact h.symm
    · intro X Y S ⟨⟨x, y, f⟩, s⟩
      have h := τ.hcomp_nat (pointSquare S s) (⟨x, y, f⟩, ())
      dsimp only [embedCat, embedFunctor, extractFunctor, pointSquare] at h ⊢
      rw [h]
      apply Prod.ext
      · dsimp only
        have haux : ∀ (m : CatMor D) (a b : D.Obj) (ha : m.dom = a) (hb : m.cod = b),
            (⟨a, b, castHom ha hb m.hom⟩ : CatMor D) = m := by
          intro m a b ha hb; rcases m with ⟨d, c, u⟩; cases ha; cases hb; rfl
        exact haux (τ.hcomp (idSpan Unit) (⟨x, y, f⟩, ())).1 _ _
          (congrArg Prod.fst (τ.hcomp_left (idSpan Unit) (⟨x, y, f⟩, ())))
          (congrArg Prod.fst (τ.hcomp_right (idSpan Unit) (⟨x, y, f⟩, ())))
      · rfl

/-! ## Section 4: Part (2b) — 2-Cell Full & Faithful Embedding `NatTrans F G ≃ LaxEndoMod` -/

private def extractNatTrans {C D : SmallCat} {F G : CatFunctor C D}
    (Θ : LaxEndoMod (embedFunctor F) (embedFunctor G)) : NatTrans F G where
  app c :=
    let m := (Θ.mcomp Unit (c, ())).1
    have hdom : m.dom = F.obj c := congrArg Prod.fst (Θ.mcomp_left Unit (c, ()))
    have hcod : m.cod = G.obj c := congrArg Prod.fst (Θ.mcomp_right Unit (c, ()))
    hcod ▸ hdom ▸ m.hom
  naturality {x y} f := by
    have h := congrArg Prod.fst (Θ.mcomp_hnat (idSpan Unit) (⟨x, y, f⟩, ()))
    dsimp only [embedCat, embedFunctor, compSpanIdRight, compSpanIdLeft] at h
    have haux : ∀ (mx my : CatMor D)
        (hxl : mx.dom = F.obj x) (hxr : mx.cod = G.obj x)
        (hyl : my.dom = F.obj y) (hyr : my.cod = G.obj y),
        CatMor.comp ⟨G.obj x, G.obj y, G.map f⟩ mx hxr =
          CatMor.comp my ⟨F.obj x, F.obj y, F.map f⟩ hyl.symm →
        D.comp (G.map f) (hxr ▸ hxl ▸ mx.hom) = D.comp (hyr ▸ hyl ▸ my.hom) (F.map f) := by
      intro mx my hxl hxr hyl hyr heq
      rcases mx with ⟨ax, bx, ux⟩
      rcases my with ⟨ay, by_, uy⟩
      cases hxl; cases hxr; cases hyl; cases hyr
      dsimp only [CatMor.comp] at heq ⊢
      injection heq
    exact haux _ _
      (congrArg Prod.fst (Θ.mcomp_left Unit (x, ())))
      (congrArg Prod.fst (Θ.mcomp_right Unit (x, ())))
      (congrArg Prod.fst (Θ.mcomp_left Unit (y, ())))
      (congrArg Prod.fst (Θ.mcomp_right Unit (y, ())))
      h

private def embedNatTransEquiv {C D : SmallCat} (F G : CatFunctor C D) :
    NatTrans F G ≃ LaxEndoMod (embedFunctor F) (embedFunctor G) where
  toFun := embedNatTrans
  invFun := extractNatTrans
  left_inv θ := natTrans_ext (fun _ => rfl)
  right_inv Θ := by
    refine laxEndoMod_ext ?_
    intro X ⟨c, x⟩
    have h := Θ.mcomp_vnat (fun _ : Unit => x) (c, ())
    dsimp only [embedCat, embedNatTrans, extractNatTrans, idSpanSquare] at h ⊢
    rw [← h]
    apply Prod.ext
    · dsimp only
      have haux : ∀ (m : CatMor D) (a b : D.Obj) (ha : m.dom = a) (hb : m.cod = b),
          (⟨a, b, hb ▸ ha ▸ m.hom⟩ : CatMor D) = m := by
        intro m a b ha hb; rcases m with ⟨d, e, u⟩; cases ha; cases hb; rfl
      exact haux (Θ.mcomp Unit (c, ())).1 _ _
        (congrArg Prod.fst (Θ.mcomp_left Unit (c, ())))
        (congrArg Prod.fst (Θ.mcomp_right Unit (c, ())))
    · rfl

/-! ## Section 5: Part (2c) — Strong Monoidal Coherence (`terminalCat`, `prodCat`) -/

private def embedTerminalIso : LaxEndoIso (embedCat terminalCat) idEndo where
  toTrans :=
    { vcomp _ p := p.2
      vcomp_nat _ _ := rfl
      hcomp _ p := p.2
      hcomp_left _ _ := rfl
      hcomp_right _ _ := rfl
      hcomp_nat _ _ := rfl
      hcomp_unit _ _ := rfl
      hcomp_mul _ _ _ _ _ := rfl }
  invTrans :=
    { vcomp _ x := ((), x)
      vcomp_nat _ _ := rfl
      hcomp _ s := (⟨(), (), ()⟩, s)
      hcomp_left _ _ := rfl
      hcomp_right _ _ := rfl
      hcomp_nat _ _ := rfl
      hcomp_unit _ _ := rfl
      hcomp_mul _ _ _ _ _ := rfl }
  left_inv_v _ p := by rcases p with ⟨⟨⟩, x⟩; rfl
  right_inv_v _ _ := rfl
  left_inv_h _ p := by rcases p with ⟨⟨⟨⟩, ⟨⟩, ⟨⟩⟩, s⟩; rfl
  right_inv_h _ _ := rfl

private def embedProdIso (C D : SmallCat) :
    LaxEndoIso (embedCat (prodCat C D)) (compEndo (embedCat C) (embedCat D)) where
  toTrans :=
    { vcomp _ p := (p.1.1, (p.1.2, p.2))
      vcomp_nat _ _ := rfl
      hcomp _ p := (⟨p.1.dom.1, p.1.cod.1, p.1.hom.1⟩, (⟨p.1.dom.2, p.1.cod.2, p.1.hom.2⟩, p.2))
      hcomp_left _ _ := rfl
      hcomp_right _ _ := rfl
      hcomp_nat _ _ := rfl
      hcomp_unit _ _ := rfl
      hcomp_mul T S e₂ e₁ he := by
        rcases e₂ with ⟨⟨⟨c₂, d₂⟩, ⟨c₃, d₃⟩, ⟨g₁, g₂⟩⟩, t⟩
        rcases e₁ with ⟨⟨⟨c₁, d₁⟩, ⟨c₂', d₂'⟩, ⟨f₁, f₂⟩⟩, s⟩
        have hc : c₂' = c₂ := congrArg (fun p => p.1.1) he
        have hd : d₂' = d₂ := congrArg (fun p => p.1.2) he
        cases hc; cases hd
        rfl }
  invTrans :=
    { vcomp _ p := ((p.1, p.2.1), p.2.2)
      vcomp_nat _ _ := rfl
      hcomp _ p := (⟨(p.1.dom, p.2.1.dom), (p.1.cod, p.2.1.cod), (p.1.hom, p.2.1.hom)⟩, p.2.2)
      hcomp_left _ _ := rfl
      hcomp_right _ _ := rfl
      hcomp_nat _ _ := rfl
      hcomp_unit _ _ := rfl
      hcomp_mul T S e₂ e₁ he := by
        rcases e₂ with ⟨⟨c₂, c₃, g₁⟩, ⟨⟨d₂, d₃, g₂⟩, t⟩⟩
        rcases e₁ with ⟨⟨c₁, c₂', f₁⟩, ⟨⟨d₁, d₂', f₂⟩, s⟩⟩
        have hc : c₂' = c₂ := congrArg Prod.fst he
        have hd : d₂' = d₂ := congrArg (fun p => p.2.1) he
        cases hc; cases hd
        rfl }
  left_inv_v _ p := by rcases p with ⟨⟨c, d⟩, x⟩; rfl
  right_inv_v _ p := by rcases p with ⟨c, ⟨d, x⟩⟩; rfl
  left_inv_h _ p := by rcases p with ⟨⟨⟨c₁, d₁⟩, ⟨c₂, d₂⟩, ⟨f, g⟩⟩, s⟩; rfl
  right_inv_h _ p := by rcases p with ⟨⟨c₁, c₂, f⟩, ⟨⟨d₁, d₂, g⟩, s⟩⟩; rfl

/-! ## Section 6: Parts (3) & (4) — Positive & Separation Witnesses -/

private theorem arrowCat_witness :
    constFalseFunctor ≠ constTrueFunctor ∧
    Nonempty (LaxEndoMod (embedFunctor constFalseFunctor) (embedFunctor constTrueFunctor)) ∧
    IsEmpty (LaxEndoMod (embedFunctor constTrueFunctor) (embedFunctor constFalseFunctor)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true (congrArg (fun F => F.obj ()) h)
  · exact ⟨embedNatTrans ⟨fun _ => (), fun _ => rfl⟩⟩
  · exact ⟨fun Θ => Empty.elim ((extractNatTrans Θ).app ())⟩

private theorem quadEndo_not_in_image (C : SmallCat) :
    IsEmpty (LaxEndoIso (embedCat C) quadEndo) := by
  refine ⟨fun iso => ?_⟩
  let c₀ : C.Obj := (iso.invTrans.vcomp Unit ((), ())).1
  have huniq : ∀ c : C.Obj, c = c₀ := by
    intro c
    have h1 : iso.toTrans.vcomp Unit (c, ()) = ((), ()) := by
      rcases iso.toTrans.vcomp Unit (c, ()) with ⟨⟨⟩, ⟨⟩⟩; rfl
    have h2 : iso.invTrans.vcomp Unit (iso.toTrans.vcomp Unit (c, ())) = (c, ()) :=
      iso.left_inv_v Unit (c, ())
    rw [h1] at h2
    exact (congrArg Prod.fst h2).symm
  let f : Bool × Bool → Bool := fun p => (iso.invTrans.vcomp Bool p).2
  have hf_inj : ∀ p q : Bool × Bool, f p = f q → p = q := by
    intro p q hfg
    have hpair : iso.invTrans.vcomp Bool p = iso.invTrans.vcomp Bool q := by
      apply Prod.ext
      · exact (huniq _).trans (huniq _).symm
      · exact hfg
    exact (iso.right_inv_v Bool p).symm.trans
      ((congrArg (iso.toTrans.vcomp Bool) hpair).trans (iso.right_inv_v Bool q))
  cases ha : f (false, false) <;> cases hb : f (false, true) <;> cases hc : f (true, false)
  · have := hf_inj (false, false) (false, true) (ha.trans hb.symm); injection this with _ h2; exact Bool.false_ne_true h2
  · have := hf_inj (false, false) (false, true) (ha.trans hb.symm); injection this with _ h2; exact Bool.false_ne_true h2
  · have := hf_inj (false, false) (true, false) (ha.trans hc.symm); injection this with h1 _; exact Bool.false_ne_true h1
  · have := hf_inj (false, true) (true, false) (hb.trans hc.symm); injection this with h1 _; exact Bool.false_ne_true h1
  · have := hf_inj (false, true) (true, false) (hb.trans hc.symm); injection this with h1 _; exact Bool.false_ne_true h1
  · have := hf_inj (false, false) (true, false) (ha.trans hc.symm); injection this with h1 _; exact Bool.false_ne_true h1
  · have := hf_inj (false, false) (false, true) (ha.trans hb.symm); injection this with _ h2; exact Bool.false_ne_true h2
  · have := hf_inj (false, false) (false, true) (ha.trans hb.symm); injection this with _ h2; exact Bool.false_ne_true h2

end OMA.P_mo_346247

open OMA.S_mo_346247 OMA.P_mo_346247 in
theorem OMA.solution : type_of% @OMA.S_mo_346247.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun D C F => ⟨totalDisplayIso D C F⟩
  · exact fun C Φ => ⟨displayTotalIso C Φ⟩
  · exact fun C D => ⟨embedFunctorEquiv C D, fun _ => rfl, fun _ _ _ => rfl⟩
  · exact fun C D F G => ⟨embedNatTransEquiv F G, fun _ => rfl⟩
  · exact ⟨embedTerminalIso⟩
  · exact fun C D => ⟨embedProdIso C D⟩
  · exact arrowCat_witness
  · exact quadEndo_not_in_image
