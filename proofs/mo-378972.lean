import OMAStatements.S_mo_378972

open OMA.S_mo_378972

namespace OMA.P_mo_378972

private theorem elHom_ext {F : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S}
    {p q : F.Obj × S} {f g : ElHom N p q}
    (hm : f.mor = g.mor) (he : HEq f.elem g.elem) : f = g := by
  cases f; cases g; dsimp only at hm he; subst hm; cases he; rfl

private theorem strictFunctorEq_refl {C D : SmallCat} (F : StrictFunctor C D) :
    StrictFunctorEq F F :=
  ⟨rfl, fun _ => HEq.rfl⟩

private theorem strictFunctorEq_symm {C D : SmallCat} {F G : StrictFunctor C D}
    (h : StrictFunctorEq F G) : StrictFunctorEq G F :=
  ⟨h.1.symm, fun f => (h.2 f).symm⟩

private theorem strictFunctorEq_trans {C D : SmallCat} {F G H : StrictFunctor C D}
    (h1 : StrictFunctorEq F G) (h2 : StrictFunctorEq G H) : StrictFunctorEq F H :=
  ⟨h1.1.trans h2.1, fun f => (h1.2 f).trans (h2.2 f)⟩

private theorem elHom_heq {F : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S}
    {p1 p2 q1 q2 : F.Obj × S} (hp : p1 = p2) (hq : q1 = q2)
    {f1 : ElHom N p1 q1} {f2 : ElHom N p2 q2}
    (hm : HEq f1.mor f2.mor) (he : HEq f1.elem f2.elem) : HEq f1 f2 := by
  subst hp
  subst hq
  exact heq_of_eq (elHom_ext (eq_of_heq hm) he)

private theorem coneEq_refl {F : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S} {C : SmallCat}
    (K : StrictPullbackCone N C) : ConeEq K K :=
  ⟨strictFunctorEq_refl K.R, rfl, fun _ => HEq.rfl⟩

private theorem coneEq_trans {F : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S} {C : SmallCat}
    {K1 K2 K3 : StrictPullbackCone N C}
    (h1 : ConeEq K1 K2) (h2 : ConeEq K2 K3) : ConeEq K1 K3 :=
  ⟨strictFunctorEq_trans h1.1 h2.1, h1.2.1.trans h2.2.1, fun u => (h1.2.2 u).trans (h2.2.2 u)⟩

private theorem coneEq_whisker_congr {F : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S}
    {C D : SmallCat} {K1 K2 : StrictPullbackCone N D}
    (h : ConeEq K1 K2) (G : StrictFunctor C D) :
    ConeEq (K1.whisker G) (K2.whisker G) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · funext a
    exact congrFun h.1.1 (G.obj a)
  · intro a b u
    exact h.1.2 (G.map u)
  · funext a
    exact congrFun h.2.1 (G.obj a)
  · intro a b u
    exact h.2.2 (G.map u)

/-- Part 1: The canonical cone `elCone N` on `catOfElements N` satisfies `IsStrictPullback`. -/
private theorem part1_elCone_isStrictPullback (F : SmallCat) (S : Type)
    (N : IdLaxSpanFunctor F S) :
    IsStrictPullback N (catOfElements N) (elCone N) := by
  intro C L
  let G : StrictFunctor C (catOfElements N) :=
    { obj := fun a => (L.R.obj a, L.pt a)
      map := fun u => ⟨L.R.map u, L.elem u, L.elem_src u, L.elem_tgt u⟩
      map_id := fun a => elHom_ext (L.R.map_id a) (L.elem_id a)
      map_comp := fun v u => elHom_ext (L.R.map_comp v u) (L.elem_comp v u) }
  refine ⟨G, coneEq_refl L, ?_⟩
  intro G' hG'
  have hObj : G'.obj = G.obj := by
    funext a
    exact Prod.ext (congrFun hG'.1.1 a) (congrFun hG'.2.1 a)
  refine ⟨hObj, ?_⟩
  intro a b u
  exact elHom_heq (congrFun hObj a) (congrFun hObj b) (hG'.1.2 u) (hG'.2.2 u)

/-- Part 2: 2-dimensional universal property for icons between cones. -/
private theorem part2_icon_up (F : SmallCat) (S : Type) (N : IdLaxSpanFunctor F S)
    (C : SmallCat) (K1 K2 : StrictPullbackCone N C)
    (G1 G2 : StrictFunctor C (catOfElements N))
    (h1 : ConeEq ((elCone N).whisker G1) K1)
    (h2 : ConeEq ((elCone N).whisker G2) K2)
    (ic : ConeIcon K1 K2) :
    StrictFunctorEq G1 G2 := by
  have hK : ConeEq K1 K2 := ⟨⟨ic.obj_eq, ic.mor_eq⟩, ic.pt_eq, ic.elem_eq⟩
  have h12 : ConeEq ((elCone N).whisker G1) K2 := coneEq_trans h1 hK
  obtain ⟨G0, _, huniq⟩ := part1_elCone_isStrictPullback F S N C K2
  exact strictFunctorEq_trans (huniq G1 h12) (strictFunctorEq_symm (huniq G2 h2))

/-- Part 3: Uniqueness of strict pullback up to strict isomorphism of categories. -/
private theorem part3_strict_iso (F : SmallCat) (S : Type) (N : IdLaxSpanFunctor F S)
    (FB : SmallCat) (KB : StrictPullbackCone N FB)
    (hPB : IsStrictPullback N FB KB) :
    ∃ iso : CatIso FB (catOfElements N),
      ConeEq ((elCone N).whisker iso.toFun) KB ∧
      ConeEq (KB.whisker iso.invFun) (elCone N) := by
  obtain ⟨toFun, hTo, _⟩ := part1_elCone_isStrictPullback F S N FB KB
  obtain ⟨invFun, hInv, _⟩ := hPB (catOfElements N) (elCone N)
  have hLeft : StrictFunctorEq (StrictFunctor.comp invFun toFun) (StrictFunctor.id FB) := by
    have hComp : ConeEq (KB.whisker (StrictFunctor.comp invFun toFun)) KB :=
      coneEq_trans (coneEq_whisker_congr hInv toFun) hTo
    have hId : ConeEq (KB.whisker (StrictFunctor.id FB)) KB := coneEq_refl KB
    obtain ⟨G0, _, huniq⟩ := hPB FB KB
    exact strictFunctorEq_trans (huniq _ hComp) (strictFunctorEq_symm (huniq _ hId))
  have hRight :
      StrictFunctorEq (StrictFunctor.comp toFun invFun) (StrictFunctor.id (catOfElements N)) := by
    have hComp : ConeEq ((elCone N).whisker (StrictFunctor.comp toFun invFun)) (elCone N) :=
      coneEq_trans (coneEq_whisker_congr hTo invFun) hInv
    have hId : ConeEq ((elCone N).whisker (StrictFunctor.id (catOfElements N))) (elCone N) :=
      coneEq_refl (elCone N)
    obtain ⟨G0, _, huniq⟩ := part1_elCone_isStrictPullback F S N (catOfElements N) (elCone N)
    exact strictFunctorEq_trans (huniq _ hComp) (strictFunctorEq_symm (huniq _ hId))
  exact ⟨⟨toFun, invFun, hLeft, hRight⟩, hTo, hInv⟩

/-- Terminal 1-object category used for the concrete witnesses. -/
private def unitCat : SmallCat where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Concrete identity-lax functor `unitCat → Span(Bool)` with a strictly non-invertible unitor:
    the summit is `Bool × Bool`, where `(x, false)` is the unit on `x` and `(x, true)` is a
    non-unit absorbing idempotent on `x`. -/
private def nonInvLaxFunctor : IdLaxSpanFunctor unitCat Bool where
  summit _ := Bool × Bool
  src e := e.1
  tgt e := e.1
  un _ x := (x, false)
  un_src _ _ := rfl
  un_tgt _ _ := rfl
  mcomp e1 e2 _ := (e1.1, e1.2 || e2.2)
  mcomp_src _ _ _ := rfl
  mcomp_tgt _ _ h := h
  mcomp_un_left := by
    intro _ _ _ ⟨_, _⟩
    exact HEq.rfl
  mcomp_un_right := by
    intro _ _ _ ⟨_, b⟩
    cases b <;> exact HEq.rfl
  mcomp_assoc := by
    intro _ _ _ _ _ _ _ ⟨_, b1⟩ ⟨_, b2⟩ ⟨_, b3⟩ _ _
    cases b1 <;> cases b2 <;> cases b3 <;> exact HEq.rfl

/-- Part 4: Concrete non-degenerate positive witness (non-invertible unitor) and
    negative witness (composition-preserving pre-cone violating `elem_id`). -/
private theorem part4_witnesses :
    ∃ (F : SmallCat) (S : Type) (N : IdLaxSpanFunctor F S)
      (a0 : F.Obj) (eExtra : N.summit (F.id a0)),
      (∀ x : S, N.un a0 x ≠ eExtra) ∧
      IsStrictPullback N (catOfElements N) (elCone N) ∧
      (∃ (C : SmallCat) (R : StrictFunctor C F) (pt : C.Obj → S)
          (elem : {a b : C.Obj} → (u : C.Hom a b) → N.summit (R.map u)) (c0 : C.Obj),
        (∀ {a b : C.Obj} (u : C.Hom a b), N.src (elem u) = pt a) ∧
        (∀ {a b : C.Obj} (u : C.Hom a b), N.tgt (elem u) = pt b) ∧
        (∀ {a b c : C.Obj} (v : C.Hom b c) (u : C.Hom a b)
            (h : N.tgt (elem u) = N.src (elem v)),
          HEq (elem (C.comp v u)) (N.mcomp (elem u) (elem v) h)) ∧
        (¬ HEq (elem (C.id c0)) (N.un (R.obj c0) (pt c0))) ∧
        (∀ G : StrictFunctor C (catOfElements N),
          ¬ (G.obj c0 = (R.obj c0, pt c0) ∧
             HEq (G.map (C.id c0)).elem (elem (C.id c0))))) := by
  refine ⟨unitCat, Bool, nonInvLaxFunctor, PUnit.unit, (false, true), ?_, ?_, ?_⟩
  · intro x hx
    exact Bool.false_ne_true (congrArg Prod.snd hx)
  · exact part1_elCone_isStrictPullback unitCat Bool nonInvLaxFunctor
  · refine ⟨unitCat, StrictFunctor.id unitCat, fun _ => false, fun _ => (false, true),
      PUnit.unit, fun _ => rfl, fun _ => rfl, fun _ _ _ => HEq.rfl, ?_, ?_⟩
    · intro h
      exact Bool.false_ne_true (congrArg Prod.snd (eq_of_heq h)).symm
    · intro G ⟨_, hElem⟩
      have hId : G.map (unitCat.id PUnit.unit) = (catOfElements nonInvLaxFunctor).id (G.obj PUnit.unit) :=
        G.map_id PUnit.unit
      have hEl1 : (G.map (unitCat.id PUnit.unit)).elem = ((G.obj PUnit.unit).2, false) :=
        congrArg ElHom.elem hId
      have hEl2 : (G.map (unitCat.id PUnit.unit)).elem = (false, true) :=
        eq_of_heq hElem
      have hEq : ((G.obj PUnit.unit).2, false) = (false, true) :=
        hEl1.symm.trans hEl2
      exact Bool.false_ne_true (congrArg Prod.snd hEq)

end OMA.P_mo_378972

theorem OMA.solution : type_of% @OMA.S_mo_378972.main :=
  ⟨OMA.P_mo_378972.part1_elCone_isStrictPullback,
   OMA.P_mo_378972.part2_icon_up,
   OMA.P_mo_378972.part3_strict_iso,
   OMA.P_mo_378972.part4_witnesses⟩
