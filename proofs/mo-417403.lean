import OMAStatements.S_mo_417403

namespace OMA.P_mo_417403

open OMA.S_mo_417403

-- ============================================================================
-- Basic Categorical Helpers for SSet
-- ============================================================================

private theorem sHom_ext {X Y : SSet} {f g : SSetHom X Y}
    (h : ∀ (n : Nat) (x : X.obj n), f.app n x = g.app n x) : f = g := by
  cases f; cases g
  congr
  funext n x
  exact h n x

private theorem sHom_app_eq {X Y : SSet} {f g : SSetHom X Y}
    (h : f = g) (n : Nat) (x : X.obj n) : f.app n x = g.app n x := by
  rw [h]

private theorem sComp_assoc {W X Y Z : SSet}
    (h : SSetHom Y Z) (g : SSetHom X Y) (f : SSetHom W X) :
    sComp h (sComp g f) = sComp (sComp h g) f := rfl

private theorem sId_comp {X Y : SSet} (f : SSetHom X Y) : sComp (sId Y) f = f := rfl

private theorem sComp_id {X Y : SSet} (f : SSetHom X Y) : sComp f (sId X) = f := rfl

private def sIsoRefl (X : SSet) : SSetIso X X where
  toHom := sId X
  invHom := sId X
  left_inv := rfl
  right_inv := rfl

private def sIsoSymm {X Y : SSet} (e : SSetIso X Y) : SSetIso Y X where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def sIsoTrans {X Y Z : SSet} (e₁ : SSetIso X Y) (e₂ : SSetIso Y Z) : SSetIso X Z where
  toHom := sComp e₂.toHom e₁.toHom
  invHom := sComp e₁.invHom e₂.invHom
  left_inv := by
    rw [sComp_assoc, ← sComp_assoc e₁.invHom e₂.invHom e₂.toHom, e₂.left_inv, sComp_id, e₁.left_inv]
  right_inv := by
    rw [sComp_assoc, ← sComp_assoc e₂.toHom e₁.toHom e₁.invHom, e₁.right_inv, sComp_id, e₂.right_inv]

private def arrowIsoSymm {A B A' B' : SSet} {f : SSetHom A B} {g : SSetHom A' B'}
    (e : ArrowIso f g) : ArrowIso g f where
  domIso := sIsoSymm e.domIso
  codIso := sIsoSymm e.codIso
  comm := by
    change sComp e.codIso.invHom g = sComp f e.domIso.invHom
    have h1 : sComp e.codIso.invHom g =
        sComp (sComp e.codIso.invHom (sComp g e.domIso.toHom)) e.domIso.invHom := by
      have hr : sComp g (sComp e.domIso.toHom e.domIso.invHom) = g := by
        rw [e.domIso.right_inv, sComp_id]
      exact (congrArg (sComp e.codIso.invHom) hr).symm
    have h2 : sComp (sComp e.codIso.invHom (sComp e.codIso.toHom f)) e.domIso.invHom =
        sComp f e.domIso.invHom := by
      have hl : sComp (sComp e.codIso.invHom e.codIso.toHom) f = f := by
        rw [e.codIso.left_inv, sId_comp]
      exact congrArg (fun m => sComp m e.domIso.invHom) hl
    exact h1.trans ((congrArg (fun m => sComp (sComp e.codIso.invHom m) e.domIso.invHom) e.comm.symm).trans h2)

private def arrowIsoTrans {A B A' B' A'' B'' : SSet}
    {f : SSetHom A B} {g : SSetHom A' B'} {h : SSetHom A'' B''}
    (e₁ : ArrowIso f g) (e₂ : ArrowIso g h) : ArrowIso f h where
  domIso := sIsoTrans e₁.domIso e₂.domIso
  codIso := sIsoTrans e₁.codIso e₂.codIso
  comm := by
    change sComp (sComp e₂.codIso.toHom e₁.codIso.toHom) f = sComp h (sComp e₂.domIso.toHom e₁.domIso.toHom)
    rw [← sComp_assoc, e₁.comm, sComp_assoc, e₂.comm, sComp_assoc]

private def sPullbackPair {Z X T S : SSet} {p : SSetHom X S} {f : SSetHom T S}
    (a : SSetHom Z X) (b : SSetHom Z T) (h : sComp p a = sComp f b) :
    SSetHom Z (sPullback p f) where
  app := fun n z => ⟨⟨a.app n z, b.app n z⟩, sHom_app_eq h n z⟩
  naturality := fun φ z => by
    apply Subtype.ext
    exact Prod.ext (a.naturality φ z) (b.naturality φ z)

private theorem sPullbackPair_fst {Z X T S : SSet} {p : SSetHom X S} {f : SSetHom T S}
    (a : SSetHom Z X) (b : SSetHom Z T) (h : sComp p a = sComp f b) :
    sComp (sPullbackFst p f) (sPullbackPair a b h) = a := rfl

private theorem sPullbackPair_snd {Z X T S : SSet} {p : SSetHom X S} {f : SSetHom T S}
    (a : SSetHom Z X) (b : SSetHom Z T) (h : sComp p a = sComp f b) :
    sComp (sPullbackSnd p f) (sPullbackPair a b h) = b := rfl

private theorem sPullback_hom_ext {Z X T S : SSet} {p : SSetHom X S} {f : SSetHom T S}
    {u v : SSetHom Z (sPullback p f)}
    (h1 : sComp (sPullbackFst p f) u = sComp (sPullbackFst p f) v)
    (h2 : sComp (sPullbackSnd p f) u = sComp (sPullbackSnd p f) v) : u = v := by
  apply sHom_ext; intro n z
  apply Subtype.ext
  exact Prod.ext (sHom_app_eq h1 n z) (sHom_app_eq h2 n z)

-- ============================================================================
-- Part 1a: Pullback of a Cartesian Fibration is a Cartesian Fibration
-- ============================================================================

private theorem isCartesianFibration_pullback {X S S' : SSet}
    (p : SSetHom X S) (g : SSetHom S' S) (hp : IsCartesianFibration p) :
    IsCartesianFibration (sPullbackSnd p g) := by
  constructor
  · intro n i hi0 hin u v hcomm
    have hcommX : sComp p (sComp (sPullbackFst p g) u) =
        sComp (sComp g v) (innerHornIncl n i hi0 hin) := by
      apply sHom_ext; intro m x
      have hu := (u.app m x).property
      have hv := sHom_app_eq hcomm m x
      exact hu.trans (congrArg (g.app m) hv)
    obtain ⟨lX, hlX_u, hlX_v⟩ := hp.1 n i hi0 hin (sComp (sPullbackFst p g) u) (sComp g v) hcommX
    refine ⟨sPullbackPair lX v hlX_v, ?_, sPullbackPair_snd lX v hlX_v⟩
    apply sPullback_hom_ext
    · exact hlX_u
    · exact hcomm.symm
  · intro e z₁ hz₁
    have hp0 : p.app 0 z₁.val.1 = S.map targetVertexMap (g.app 1 e) := by
      calc p.app 0 z₁.val.1 = g.app 0 z₁.val.2 := z₁.property
        _ = g.app 0 (S'.map targetVertexMap e) := congrArg (g.app 0) hz₁
        _ = S.map targetVertexMap (g.app 1 e) := g.naturality targetVertexMap e
    obtain ⟨e', hcart', htgt', hpe'⟩ := hp.2 (g.app 1 e) z₁.val.1 hp0
    refine ⟨⟨⟨e', e⟩, hpe'⟩, ?_, ?_, rfl⟩
    · intro n hn u v hcomm hlast
      have hcommX : sComp p (sComp (sPullbackFst p g) u) =
          sComp (sComp g v) (rightHornIncl n) := by
        apply sHom_ext; intro m x
        exact (u.app m x).property.trans (congrArg (g.app m) (sHom_app_eq hcomm m x))
      have hlastX : (sComp (sPullbackFst p g) u).app 1 _ = e' :=
        congrArg (fun z => z.val.1) hlast
      obtain ⟨lX, hlX_u, hlX_v⟩ :=
        hcart' n hn (sComp (sPullbackFst p g) u) (sComp g v) hcommX hlastX
      refine ⟨sPullbackPair lX v hlX_v, ?_, sPullbackPair_snd lX v hlX_v⟩
      apply sPullback_hom_ext
      · exact hlX_u
      · exact hcomm.symm
    · apply Subtype.ext
      exact Prod.ext htgt' hz₁.symm

-- ============================================================================
-- Part 1b: Pullback Pasting Law
-- ============================================================================

private def pullbackPastingIso {X S S' T : SSet}
    (p : SSetHom X S') (h : SSetHom S S') (f : SSetHom T S) :
    ArrowIso (sPullbackFst (sPullbackSnd p h) f) (sPullbackLift p h f) where
  domIso :=
    { toHom :=
        { app := fun n z =>
            ⟨⟨z.val.1.val.1, z.val.2⟩,
              z.val.1.property.trans (congrArg (h.app n) z.property)⟩
          naturality := fun _ _ => rfl }
      invHom :=
        { app := fun n z =>
            ⟨⟨⟨⟨z.val.1, f.app n z.val.2⟩, z.property⟩, z.val.2⟩, rfl⟩
          naturality := fun φ z => by
            apply Subtype.ext
            apply Prod.ext
            · apply Subtype.ext
              exact Prod.ext rfl (f.naturality φ z.val.2)
            · rfl }
      left_inv := by
        apply sHom_ext; intro n z
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          exact Prod.ext rfl z.property.symm
        · rfl
      right_inv := rfl }
  codIso := sIsoRefl (sPullback p h)
  comm := by
    apply sHom_ext; intro n z
    apply Subtype.ext
    exact Prod.ext rfl z.property

-- ============================================================================
-- Part 1d: Concrete Levelwise Colimits & Universality of Colimits in SSet
-- ============================================================================

private inductive ColimRel {J : Type} (D : Diag J) (n : Nat) :
    (Σ j : J, (D.obj j).obj n) → (Σ j : J, (D.obj j).obj n) → Prop
  | step {j k : J} (u : D.Hom j k) (y : (D.obj j).obj n) :
      ColimRel D n ⟨j, y⟩ ⟨k, (D.map u).app n y⟩

private def sColimit {J : Type} (D : Diag J) : SSet where
  obj := fun n => Quot (ColimRel D n)
  map := fun {m n} φ =>
    Quot.lift (fun jy => Quot.mk (ColimRel D m) ⟨jy.1, (D.obj jy.1).map φ jy.2⟩) (by
      intro a b hab
      cases hab with
      | step u y =>
        dsimp only
        rw [← (D.map u).naturality φ y]
        exact Quot.sound (ColimRel.step u ((D.obj _).map φ y)))
  map_id := fun n q => by
    induction q using Quot.ind with
    | _ jy =>
      cases jy with
      | mk j y =>
        exact congrArg (fun z => Quot.mk (ColimRel D n) ⟨j, z⟩) ((D.obj j).map_id n y)
  map_comp := fun g f q => by
    induction q using Quot.ind with
    | _ jy =>
      cases jy with
      | mk j y =>
        exact congrArg (fun z => Quot.mk (ColimRel D _) ⟨j, z⟩) ((D.obj j).map_comp g f y)

private def sColimitCocone {J : Type} (D : Diag J) : Cocone D (sColimit D) where
  leg := fun j =>
    { app := fun n y => Quot.mk (ColimRel D n) ⟨j, y⟩
      naturality := fun _ _ => rfl }
  comm := fun u => by
    apply sHom_ext; intro n y
    exact (Quot.sound (ColimRel.step u y)).symm

private theorem sColimit_isColimit {J : Type} (D : Diag J) :
    IsColimit D (sColimitCocone D) := by
  intro Z d
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact
      { app := fun n =>
          Quot.lift (fun jy => (d.leg jy.1).app n jy.2) (by
            intro a b hab
            cases hab with
            | step u y => exact (sHom_app_eq (d.comm u) n y).symm)
        naturality := fun φ q => by
          induction q using Quot.ind with
          | _ jy => exact (d.leg jy.1).naturality φ jy.2 }
  · intro j; rfl
  · intro w₁ w₂ h₁ h₂
    apply sHom_ext; intro n q
    induction q using Quot.ind with
    | _ jy => exact (sHom_app_eq (h₁ jy.1) n jy.2).trans (sHom_app_eq (h₂ jy.1) n jy.2).symm

private noncomputable def isoOfIsColimit {J : Type} (D : Diag J) {S : SSet}
    (c : Cocone D S) (hc : IsColimit D c) : SSetIso (sColimit D) S :=
  let h1 := (sColimit_isColimit D S c).1
  let h2 := (hc (sColimit D) (sColimitCocone D)).1
  { toHom := Classical.choose h1
    invHom := Classical.choose h2
    left_inv :=
      (sColimit_isColimit D (sColimit D) (sColimitCocone D)).2
        (sComp (Classical.choose h2) (Classical.choose h1)) (sId (sColimit D))
        (fun j => by
          rw [← sComp_assoc, Classical.choose_spec h1 j, Classical.choose_spec h2 j])
        (fun _ => rfl)
    right_inv :=
      (hc S c).2
        (sComp (Classical.choose h1) (Classical.choose h2)) (sId S)
        (fun j => by
          rw [← sComp_assoc, Classical.choose_spec h2 j, Classical.choose_spec h1 j])
        (fun _ => rfl) }

private theorem isoOfIsColimit_leg {J : Type} (D : Diag J) {S : SSet}
    (c : Cocone D S) (hc : IsColimit D c) (j : J) :
    sComp (isoOfIsColimit D c hc).toHom ((sColimitCocone D).leg j) = c.leg j :=
  Classical.choose_spec (sColimit_isColimit D S c).1 j

private theorem isoOfIsColimit_inv_leg {J : Type} (D : Diag J) {S : SSet}
    (c : Cocone D S) (hc : IsColimit D c) (j : J) :
    sComp (isoOfIsColimit D c hc).invHom (c.leg j) = (sColimitCocone D).leg j :=
  Classical.choose_spec (hc (sColimit D) (sColimitCocone D)).1 j

private theorem ndrec_arrow {α : Type} {a b : α} (eq : a = b) (x : α) {β : Type}
    (f : x = a → β) (h : x = b) :
    (Eq.ndrec (motive := fun q => x = q → β) f eq) h = f (h.trans eq.symm) := by
  cases eq; rfl

private theorem isColimit_pullback {J : Type} (D : Diag J) {S X : SSet}
    (c : Cocone D S) (p : SSetHom X S) (hc : IsColimit D c) :
    IsColimit (pullbackDiag D c p) (pullbackCocone D c p) := by
  let e := isoOfIsColimit D c hc
  have he_leg : ∀ j, sComp e.toHom ((sColimitCocone D).leg j) = c.leg j :=
    isoOfIsColimit_leg D c hc
  have he_inv : ∀ j, sComp e.invHom (c.leg j) = (sColimitCocone D).leg j :=
    isoOfIsColimit_inv_leg D c hc
  intro Z d
  let qx : ∀ (n : Nat), X.obj n → Quot (ColimRel D n) := fun n x => e.invHom.app n (p.app n x)
  let appW : ∀ (n : Nat) (x : X.obj n) (q : Quot (ColimRel D n)),
      qx n x = q → Z.obj n := fun n x q =>
    Quot.rec (motive := fun q => qx n x = q → Z.obj n)
      (fun jy hq =>
        have hpx : p.app n x = (c.leg jy.1).app n jy.2 := by
          have h1 := congrArg (e.toHom.app n) hq
          have h2 := sHom_app_eq e.right_inv n (p.app n x)
          have h3 := sHom_app_eq (he_leg jy.1) n jy.2
          exact h2.symm.trans (h1.trans h3)
        (d.leg jy.1).app n ⟨⟨x, jy.2⟩, hpx⟩)
      (by
        intro a b hab
        cases hab with
        | step u y =>
          funext hq
          rw [ndrec_arrow (Quot.sound (ColimRel.step u y)) (qx n x)]
          exact (sHom_app_eq (d.comm u) n ⟨⟨x, y⟩, _⟩).symm)
      q
  have happW_eq : ∀ (n : Nat) (x : X.obj n) (q₁ q₂ : Quot (ColimRel D n))
      (h1 : qx n x = q₁) (h2 : qx n x = q₂),
      appW n x q₁ h1 = appW n x q₂ h2 := by
    intro n x q₁ q₂ h1 h2; subst h1; subst h2; rfl
  let w : SSetHom X Z :=
    { app := fun n x => appW n x (qx n x) rfl
      naturality := fun {m n} φ x => by
        obtain ⟨⟨j, y⟩, hqy⟩ := Quot.exists_rep (e.invHom.app n (p.app n x))
        have hqy' : e.invHom.app n (p.app n x) = Quot.mk (ColimRel D n) ⟨j, y⟩ := hqy.symm
        have hpx : p.app n x = (c.leg j).app n y := by
          have h1 := congrArg (e.toHom.app n) hqy'
          have h2 := sHom_app_eq e.right_inv n (p.app n x)
          have h3 := sHom_app_eq (he_leg j) n y
          exact h2.symm.trans (h1.trans h3)
        have hqm : e.invHom.app m (p.app m (X.map φ x)) =
            Quot.mk (ColimRel D m) ⟨j, (D.obj j).map φ y⟩ := by
          rw [p.naturality, e.invHom.naturality, hqy']
          rfl
        rw [happW_eq m (X.map φ x) _ _ rfl hqm, happW_eq n x _ _ rfl hqy']
        exact (d.leg j).naturality φ ⟨⟨x, y⟩, hpx⟩ }
  refine ⟨⟨w, ?_⟩, ?_⟩
  · intro j
    apply sHom_ext; intro n z
    have hq : e.invHom.app n (p.app n z.val.1) = Quot.mk (ColimRel D n) ⟨j, z.val.2⟩ := by
      rw [z.property]
      exact sHom_app_eq (he_inv j) n z.val.2
    change appW n z.val.1 (qx n z.val.1) rfl = (d.leg j).app n z
    rw [happW_eq n z.val.1 _ _ rfl hq]
    rfl
  · intro w₁ w₂ h₁ h₂
    apply sHom_ext; intro n x
    obtain ⟨⟨j, y⟩, hqy⟩ := Quot.exists_rep (e.invHom.app n (p.app n x))
    have hpx : p.app n x = (c.leg j).app n y := by
      have ha := congrArg (e.toHom.app n) hqy.symm
      have hb := sHom_app_eq e.right_inv n (p.app n x)
      have hc' := sHom_app_eq (he_leg j) n y
      exact hb.symm.trans (ha.trans hc')
    exact (sHom_app_eq (h₁ j) n ⟨⟨x, y⟩, hpx⟩).trans (sHom_app_eq (h₂ j) n ⟨⟨x, y⟩, hpx⟩).symm

-- ============================================================================
-- Part 1c: Universality of Pushouts in SSet (via Span Colimit)
-- ============================================================================

private inductive SpanObj : Type
  | tl | tr | bl

private inductive SpanHom : SpanObj → SpanObj → Type
  | id (x : SpanObj) : SpanHom x x
  | top : SpanHom SpanObj.tl SpanObj.tr
  | left : SpanHom SpanObj.tl SpanObj.bl

private def spanDiag {T S T' : SSet} (f : SSetHom T S) (g : SSetHom T T') : Diag SpanObj where
  Hom := SpanHom
  obj := fun
    | SpanObj.tl => T
    | SpanObj.tr => T'
    | SpanObj.bl => S
  map := fun
    | SpanHom.id SpanObj.tl => sId T
    | SpanHom.id SpanObj.tr => sId T'
    | SpanHom.id SpanObj.bl => sId S
    | SpanHom.top => g
    | SpanHom.left => f

private def spanCocone {T S T' S' : SSet}
    (f : SSetHom T S) (g : SSetHom T T') (h : SSetHom S S') (F : SSetHom T' S')
    (hcomm : sComp h f = sComp F g) : Cocone (spanDiag f g) S' where
  leg := fun
    | SpanObj.tl => sComp h f
    | SpanObj.tr => F
    | SpanObj.bl => h
  comm := fun
    | SpanHom.id SpanObj.tl => rfl
    | SpanHom.id SpanObj.tr => rfl
    | SpanHom.id SpanObj.bl => rfl
    | SpanHom.top => hcomm.symm
    | SpanHom.left => rfl

private theorem isColimit_of_isPushout {T S T' S' : SSet}
    {f : SSetHom T S} {g : SSetHom T T'} {h : SSetHom S S'} {F : SSetHom T' S'}
    (hpo : IsPushoutSquare f g h F) :
    IsColimit (spanDiag f g) (spanCocone f g h F hpo.1) := by
  intro Z d
  have hsq : sComp (d.leg SpanObj.bl) f = sComp (d.leg SpanObj.tr) g :=
    (d.comm SpanHom.left).trans (d.comm SpanHom.top).symm
  obtain ⟨⟨w, hwF, hwh⟩, huniq⟩ := hpo.2 Z (d.leg SpanObj.tr) (d.leg SpanObj.bl) hsq
  refine ⟨⟨w, fun j => ?_⟩, fun w₁ w₂ h₁ h₂ => ?_⟩
  · cases j with
    | tl =>
      change sComp w (sComp h f) = d.leg SpanObj.tl
      rw [sComp_assoc, hwh]
      exact d.comm SpanHom.left
    | tr => exact hwF
    | bl => exact hwh
  · exact huniq w₁ w₂ (h₁ SpanObj.tr) (h₁ SpanObj.bl) (h₂ SpanObj.tr) (h₂ SpanObj.bl)

private theorem isPushoutSquare_pullback {T S T' S' X : SSet}
    {f : SSetHom T S} {g : SSetHom T T'} {h : SSetHom S S'} {F : SSetHom T' S'}
    (p : SSetHom X S') (hpo : IsPushoutSquare f g h F) :
    ∃ gX : SSetHom (sPullback p (sComp h f)) (sPullback p F),
      IsPushoutSquare (sPullbackLift p h f) gX (sPullbackFst p h) (sPullbackFst p F) := by
  let D := spanDiag f g
  let c := spanCocone f g h F hpo.1
  have hcol : IsColimit (pullbackDiag D c p) (pullbackCocone D c p) :=
    isColimit_pullback D c p (isColimit_of_isPushout hpo)
  let gX : SSetHom (sPullback p (sComp h f)) (sPullback p F) :=
    (pullbackDiag D c p).map SpanHom.top
  refine ⟨gX, rfl, ?_⟩
  intro Z u v hsq
  let d : Cocone (pullbackDiag D c p) Z :=
    { leg := fun
        | SpanObj.tl => sComp v (sPullbackLift p h f)
        | SpanObj.tr => u
        | SpanObj.bl => v
      comm := fun
        | SpanHom.id SpanObj.tl => rfl
        | SpanHom.id SpanObj.tr => rfl
        | SpanHom.id SpanObj.bl => rfl
        | SpanHom.top => hsq.symm
        | SpanHom.left => rfl }
  obtain ⟨⟨w, hw⟩, huniq⟩ := hcol Z d
  refine ⟨⟨w, hw SpanObj.tr, hw SpanObj.bl⟩, ?_⟩
  intro w₁ w₂ h1F h1h h2F h2h
  apply huniq w₁ w₂
  · intro j; cases j with
    | tl =>
      change sComp w₁ (sPullbackFst p (sComp h f)) = sComp v (sPullbackLift p h f)
      have hl : sPullbackFst p (sComp h f) = sComp (sPullbackFst p h) (sPullbackLift p h f) := rfl
      rw [hl, sComp_assoc, h1h]
    | tr => exact h1F
    | bl => exact h1h
  · intro j; cases j with
    | tl =>
      change sComp w₂ (sPullbackFst p (sComp h f)) = sComp v (sPullbackLift p h f)
      have hl : sPullbackFst p (sComp h f) = sComp (sPullbackFst p h) (sPullbackLift p h f) := rfl
      rw [hl, sComp_assoc, h2h]
    | tr => exact h2F
    | bl => exact h2h

-- ============================================================================
-- Part 2: Weak Saturation of LLP Classes & Inner Anodyne Properties
-- ============================================================================

private theorem hasLLP_iso {A B A' B' X S : SSet} {f : SSetHom A B} {g : SSetHom A' B'}
    {p : SSetHom X S} (e : ArrowIso f g) (hf : HasLLP f p) : HasLLP g p := by
  intro u v hcomm
  have hcomm' : sComp p (sComp u e.domIso.toHom) = sComp (sComp v e.codIso.toHom) f := by
    rw [sComp_assoc, hcomm, ← sComp_assoc, ← e.comm, sComp_assoc]
  obtain ⟨l, hl1, hl2⟩ := hf (sComp u e.domIso.toHom) (sComp v e.codIso.toHom) hcomm'
  refine ⟨sComp l e.codIso.invHom, ?_, ?_⟩
  · have hcomm_inv : sComp e.codIso.invHom g = sComp f e.domIso.invHom := (arrowIsoSymm e).comm
    rw [← sComp_assoc, hcomm_inv, sComp_assoc, hl1, ← sComp_assoc, e.domIso.right_inv, sComp_id]
  · rw [sComp_assoc, hl2, ← sComp_assoc, e.codIso.right_inv, sComp_id]

private theorem hasLLP_pushout {T S T' S' X Y : SSet}
    {f : SSetHom T S} {g : SSetHom T T'} {h : SSetHom S S'} {F : SSetHom T' S'}
    {p : SSetHom X Y} (hpo : IsPushoutSquare f g h F) (hf : HasLLP f p) : HasLLP F p := by
  intro u v hcomm
  have hcomm' : sComp p (sComp u g) = sComp (sComp v h) f := by
    rw [sComp_assoc, hcomm, ← sComp_assoc, ← hpo.1, sComp_assoc]
  obtain ⟨lS, hlS1, hlS2⟩ := hf (sComp u g) (sComp v h) hcomm'
  obtain ⟨⟨l, hlF, hlh⟩, _⟩ := hpo.2 X u lS hlS1
  refine ⟨l, hlF, ?_⟩
  exact (hpo.2 Y (sComp v F) (sComp v h) (by rw [← sComp_assoc, ← sComp_assoc, hpo.1])).2
    (sComp p l) v
    (by rw [← sComp_assoc, hlF, hcomm])
    (by rw [← sComp_assoc, hlh, hlS2])
    rfl rfl

private theorem hasLLP_retract {T' S' T S X Y : SSet}
    {F : SSetHom T' S'} {f : SSetHom T S} {p : SSetHom X Y}
    (hret : IsRetract F f) (hf : HasLLP f p) : HasLLP F p := by
  obtain ⟨iT, rT, iS, rS, hriT, hriS, hsq1, hsq2⟩ := hret
  intro u v hcomm
  have hcomm' : sComp p (sComp u rT) = sComp (sComp v rS) f := by
    rw [sComp_assoc, hcomm, ← sComp_assoc, hsq2, sComp_assoc]
  obtain ⟨l, hl1, hl2⟩ := hf (sComp u rT) (sComp v rS) hcomm'
  refine ⟨sComp l iS, ?_, ?_⟩
  · rw [← sComp_assoc, ← hsq1, sComp_assoc, hl1, ← sComp_assoc, hriT, sComp_id]
  · rw [sComp_assoc, hl2, ← sComp_assoc, hriS, sComp_id]

private theorem hasLLP_transfinite {A B X Y : SSet} {f : SSetHom A B} {p : SSetHom X Y}
    (htr : IsTransfiniteCompOf (fun {_ _} m => HasLLP m p) f) : HasLLP f p := by
  classical
  obtain ⟨D, c, eA, hcol, hbot_eq, hstep⟩ := htr
  intro u v hcomm
  -- Base lift at D.bot
  let u0 : SSetHom (D.obj D.bot) X := sComp u eA.invHom
  have hu0 : sComp p u0 = sComp v (c.leg D.bot) := by
    have h1 : sComp p u0 = sComp (sComp v f) eA.invHom := congrArg (fun m => sComp m eA.invHom) hcomm
    have h2 : sComp (sComp v f) eA.invHom = sComp v (sComp (c.leg D.bot) (sComp eA.toHom eA.invHom)) := by
      rw [← hbot_eq]; rfl
    exact h1.trans (h2.trans (congrArg (fun m => sComp v (sComp (c.leg D.bot) m)) eA.right_inv))
  -- Actually using `Option (SSetHom (D.obj β) X)` avoids ANY dummy element!
  let stepOpt : ∀ (β : D.I),
      (∀ (α : D.I), D.le α β ∧ α ≠ β → Option (SSetHom (D.obj α) X)) →
      Option (SSetHom (D.obj β) X) :=
    fun β rec =>
      if hbot : β = D.bot then
        some (hbot ▸ u0)
      else if hpred : ∃ α, IsPred D.le α β then
        let α := Classical.choose hpred
        have hα : IsPred D.le α β := Classical.choose_spec hpred
        match rec α hα.1 with
        | none => none
        | some lα =>
          if hlα : sComp p lα = sComp v (c.leg α) then
            have hsq : sComp p lα = sComp (sComp v (c.leg β)) (D.map hα.1.1) :=
              hlα.trans (congrArg (sComp v) (c.comm ⟨hα.1.1⟩).symm)
            some (Classical.choose (hstep α β hα lα (sComp v (c.leg β)) hsq))
          else none
      else
        if hgood : ∃ d : Cocone
            { Hom := fun a b : { α : D.I // D.le α β ∧ α ≠ β } => PLift (D.le a.val b.val)
              obj := fun a => D.obj a.val
              map := fun h => D.map h.down } X,
            ∀ a : { α : D.I // D.le α β ∧ α ≠ β }, rec a.val a.property = some (d.leg a) then
          let d := Classical.choose hgood
          some (Classical.choose ((D.limit_colim β hbot hpred X d).1))
        else none
  let liftOpt : ∀ β : D.I, Option (SSetHom (D.obj β) X) :=
    D.wo.wf.fix stepOpt
  have hspec : ∀ β : D.I,
      ∃ lβ : SSetHom (D.obj β) X,
        liftOpt β = some lβ ∧
        sComp p lβ = sComp v (c.leg β) ∧
        (∀ hbot : β = D.bot, lβ = hbot ▸ u0) ∧
        (∀ (α : D.I) (h : D.le α β), ∀ lα, liftOpt α = some lα → sComp lβ (D.map h) = lα) := by
    intro β
    refine D.wo.wf.induction (C := fun β =>
      ∃ lβ : SSetHom (D.obj β) X,
        liftOpt β = some lβ ∧
        sComp p lβ = sComp v (c.leg β) ∧
        (∀ hbot : β = D.bot, lβ = hbot ▸ u0) ∧
        (∀ (α : D.I) (h : D.le α β), ∀ lα, liftOpt α = some lα → sComp lβ (D.map h) = lα)) β ?_
    intro β ih
    have hfix : liftOpt β = stepOpt β (fun α h => liftOpt α) :=
      WellFounded.fix_eq D.wo.wf stepOpt β
    by_cases hbot : β = D.bot
    · refine ⟨hbot ▸ u0, ?_, ?_, fun _ => rfl, ?_⟩
      · rw [hfix]; simp [stepOpt, hbot]
      · subst hbot; exact hu0
      · intro α hα lα hlα
        have heq : α = β := D.wo.le_antisymm α β hα (hbot ▸ D.bot_le α)
        subst heq
        rw [D.map_id, sComp_id]
        rw [hfix] at hlα
        simp [stepOpt, hbot] at hlα
        exact hlα
    · by_cases hpred : ∃ α, IsPred D.le α β
      · let α := Classical.choose hpred
        have hα : IsPred D.le α β := Classical.choose_spec hpred
        obtain ⟨lα, hlα_eq, hlα_p, _, hlα_comp⟩ := ih α hα.1
        have hsq : sComp p lα = sComp (sComp v (c.leg β)) (D.map hα.1.1) :=
          hlα_p.trans (congrArg (sComp v) (c.comm ⟨hα.1.1⟩).symm)
        let lβ := Classical.choose (hstep α β hα lα (sComp v (c.leg β)) hsq)
        have hlβ_spec := Classical.choose_spec (hstep α β hα lα (sComp v (c.leg β)) hsq)
        have hliftβ : liftOpt β = some lβ := by
          rw [hfix]
          dsimp only [stepOpt]
          rw [dif_neg hbot, dif_pos hpred]
          change (match liftOpt α with
            | none => none
            | some lα' =>
              if hlα' : sComp p lα' = sComp v (c.leg α) then
                some (Classical.choose (hstep α β hα lα' (sComp v (c.leg β)) (hlα'.trans (congrArg (sComp v) (c.comm ⟨hα.1.1⟩).symm))))
              else none) = some lβ
          rw [hlα_eq]
          dsimp only
          rw [dif_pos hlα_p]
        refine ⟨lβ, hliftβ, hlβ_spec.2, fun h => absurd h hbot, ?_⟩
        intro γ hγ lγ hlγ
        by_cases hγβ : γ = β
        · subst hγβ
          rw [hliftβ] at hlγ; rw [D.map_id, sComp_id]
          exact Option.some.inj hlγ
        · have hγα : D.le γ α := hα.2 γ ⟨hγ, hγβ⟩
          have hmap : D.map hγ = sComp (D.map hα.1.1) (D.map hγα) :=
            D.map_comp hγα hα.1.1
          exact (congrArg (sComp lβ) hmap).trans ((congrArg (fun m => sComp m (D.map hγα)) hlβ_spec.1).trans (hlα_comp γ hγα lγ hlγ))
      · -- Limit stage
        let limDiag : Diag { α : D.I // D.le α β ∧ α ≠ β } :=
          { Hom := fun a b => PLift (D.le a.val b.val)
            obj := fun a => D.obj a.val
            map := fun h => D.map h.down }
        let d : Cocone limDiag X :=
          { leg := fun a => Classical.choose (ih a.val a.property)
            comm := fun {a b} hab => by
              have hsp_b := Classical.choose_spec (ih b.val b.property)
              have hsp_a := Classical.choose_spec (ih a.val a.property)
              exact hsp_b.2.2.2 a.val hab.down _ hsp_a.1 }
        have hgood : ∃ d' : Cocone limDiag X,
            ∀ a : { α : D.I // D.le α β ∧ α ≠ β }, liftOpt a.val = some (d'.leg a) :=
          ⟨d, fun a => (Classical.choose_spec (ih a.val a.property)).1⟩
        let d' := Classical.choose hgood
        have hd'_spec : ∀ a : { α : D.I // D.le α β ∧ α ≠ β },
            liftOpt a.val = some (d'.leg a) := Classical.choose_spec hgood
        let lβ := Classical.choose ((D.limit_colim β hbot hpred X d').1)
        have hlβ_leg : ∀ a : { α : D.I // D.le α β ∧ α ≠ β },
            sComp lβ (D.map a.property.1) = d'.leg a :=
          Classical.choose_spec ((D.limit_colim β hbot hpred X d').1)
        have hliftβ : liftOpt β = some lβ := by
          rw [hfix]
          dsimp only [stepOpt]
          rw [dif_neg hbot, dif_neg hpred, dif_pos hgood]
        have hlβ_p : sComp p lβ = sComp v (c.leg β) := by
          let dv : Cocone limDiag Y :=
            { leg := fun a => sComp v (c.leg a.val)
              comm := fun {a b} hab => congrArg (sComp v) (c.comm ⟨hab.down⟩) }
          apply (D.limit_colim β hbot hpred Y dv).2 (sComp p lβ) (sComp v (c.leg β))
          · intro a
            change sComp (sComp p lβ) (D.map a.property.1) = sComp v (c.leg a.val)
            change sComp p (sComp lβ (D.map a.property.1)) = sComp v (c.leg a.val); rw [hlβ_leg a]
            obtain ⟨la, hla_eq, hla_p, _, _⟩ := ih a.val a.property
            have hda : d'.leg a = la := Option.some.inj ((hd'_spec a).symm.trans hla_eq)
            rw [hda, hla_p]
          · intro a
            exact congrArg (sComp v) (c.comm ⟨a.property.1⟩)
        refine ⟨lβ, hliftβ, hlβ_p, fun h => absurd h hbot, ?_⟩
        intro γ hγ lγ hlγ
        by_cases hγβ : γ = β
        · subst hγβ
          rw [hliftβ] at hlγ; rw [D.map_id, sComp_id]
          exact Option.some.inj hlγ
        · have h1 := hlβ_leg ⟨γ, hγ, hγβ⟩
          have h2 : d'.leg ⟨γ, hγ, hγβ⟩ = lγ :=
            Option.some.inj ((hd'_spec ⟨γ, hγ, hγβ⟩).symm.trans hlγ)
          exact h1.trans h2
  -- Assemble global cocone over D.toDiag
  let dX : Cocone D.toDiag X :=
    { leg := fun α => Classical.choose (hspec α)
      comm := fun {α β} h => by
        have hspβ := Classical.choose_spec (hspec β)
        have hspα := Classical.choose_spec (hspec α)
        exact hspβ.2.2.2 α h.down _ hspα.1 }
  obtain ⟨⟨l, hl⟩, _⟩ := hcol X dX
  refine ⟨l, ?_, ?_⟩
  · have hbot_l := hl D.bot
    have hsp0 := Classical.choose_spec (hspec D.bot)
    have hleg0 : dX.leg D.bot = u0 := hsp0.2.2.1 rfl
    have h1 : sComp l f = sComp u0 eA.toHom := by
      rw [← hbot_eq]
      exact congrArg (fun m => sComp m eA.toHom) (hbot_l.trans hleg0)
    exact h1.trans (by dsimp only [u0]; rw [← sComp_assoc, eA.left_inv, sComp_id])
  · let dY : Cocone D.toDiag Y :=
      { leg := fun α => sComp v (c.leg α)
        comm := fun h => congrArg (sComp v) (c.comm h) }
    apply (hcol Y dY).2 (sComp p l) v
    · intro α
      exact (congrArg (sComp p) (hl α)).trans (Classical.choose_spec (hspec α)).2.1
    · intro _; rfl

private theorem isWeaklySaturated_LLP (Fib : ∀ {X S : SSet}, SSetHom X S → Prop) :
    IsWeaklySaturated (LLP Fib) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B A' B' f g e hf X S p hp
    exact hasLLP_iso e (hf p hp)
  · intro T S T' S' f g h F hpo hf X Y p hp
    exact hasLLP_pushout hpo (hf p hp)
  · intro A B f htr X Y p hp
    obtain ⟨D, c, eA, hcol, hbot, hstep⟩ := htr
    exact hasLLP_transfinite ⟨D, c, eA, hcol, hbot, fun α β h => hstep α β h p hp⟩
  · intro T' S' T S F f hret hf X Y p hp
    exact hasLLP_retract hret (hf p hp)

-- Characterize IsMono as an LLP class (against coskBool k → terminal) so it is weakly saturated!

private def termSSet : SSet where
  obj := fun _ => Unit
  map := fun _ _ => ()
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

private def coskBool (k : Nat) : SSet where
  obj := fun m => SimplexHom k m → Bool
  map := fun φ g ψ => g (SimplexHom.comp φ ψ)
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

private def coskBoolProj (k : Nat) : SSetHom (coskBool k) termSSet where
  app := fun _ _ => ()
  naturality := fun _ _ => rfl

private def IsCoskBoolProj {X S : SSet} (p : SSetHom X S) : Prop :=
  ∃ (k : Nat) (_ : X = coskBool k) (_ : S = termSSet),
    HEq p (coskBoolProj k)

private theorem isMono_iff_LLP {A B : SSet} (f : SSetHom A B) :
    IsMono f ↔ LLP IsCoskBoolProj f := by
  classical
  constructor
  · intro hmono X S p hp
    rcases hp with ⟨k, rfl, rfl, hpeq⟩
    cases eq_of_heq hpeq
    intro u v _
    let α : A.obj k → Bool := fun a => u.app k a (SimplexHom.id k)
    let β : B.obj k → Bool := fun b =>
      if h : ∃ a : A.obj k, f.app k a = b then α (Classical.choose h) else false
    let l : SSetHom B (coskBool k) :=
      { app := fun m b ψ => β (B.map ψ b)
        naturality := fun _ _ => by
          funext ψ
          change β (B.map ψ (B.map _ _)) = β (B.map (SimplexHom.comp _ ψ) _)
          rw [B.map_comp] }
    refine ⟨l, ?_, by apply sHom_ext; intro _ _; rfl⟩
    apply sHom_ext; intro m a
    funext ψ
    dsimp only [sComp, l]
    rw [← f.naturality ψ a]
    have hex : ∃ a' : A.obj k, f.app k a' = f.app k (A.map ψ a) := ⟨A.map ψ a, rfl⟩
    have hβ : β (f.app k (A.map ψ a)) = α (A.map ψ a) := by
      dsimp only [β]
      rw [dif_pos hex]
      exact congrArg α (hmono k _ _ (Classical.choose_spec hex))
    rw [hβ]
    dsimp only [α]
    rw [u.naturality ψ a]
    rfl
  · intro hllp k a₁ a₂ hfa
    have hp : HasLLP f (coskBoolProj k) := hllp (coskBoolProj k) ⟨k, rfl, rfl, HEq.rfl⟩
    let α : A.obj k → Bool := fun a => if a = a₁ then true else false
    let u : SSetHom A (coskBool k) :=
      { app := fun m a ψ => α (A.map ψ a)
        naturality := fun _ _ => by
          funext ψ
          change α (A.map ψ (A.map _ _)) = α (A.map (SimplexHom.comp _ ψ) _)
          rw [A.map_comp] }
    let v : SSetHom B termSSet :=
      { app := fun _ _ => ()
        naturality := fun _ _ => rfl }
    obtain ⟨l, hl, _⟩ := hp u v (by apply sHom_ext; intro _ _; rfl)
    have h1 : α a₁ = l.app k (f.app k a₁) (SimplexHom.id k) := by
      have hu1 := congrFun (sHom_app_eq hl k a₁) (SimplexHom.id k)
      dsimp only [sComp, u] at hu1
      rw [A.map_id] at hu1
      exact hu1.symm
    have h2 : α a₂ = l.app k (f.app k a₂) (SimplexHom.id k) := by
      have hu2 := congrFun (sHom_app_eq hl k a₂) (SimplexHom.id k)
      dsimp only [sComp, u] at hu2
      rw [A.map_id] at hu2
      exact hu2.symm
    have hα1 : α a₁ = true := if_pos rfl
    have heq : α a₂ = true := h2.trans ((congrArg (fun b => l.app k b (SimplexHom.id k)) hfa.symm).trans (h1.symm.trans hα1))
    by_cases h : a₂ = a₁
    · exact h.symm
    · have hα2 : α a₂ = false := if_neg h
      exact absurd (hα2.symm.trans heq) (by decide)

private theorem innerHornIncl_mono (n i : Nat) (hi0 : 0 < i) (hin : i < n) :
    IsMono (innerHornIncl n i hi0 hin) := by
  intro m x y h
  exact Subtype.ext h

private theorem innerAnodyne_llp_and_mono {A B : SSet} {f : SSetHom A B}
    (hf : InnerAnodyne f) : LLP IsInnerFibration f ∧ IsMono f := by
  have hsat_fib := isWeaklySaturated_LLP IsInnerFibration
  have hsat_mono := isWeaklySaturated_LLP IsCoskBoolProj
  induction hf with
  | horn n i hi0 hin =>
    exact ⟨fun p hp => hp n i hi0 hin, innerHornIncl_mono n i hi0 hin⟩
  | iso e _ ih =>
    exact ⟨hsat_fib.1 e ih.1, (isMono_iff_LLP _).mpr (hsat_mono.1 e ((isMono_iff_LLP _).mp ih.2))⟩
  | pushout hpo _ ih =>
    exact ⟨hsat_fib.2.1 hpo ih.1,
      (isMono_iff_LLP _).mpr (hsat_mono.2.1 hpo ((isMono_iff_LLP _).mp ih.2))⟩
  | transfinite D c eA f hcol hbot _ ih =>
    exact ⟨hsat_fib.2.2.1 ⟨D, c, eA, hcol, hbot, fun α β h => (ih α β h).1⟩,
      (isMono_iff_LLP _).mpr
        (hsat_mono.2.2.1 ⟨D, c, eA, hcol, hbot, fun α β h => (isMono_iff_LLP _).mp (ih α β h).2⟩)⟩
  | retract hret _ ih =>
    exact ⟨hsat_fib.2.2.2 hret ih.1,
      (isMono_iff_LLP _).mpr (hsat_mono.2.2.2 hret ((isMono_iff_LLP _).mp ih.2))⟩

-- ============================================================================
-- Part 3: Closure of CartBaseChange W under Transfinite Comp, Pushout, Retract
-- ============================================================================

private theorem cartBaseChange_iso (W : ∀ {A B : SSet}, SSetHom A B → Prop)
    (hW : IsWeaklySaturated W) {A B A' B' : SSet} {f : SSetHom A B} {g : SSetHom A' B'}
    (e : ArrowIso f g) (hf : CartBaseChange W f) : CartBaseChange W g := by
  intro X p hp
  let pB : SSetHom (sPullback p e.codIso.toHom) B := sPullbackSnd p e.codIso.toHom
  have hpB : IsCartesianFibration pB := isCartesianFibration_pullback p e.codIso.toHom hp
  have hWf : W (sPullbackFst pB f) := hf pB hpB
  -- Build ArrowIso (sPullbackFst pB f) (sPullbackFst p g)
  let eDom : SSetIso (sPullback pB f) (sPullback p g) :=
    { toHom :=
        { app := fun n z =>
            ⟨⟨z.val.1.val.1, e.domIso.toHom.app n z.val.2⟩, by
              have h1 := z.val.1.property
              have h2 := congrArg (e.codIso.toHom.app n) z.property
              have h3 := sHom_app_eq e.comm n z.val.2
              exact h1.trans (h2.trans h3)⟩
          naturality := fun φ z => by
            apply Subtype.ext
            exact Prod.ext rfl (e.domIso.toHom.naturality φ z.val.2) }
      invHom :=
        { app := fun n z =>
            ⟨⟨⟨⟨z.val.1, e.codIso.invHom.app n (p.app n z.val.1)⟩,
                (sHom_app_eq e.codIso.right_inv n (p.app n z.val.1)).symm⟩,
              e.domIso.invHom.app n z.val.2⟩, by
              change e.codIso.invHom.app n (p.app n z.val.1) = f.app n (e.domIso.invHom.app n z.val.2)
              rw [z.property]
              exact sHom_app_eq (arrowIsoSymm e).comm n z.val.2⟩
          naturality := fun φ z => by
            apply Subtype.ext
            apply Prod.ext
            · apply Subtype.ext
              refine Prod.ext rfl ?_
              change e.codIso.invHom.app _ (p.app _ (X.map φ z.val.1)) = B.map φ (e.codIso.invHom.app _ (p.app _ z.val.1))
              rw [p.naturality, e.codIso.invHom.naturality]
            · exact e.domIso.invHom.naturality φ z.val.2 }
      left_inv := by
        apply sHom_ext; intro n z
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          refine Prod.ext rfl ?_
          change e.codIso.invHom.app n (p.app n z.val.1.val.1) = z.val.1.val.2
          rw [z.val.1.property]
          exact sHom_app_eq e.codIso.left_inv n z.val.1.val.2
        · exact sHom_app_eq e.domIso.left_inv n z.val.2
      right_inv := by
        apply sHom_ext; intro n z
        apply Subtype.ext
        exact Prod.ext rfl (sHom_app_eq e.domIso.right_inv n z.val.2) }
  let eCod : SSetIso (sPullback p e.codIso.toHom) X :=
    { toHom := sPullbackFst p e.codIso.toHom
      invHom :=
        { app := fun n x =>
            ⟨⟨x, e.codIso.invHom.app n (p.app n x)⟩,
              (sHom_app_eq e.codIso.right_inv n (p.app n x)).symm⟩
          naturality := fun φ x => by
            apply Subtype.ext
            refine Prod.ext rfl ?_
            change e.codIso.invHom.app _ (p.app _ (X.map φ x)) = B.map φ (e.codIso.invHom.app _ (p.app _ x))
            rw [p.naturality, e.codIso.invHom.naturality] }
      left_inv := by
        apply sHom_ext; intro n z
        apply Subtype.ext
        refine Prod.ext rfl ?_
        change e.codIso.invHom.app n (p.app n z.val.1) = z.val.2
        rw [z.property]
        exact sHom_app_eq e.codIso.left_inv n z.val.2
      right_inv := rfl }
  exact hW.1 ⟨eDom, eCod, rfl⟩ hWf

private theorem cartBaseChange_pushout (W : ∀ {A B : SSet}, SSetHom A B → Prop)
    (hW : IsWeaklySaturated W) {T S T' S' : SSet}
    {f : SSetHom T S} {g : SSetHom T T'} {h : SSetHom S S'} {F : SSetHom T' S'}
    (hpo : IsPushoutSquare f g h F) (hf : CartBaseChange W f) : CartBaseChange W F := by
  intro X p hp
  obtain ⟨gX, hpoX⟩ := isPushoutSquare_pullback p hpo
  have hpS : IsCartesianFibration (sPullbackSnd p h) := isCartesianFibration_pullback p h hp
  have hWf : W (sPullbackFst (sPullbackSnd p h) f) := hf (sPullbackSnd p h) hpS
  have hWlift : W (sPullbackLift p h f) := hW.1 (pullbackPastingIso p h f) hWf
  exact hW.2.1 hpoX hWlift

private theorem cartBaseChange_retract (W : ∀ {A B : SSet}, SSetHom A B → Prop)
    (hW : IsWeaklySaturated W) {T' S' T S : SSet}
    {F : SSetHom T' S'} {f : SSetHom T S}
    (hret : IsRetract F f) (hf : CartBaseChange W f) : CartBaseChange W F := by
  obtain ⟨iT, rT, iS, rS, hriT, hriS, hsq1, hsq2⟩ := hret
  intro X' p' hp'
  -- Key trick: pull p' back along the retraction rS : S → S'
  let X := sPullback p' rS
  let p : SSetHom X S := sPullbackSnd p' rS
  have hp : IsCartesianFibration p := isCartesianFibration_pullback p' rS hp'
  have hWf : W (sPullbackFst p f) := hf p hp
  -- Exhibit sPullbackFst p' F as a retract of sPullbackFst p f
  let iX : SSetHom X' X :=
    { app := fun n x' =>
        ⟨⟨x', iS.app n (p'.app n x')⟩,
          (sHom_app_eq hriS n (p'.app n x')).symm⟩
      naturality := fun φ x' => by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        change iS.app _ (p'.app _ (X'.map φ x')) = S.map φ (iS.app _ (p'.app _ x'))
        rw [p'.naturality, iS.naturality] }
  let rX : SSetHom X X' := sPullbackFst p' rS
  let iXT : SSetHom (sPullback p' F) (sPullback p f) :=
    { app := fun n z =>
        ⟨⟨⟨⟨z.val.1, iS.app n (F.app n z.val.2)⟩,
            z.property.trans (sHom_app_eq hriS n (F.app n z.val.2)).symm⟩,
          iT.app n z.val.2⟩,
          (sHom_app_eq hsq1 n z.val.2).symm⟩
      naturality := fun φ z => by
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          refine Prod.ext rfl ?_
          change iS.app _ (F.app _ (T'.map φ z.val.2)) = S.map φ (iS.app _ (F.app _ z.val.2))
          rw [F.naturality, iS.naturality]
        · exact iT.naturality φ z.val.2 }
  let rXT : SSetHom (sPullback p f) (sPullback p' F) :=
    { app := fun n z =>
        ⟨⟨z.val.1.val.1, rT.app n z.val.2⟩, by
          have h1 := z.val.1.property
          have h2 := congrArg (rS.app n) z.property
          have h3 := (sHom_app_eq hsq2 n z.val.2).symm
          exact h1.trans (h2.trans h3)⟩
      naturality := fun φ z => by
        apply Subtype.ext
        exact Prod.ext rfl (rT.naturality φ z.val.2) }
  have hretX : IsRetract (sPullbackFst p' F) (sPullbackFst p f) := by
    refine ⟨iXT, rXT, iX, rX, ?_, rfl, ?_, rfl⟩
    · apply sHom_ext; intro n z
      apply Subtype.ext
      exact Prod.ext rfl (sHom_app_eq hriT n z.val.2)
    · apply sHom_ext; intro n z
      apply Subtype.ext
      exact Prod.ext rfl (congrArg (iS.app n) z.property.symm)
  exact hW.2.2.2 hretX hWf

private theorem cartBaseChange_transfinite (W : ∀ {A B : SSet}, SSetHom A B → Prop)
    (hW : IsWeaklySaturated W) {A B : SSet} {f : SSetHom A B}
    (htr : IsTransfiniteCompOf (CartBaseChange W) f) : CartBaseChange W f := by
  obtain ⟨D, c, eA, hcol, hbot_eq, hstep⟩ := htr
  intro X p hp
  -- Pull back the entire TransfiniteDiag D along p : X → B
  let DX : TransfiniteDiag :=
    { I := D.I
      le := D.le
      wo := D.wo
      bot := D.bot
      bot_le := D.bot_le
      obj := fun α => sPullback p (c.leg α)
      map := fun {α β} h => (pullbackDiag D.toDiag c p).map ⟨h⟩
      map_id := fun α => by
        apply sHom_ext; intro n z
        apply Subtype.ext
        exact Prod.ext rfl (sHom_app_eq (D.map_id α) n z.val.2)
      map_comp := fun hab hbc => by
        apply sHom_ext; intro n z
        apply Subtype.ext
        exact Prod.ext rfl (sHom_app_eq (D.map_comp hab hbc) n z.val.2)
      limit_colim := fun β hbot hnopred => by
        -- Use universality of colimits on D.limit_colim β along sPullbackSnd p (c.leg β)
        let limD : Diag { α : D.I // D.le α β ∧ α ≠ β } :=
          { Hom := fun a b => PLift (D.le a.val b.val)
            obj := fun a => D.obj a.val
            map := fun h => D.map h.down }
        let limC : Cocone limD (D.obj β) :=
          { leg := fun a => D.map a.property.1
            comm := fun h => (D.map_comp h.down _).symm }
        have hcolβ := isColimit_pullback limD limC (sPullbackSnd p (c.leg β))
          (D.limit_colim β hbot hnopred)
        -- Transport along pullback pasting iso for each a < β
        intro Z d
        let d' : Cocone (pullbackDiag limD limC (sPullbackSnd p (c.leg β))) Z :=
          { leg := fun a =>
              sComp (d.leg a)
                { app := fun n z =>
                    ⟨⟨z.val.1.val.1, z.val.2⟩,
                      z.val.1.property.trans (congrArg ((c.leg β).app n) z.property |>.trans
                        (sHom_app_eq (c.comm ⟨a.property.1⟩) n z.val.2))⟩
                  naturality := fun _ _ => rfl }
            comm := fun {a b} hab => by
              apply sHom_ext; intro n z
              exact sHom_app_eq (d.comm hab) n ⟨⟨z.val.1.val.1, z.val.2⟩, _⟩ }
        obtain ⟨⟨w, hw⟩, huniq⟩ := hcolβ Z d'
        refine ⟨⟨w, fun a => ?_⟩, fun w₁ w₂ h₁ h₂ => ?_⟩
        · apply sHom_ext; intro n z
          have h1 := sHom_app_eq (hw a) n
            ⟨⟨⟨⟨z.val.1, (D.map a.property.1).app n z.val.2⟩,
                z.property.trans (sHom_app_eq (c.comm ⟨a.property.1⟩) n z.val.2).symm⟩,
              z.val.2⟩, rfl⟩
          exact h1
        · apply huniq w₁ w₂
          · intro a; apply sHom_ext; intro n z
            have hz : z.val.1 = ⟨⟨z.val.1.val.1, (D.map a.property.1).app n z.val.2⟩,
                z.val.1.property.trans (congrArg ((c.leg β).app n) z.property)⟩ := by
              apply Subtype.ext; exact Prod.ext rfl z.property
            change w₁.app n z.val.1 = _
            rw [hz]
            exact sHom_app_eq (h₁ a) n ⟨⟨z.val.1.val.1, z.val.2⟩, _⟩
          · intro a; apply sHom_ext; intro n z
            have hz : z.val.1 = ⟨⟨z.val.1.val.1, (D.map a.property.1).app n z.val.2⟩,
                z.val.1.property.trans (congrArg ((c.leg β).app n) z.property)⟩ := by
              apply Subtype.ext; exact Prod.ext rfl z.property
            change w₂.app n z.val.1 = _
            rw [hz]
            exact sHom_app_eq (h₂ a) n ⟨⟨z.val.1.val.1, z.val.2⟩, _⟩ }
  let cX : Cocone DX.toDiag X := pullbackCocone D.toDiag c p
  have hcolX : IsColimit DX.toDiag cX := isColimit_pullback D.toDiag c p hcol
  let eAX : SSetIso (sPullback p f) (DX.obj DX.bot) :=
    { toHom :=
        { app := fun n z =>
            ⟨⟨z.val.1, eA.toHom.app n z.val.2⟩,
              z.property.trans (sHom_app_eq hbot_eq.symm n z.val.2)⟩
          naturality := fun φ z => by
            apply Subtype.ext
            exact Prod.ext rfl (eA.toHom.naturality φ z.val.2) }
      invHom :=
        { app := fun n z =>
            ⟨⟨z.val.1, eA.invHom.app n z.val.2⟩, by
              rw [z.property, ← hbot_eq]
              change (c.leg D.bot).app n z.val.2 = (c.leg D.bot).app n ((sComp eA.toHom eA.invHom).app n z.val.2)
              rw [sHom_app_eq eA.right_inv n z.val.2]; rfl⟩
          naturality := fun φ z => by
            apply Subtype.ext
            exact Prod.ext rfl (eA.invHom.naturality φ z.val.2) }
      left_inv := by
        apply sHom_ext; intro n z
        apply Subtype.ext
        exact Prod.ext rfl (sHom_app_eq eA.left_inv n z.val.2)
      right_inv := by
        apply sHom_ext; intro n z
        apply Subtype.ext
        exact Prod.ext rfl (sHom_app_eq eA.right_inv n z.val.2) }
  have hstepX : ∀ (α β : DX.I) (h : IsPred DX.le α β), W (DX.map h.1.1) := by
    intro α β h
    have hpβ : IsCartesianFibration (sPullbackSnd p (c.leg β)) :=
      isCartesianFibration_pullback p (c.leg β) hp
    have hWαβ : W (sPullbackFst (sPullbackSnd p (c.leg β)) (D.map h.1.1)) :=
      hstep α β h (sPullbackSnd p (c.leg β)) hpβ
    -- ArrowIso between sPullbackFst (sPullbackSnd p (c.leg β)) (D.map h.1.1) and DX.map h.1.1
    let eStep : ArrowIso (sPullbackFst (sPullbackSnd p (c.leg β)) (D.map h.1.1)) (DX.map h.1.1) :=
      { domIso :=
          { toHom :=
              { app := fun n z =>
                  ⟨⟨z.val.1.val.1, z.val.2⟩,
                    z.val.1.property.trans ((congrArg ((c.leg β).app n) z.property).trans
                      (sHom_app_eq (c.comm ⟨h.1.1⟩) n z.val.2))⟩
                naturality := fun _ _ => rfl }
            invHom :=
              { app := fun n z =>
                  ⟨⟨⟨⟨z.val.1, (D.map h.1.1).app n z.val.2⟩,
                      z.property.trans (sHom_app_eq (c.comm ⟨h.1.1⟩) n z.val.2).symm⟩,
                    z.val.2⟩, rfl⟩
                naturality := fun φ z => by
                  apply Subtype.ext
                  apply Prod.ext
                  · apply Subtype.ext
                    exact Prod.ext rfl ((D.map h.1.1).naturality φ z.val.2)
                  · rfl }
            left_inv := by
              apply sHom_ext; intro n z
              apply Subtype.ext
              apply Prod.ext
              · apply Subtype.ext
                exact Prod.ext rfl z.property.symm
              · rfl
            right_inv := rfl }
        codIso := sIsoRefl (sPullback p (c.leg β))
        comm := by
          apply sHom_ext; intro n z
          apply Subtype.ext
          exact Prod.ext rfl z.property }
    exact hW.1 eStep hWαβ
  exact hW.2.2.1 ⟨DX, cX, eAX, hcolX, rfl, hstepX⟩

-- ============================================================================
-- Part 4: Full Reduction from Inner Anodyne Morphisms to Inner Horn Inclusions
-- ============================================================================

private theorem cartBaseChange_reduction (W : ∀ {A B : SSet}, SSetHom A B → Prop)
    (hW : IsWeaklySaturated W)
    (hhorns : ∀ (n i : Nat) (hi0 : 0 < i) (hin : i < n),
      CartBaseChange W (innerHornIncl n i hi0 hin))
    {T S : SSet} {f : SSetHom T S} (hf : InnerAnodyne f) :
    CartBaseChange W f := by
  induction hf with
  | horn n i hi0 hin => exact hhorns n i hi0 hin
  | iso e _ ih => exact cartBaseChange_iso W hW e ih
  | pushout hpo _ ih => exact cartBaseChange_pushout W hW hpo ih
  | transfinite D c eA f hcol hbot _ ih =>
    exact cartBaseChange_transfinite W hW ⟨D, c, eA, hcol, hbot, ih⟩
  | retract hret _ ih => exact cartBaseChange_retract W hW hret ih

end OMA.P_mo_417403

theorem OMA.solution : type_of% @OMA.S_mo_417403.main :=
  ⟨⟨fun p g hp => OMA.P_mo_417403.isCartesianFibration_pullback p g hp,
    fun p h f => ⟨OMA.P_mo_417403.pullbackPastingIso p h f⟩,
    fun p hpo => OMA.P_mo_417403.isPushoutSquare_pullback p hpo,
    fun {_} D {_ _} c p hc => OMA.P_mo_417403.isColimit_pullback D c p hc⟩,
   ⟨OMA.P_mo_417403.isWeaklySaturated_LLP,
    fun hf => OMA.P_mo_417403.innerAnodyne_llp_and_mono hf⟩,
   fun W hW =>
    ⟨OMA.P_mo_417403.cartBaseChange_transfinite W hW,
     OMA.P_mo_417403.cartBaseChange_pushout W hW,
     OMA.P_mo_417403.cartBaseChange_retract W hW⟩,
   fun W hW hhorns {_ _ _} hf => OMA.P_mo_417403.cartBaseChange_reduction W hW hhorns hf⟩
