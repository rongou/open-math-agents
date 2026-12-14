import Mathlib.Logic.Basic

namespace OMA.S_mo_317101

/-!
# Espace Étalé and Sheafification for Presheaves Valued in an Arbitrary Category

This file formalizes the mathematical resolution of MathOverflow 317101
(*How to construct the espace étalé (space of sections) for an arbitrary category?*):

1. **Classical Set-valued Lazard–Godement Equivalence**: For any topological space `X`,
   the étalé space functor `Et : PSh(X, Set) → Et(X)` and the sheaf-of-sections functor
   `Gamma : Et(X) → Sh(X, Set)` satisfy `Gamma ∘ ι = sectFunctor`, `Gamma` is an
   equivalence of categories `Et(X) ≃ Sh(X, Set)`, and `Gamma ∘ Et` computes sheafification.
2. **Arbitrary-Category Representable Étalé Space**: For an arbitrary locally small
   category `C` (with no limit or colimit assumptions), the category `Sh(X, C)` of
   `C`-valued sheaves is equivalent to the category `RepEtCat X C` of contravariant
   functors `Φ : Cᵒᵖ → Et(X)` whose section functors `T ↦ Γ(U, Φ(T))` are representable in `C`.
3. **Concrete Algebraic Lifting (`AbCat`)**: For `C = AbCat` (abelian groups), the
   Set-valued étalé space sections of `abForget ∘ F` inherit a canonical abelian group
   structure yielding the `AbCat`-valued sheafification of `F`.
4. **Obstruction for General Categories (`FinSetCat`)**: Even for a concrete category
   with all finite limits and finite colimits (`FinSetCat`), the constant 2-element
   presheaf on the discrete space `ℕ` admits no sheafification in `FinSetCat`.
-/

/-- A universe-polymorphic category with objects in `Type u` and morphisms in `Type v`. -/
structure Cat.{v} where
  Obj : Type 1
  Hom : Obj → Obj → Type v
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom Y Z) (g : Hom X Y) (h : Hom W X),
    comp (comp f g) h = comp f (comp g h)

/-- A covariant functor between categories. -/
structure Functor.{v₁, v₂} (C : Cat.{v₁}) (D : Cat.{v₂}) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom Y Z) (g : C.Hom X Y),
    map (C.comp f g) = D.comp (map f) (map g)

/-- The identity functor on a category. -/
def idFunctor.{v} (C : Cat.{v}) : Functor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors (`F` followed by `G`). -/
def compFunctor.{v₁, v₂, v₃}
    {C : Cat.{v₁}} {D : Cat.{v₂}} {E : Cat.{v₃}}
    (F : Functor C D) (G : Functor D E) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := (congrArg G.map (F.map_id X)).trans (G.map_id (F.obj X))
  map_comp f g := (congrArg G.map (F.map_comp f g)).trans (G.map_comp (F.map f) (F.map g))

/-- A natural transformation between two functors. -/
structure NatTrans.{v₁, v₂} {C : Cat.{v₁}} {D : Cat.{v₂}}
    (F G : Functor C D) where
  app : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (app Y) (F.map f) = D.comp (G.map f) (app X)

/-- A natural isomorphism between two functors. -/
structure NatIso.{v₁, v₂} {C : Cat.{v₁}} {D : Cat.{v₂}}
    (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : ∀ X : C.Obj, D.comp (inv.app X) (hom.app X) = D.id (F.obj X)
  inv_hom : ∀ X : C.Obj, D.comp (hom.app X) (inv.app X) = D.id (G.obj X)

/-- An equivalence of categories witnessed by a quasi-inverse and unit/counit natural isos. -/
structure IsEquiv.{v₁, v₂} {C : Cat.{v₁}} {D : Cat.{v₂}}
    (F : Functor C D) where
  invFun : Functor D C
  unitIso : NatIso (idFunctor C) (compFunctor F invFun)
  counitIso : NatIso (compFunctor invFun F) (idFunctor D)

/-- The category of small sets (`Type 0`). -/
def SetCat : Cat.{0} where
  Obj := Type 0
  Hom X Y := X → Y
  id _ x := x
  comp f g x := f (g x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- A small abelian group. -/
structure AbGrp where
  Carrier : Type 0
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add : ∀ a, add (neg a) a = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- The category of small abelian groups. -/
def AbCat : Cat.{0} where
  Obj := AbGrp
  Hom A B := AbHom A B
  id _ := { toFun := fun x => x, map_add := fun _ _ => rfl }
  comp f g :=
    { toFun := fun x => f.toFun (g.toFun x)
      map_add := fun x y => (congrArg f.toFun (g.map_add x y)).trans (f.map_add _ _) }
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The forgetful functor from abelian groups to sets. -/
def abForget : Functor AbCat SetCat where
  obj A := A.Carrier
  map f := f.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A finite set presented via an explicit bijection with `Fin size`. -/
structure FinSetObj where
  Carrier : Type 0
  size : Nat
  toFin : Carrier → Fin size
  ofFin : Fin size → Carrier
  left_inv : ∀ x, ofFin (toFin x) = x
  right_inv : ∀ i, toFin (ofFin i) = i

/-- The category of finite sets. -/
def FinSetCat : Cat.{0} where
  Obj := FinSetObj
  Hom A B := A.Carrier → B.Carrier
  id _ x := x
  comp f g x := f (g x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- A topological space. -/
structure TopSpace where
  Carrier : Type 0
  IsOpen : (Carrier → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ {U V}, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ {I : Type 0} (S : I → Carrier → Prop),
    (∀ i, IsOpen (S i)) → IsOpen (fun x => ∃ i, S i x)

/-- An open subset of a topological space. -/
structure OpenSet (X : TopSpace) where
  mem : X.Carrier → Prop
  isOpen : X.IsOpen mem

/-- Inclusion of open subsets `V ⊆ U`. -/
def OpenSubset {X : TopSpace} (V U : OpenSet X) : Prop :=
  ∀ x, V.mem x → U.mem x

/-- Binary intersection of open subsets. -/
def openInter {X : TopSpace} (U V : OpenSet X) : OpenSet X where
  mem x := U.mem x ∧ V.mem x
  isOpen := X.isOpen_inter U.isOpen V.isOpen

/-- An open cover of an open set `U`. -/
structure OpenCover {X : TopSpace} (U : OpenSet X) where
  Idx : Type 0
  sets : Idx → OpenSet X
  sub : ∀ i, OpenSubset (sets i) U
  cover : ∀ x, U.mem x → ∃ i, (sets i).mem x

/-- A presheaf on `X` valued in an arbitrary locally small category `C`. -/
structure Presheaf (X : TopSpace) (C : Cat.{0}) where
  obj : OpenSet X → C.Obj
  res : {U V : OpenSet X} → OpenSubset V U → C.Hom (obj U) (obj V)
  res_id : ∀ U, res (fun _ h => h) = C.id (obj U)
  res_comp : ∀ {U V W : OpenSet X} (hVW : OpenSubset W V) (hUV : OpenSubset V U),
    res (fun x h => hUV x (hVW x h)) = C.comp (res hVW) (res hUV)

/-- A morphism of `C`-valued presheaves on `X`. -/
structure PresheafHom {X : TopSpace} {C : Cat.{0}} (F G : Presheaf X C) where
  app : (U : OpenSet X) → C.Hom (F.obj U) (G.obj U)
  nat : ∀ {U V : OpenSet X} (h : OpenSubset V U),
    C.comp (G.res h) (app U) = C.comp (app V) (F.res h)

/-- Post-composition of a presheaf with a functor `Φ : C → D`. -/
def compPresheaf {X : TopSpace} {C D : Cat.{0}} (Φ : Functor C D) (F : Presheaf X C) :
    Presheaf X D where
  obj U := Φ.obj (F.obj U)
  res h := Φ.map (F.res h)
  res_id U := (congrArg Φ.map (F.res_id U)).trans (Φ.map_id (F.obj U))
  res_comp hVW hUV := (congrArg Φ.map (F.res_comp hVW hUV)).trans (Φ.map_comp _ _)

/-- The category of `C`-valued presheaves on `X`. -/
def PshCat (X : TopSpace) (C : Cat.{0}) : Cat.{0} where
  Obj := Presheaf X C
  Hom F G := PresheafHom F G
  id F :=
    { app := fun U => C.id (F.obj U)
      nat := fun h => (C.comp_id _).trans (C.id_comp _).symm }
  comp f g :=
    { app := fun U => C.comp (f.app U) (g.app U)
      nat := fun h =>
        (C.comp_assoc _ _ _).symm.trans
          ((congrArg (fun k => C.comp k (g.app _)) (f.nat h)).trans
            ((C.comp_assoc _ _ _).trans
              ((congrArg (C.comp (f.app _)) (g.nat h)).trans
                (C.comp_assoc _ _ _).symm))) }
  id_comp f := by
    cases f
    congr 1
    funext U
    exact C.id_comp _
  comp_id f := by
    cases f
    congr 1
    funext U
    exact C.comp_id _
  comp_assoc f g h := by
    cases f; cases g; cases h
    congr 1
    funext U
    exact C.comp_assoc _ _ _

/-- Matching-family condition for a cone over an open cover in an arbitrary category `C`. -/
def IsMatchingFamily {X : TopSpace} {C : Cat.{0}} (F : Presheaf X C)
    {U : OpenSet X} (cov : OpenCover U) (T : C.Obj)
    (g : (i : cov.Idx) → C.Hom T (F.obj (cov.sets i))) : Prop :=
  ∀ i j : cov.Idx,
    C.comp (F.res (U := cov.sets i) (V := openInter (cov.sets i) (cov.sets j)) (fun _ h => h.1)) (g i) =
      C.comp (F.res (U := cov.sets j) (V := openInter (cov.sets i) (cov.sets j)) (fun _ h => h.2)) (g j)

/-- Universal sheaf condition for a `C`-valued presheaf (valid without assuming limits in `C`). -/
def IsSheaf {X : TopSpace} {C : Cat.{0}} (F : Presheaf X C) : Prop :=
  ∀ (U : OpenSet X) (cov : OpenCover U) (T : C.Obj)
    (g : (i : cov.Idx) → C.Hom T (F.obj (cov.sets i))),
    IsMatchingFamily F cov T g →
      ∃ s : C.Hom T (F.obj U),
        (∀ i : cov.Idx, C.comp (F.res (cov.sub i)) s = g i) ∧
        (∀ s' : C.Hom T (F.obj U), (∀ i : cov.Idx, C.comp (F.res (cov.sub i)) s' = g i) → s' = s)

/-- A `C`-valued sheaf on `X`. -/
structure Sheaf (X : TopSpace) (C : Cat.{0}) where
  psh : Presheaf X C
  isSheaf : IsSheaf psh

/-- The full subcategory of `C`-valued sheaves on `X`. -/
def ShCat (X : TopSpace) (C : Cat.{0}) : Cat.{0} where
  Obj := Sheaf X C
  Hom F G := PresheafHom F.psh G.psh
  id F := (PshCat X C).id F.psh
  comp f g := (PshCat X C).comp f g
  id_comp f := (PshCat X C).id_comp f
  comp_id f := (PshCat X C).comp_id f
  comp_assoc f g h := (PshCat X C).comp_assoc f g h

/-- The inclusion functor `Sh(X, C) ↪ PSh(X, C)`. -/
def shInclusion (X : TopSpace) (C : Cat.{0}) : Functor (ShCat X C) (PshCat X C) where
  obj F := F.psh
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Universal property of sheafification for a `C`-valued presheaf `F`. -/
def IsSheafification {X : TopSpace} {C : Cat.{0}}
    (F : Presheaf X C) (G : Sheaf X C) (eta : PresheafHom F G.psh) : Prop :=
  ∀ (H : Sheaf X C) (f : PresheafHom F H.psh),
    ∃ u : PresheafHom G.psh H.psh,
      (∀ U : OpenSet X, C.comp (u.app U) (eta.app U) = f.app U) ∧
      (∀ u' : PresheafHom G.psh H.psh,
        (∀ U : OpenSet X, C.comp (u'.app U) (eta.app U) = f.app U) → u' = u)

/-- A continuous local section of `π : E → X` over an open set `U ⊆ X`. -/
structure LocalSection {X : TopSpace} (E : TopSpace) (pi : E.Carrier → X.Carrier)
    (U : OpenSet X) where
  toFun : (x : X.Carrier) → U.mem x → E.Carrier
  is_sect : ∀ x hx, pi (toFun x hx) = x
  cont : ∀ V : OpenSet E, X.IsOpen (fun x => ∃ hx : U.mem x, V.mem (toFun x hx))

/-- An étalé space (local homeomorphism) over `X`. -/
structure EtSpace (X : TopSpace) where
  space : TopSpace
  pi : space.Carrier → X.Carrier
  pi_cont : ∀ U : OpenSet X, space.IsOpen (fun e => U.mem (pi e))
  local_homeo : ∀ e : space.Carrier,
    ∃ (U : OpenSet X) (s : LocalSection space pi U) (hx : U.mem (pi e)),
      s.toFun (pi e) hx = e ∧
      space.IsOpen (fun y => ∃ hy : U.mem (pi y), s.toFun (pi y) hy = y)

/-- A morphism of étalé spaces over `X`. -/
structure EtHom {X : TopSpace} (E₁ E₂ : EtSpace X) where
  toFun : E₁.space.Carrier → E₂.space.Carrier
  over : ∀ e, E₂.pi (toFun e) = E₁.pi e
  cont : ∀ V : OpenSet E₂.space, E₁.space.IsOpen (fun e => V.mem (toFun e))

/-- The category of étalé spaces over `X`. -/
def EtCat (X : TopSpace) : Cat.{0} where
  Obj := EtSpace X
  Hom E₁ E₂ := EtHom E₁ E₂
  id _ :=
    { toFun := fun e => e
      over := fun _ => rfl
      cont := fun V => V.isOpen }
  comp f g :=
    { toFun := fun e => f.toFun (g.toFun e)
      over := fun e => (f.over (g.toFun e)).trans (g.over e)
      cont := fun V => g.cont ⟨fun e => V.mem (f.toFun e), f.cont V⟩ }
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The presheaf of continuous local sections of an étalé space over `X`. -/
def sectPresheaf {X : TopSpace} (E : EtSpace X) : Presheaf X SetCat where
  obj U := LocalSection E.space E.pi U
  res {U V} h s :=
    { toFun := fun x hx => s.toFun x (h x hx)
      is_sect := fun x hx => s.is_sect x (h x hx)
      cont := fun W => by
        have h1 : X.IsOpen (fun x => V.mem x ∧ ∃ hx : U.mem x, W.mem (s.toFun x hx)) :=
          X.isOpen_inter V.isOpen (s.cont W)
        have heq : (fun x => V.mem x ∧ ∃ hx : U.mem x, W.mem (s.toFun x hx)) =
            (fun x => ∃ hx : V.mem x, W.mem (s.toFun x (h x hx))) := by
          funext x
          exact propext ⟨fun ⟨hv, _, hw⟩ => ⟨hv, hw⟩, fun ⟨hv, hw⟩ => ⟨hv, h x hv, hw⟩⟩
        exact heq ▸ h1 }
  res_id _ := rfl
  res_comp _ _ := rfl

/-- The section functor `Et(X) → PSh(X, Set)`. -/
def sectFunctor (X : TopSpace) : Functor (EtCat X) (PshCat X SetCat) where
  obj E := sectPresheaf E
  map f :=
    { app := fun _ s =>
        { toFun := fun x hx => f.toFun (s.toFun x hx)
          is_sect := fun x hx => (f.over (s.toFun x hx)).trans (s.is_sect x hx)
          cont := fun W => s.cont ⟨fun e => W.mem (f.toFun e), f.cont W⟩ }
      nat := fun _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/--
A representable `C`-étalé space over `X`: a contravariant functor `Φ : Cᵒᵖ → Et(X)`
whose section functors `T ↦ Γ(U, Φ(T))` are representable in `C` for every open `U ⊆ X`.
-/
structure RepEtObj (X : TopSpace) (C : Cat.{0}) where
  etObj : C.Obj → EtSpace X
  etMap : {T₁ T₂ : C.Obj} → C.Hom T₂ T₁ → EtHom (etObj T₁) (etObj T₂)
  etMap_id : ∀ T, etMap (C.id T) = (EtCat X).id (etObj T)
  etMap_comp : ∀ {T₁ T₂ T₃ : C.Obj} (f : C.Hom T₂ T₁) (g : C.Hom T₃ T₂),
    etMap (C.comp f g) = (EtCat X).comp (etMap g) (etMap f)
  repObj : OpenSet X → C.Obj
  repToSect : ∀ (U : OpenSet X) (T : C.Obj),
    C.Hom T (repObj U) → LocalSection (etObj T).space (etObj T).pi U
  sectToRep : ∀ (U : OpenSet X) (T : C.Obj),
    LocalSection (etObj T).space (etObj T).pi U → C.Hom T (repObj U)
  left_inv : ∀ U T f, sectToRep U T (repToSect U T f) = f
  right_inv : ∀ U T s, repToSect U T (sectToRep U T s) = s
  nat_T : ∀ (U : OpenSet X) {T₁ T₂ : C.Obj} (g : C.Hom T₂ T₁) (f : C.Hom T₁ (repObj U))
    (x : X.Carrier) (hx : U.mem x),
    (etMap g).toFun ((repToSect U T₁ f).toFun x hx) =
      (repToSect U T₂ (C.comp f g)).toFun x hx

/-- A morphism of representable `C`-étalé spaces over `X`. -/
structure RepEtHom {X : TopSpace} {C : Cat.{0}} (Φ Ψ : RepEtObj X C) where
  app : (T : C.Obj) → EtHom (Φ.etObj T) (Ψ.etObj T)
  nat : ∀ {T₁ T₂ : C.Obj} (g : C.Hom T₂ T₁),
    (EtCat X).comp (Ψ.etMap g) (app T₁) = (EtCat X).comp (app T₂) (Φ.etMap g)

/-- The category of representable `C`-étalé spaces over `X`. -/
def RepEtCat (X : TopSpace) (C : Cat.{0}) : Cat.{1} where
  Obj := RepEtObj X C
  Hom Φ Ψ := RepEtHom Φ Ψ
  id Φ :=
    { app := fun T => (EtCat X).id (Φ.etObj T)
      nat := fun _ => rfl }
  comp f g :=
    { app := fun T => (EtCat X).comp (f.app T) (g.app T)
      nat := fun {T₁ T₂} h => by
        have hf := f.nat h
        have hg := g.nat h
        exact ((EtCat X).comp_assoc _ _ _).symm.trans
          ((congrArg (fun k => (EtCat X).comp k (g.app T₁)) hf).trans
            (((EtCat X).comp_assoc _ _ _).trans
              ((congrArg ((EtCat X).comp (f.app T₂)) hg).trans
                ((EtCat X).comp_assoc _ _ _).symm))) }
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The discrete topological space on `ℕ`. -/
def discreteNatTop : TopSpace where
  Carrier := Nat
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter _ _ := trivial
  isOpen_sUnion _ _ := trivial

/-- The two-element finite set `Bool` in `FinSetCat`. -/
def finBool : FinSetObj where
  Carrier := Bool
  size := 2
  toFin b := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  ofFin i := i.val != 0
  left_inv b := by cases b <;> rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => rfl
    | succ v =>
      cases v with
      | zero => rfl
      | succ v => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))

/-- The constant 2-element presheaf on discrete `ℕ` valued in `FinSetCat`. -/
def constBoolFinPsh : Presheaf discreteNatTop FinSetCat where
  obj _ := finBool
  res _ b := b
  res_id _ := rfl
  res_comp _ _ := rfl

/--
Main theorem resolving MathOverflow 317101 (*How to construct the espace étalé
(space of sections) for an arbitrary category?*):

1. **Classical Set-valued étalé space equivalence & sheafification**: For every
   topological space `X`, there exist `Et : PSh(X, Set) → Et(X)` and
   `Gamma : Et(X) → Sh(X, Set)` whose underlying presheaf functor is `sectFunctor X`,
   such that `Gamma` is an equivalence `Et(X) ≃ Sh(X, Set)` and `Gamma ∘ Et` is
   sheafification.
2. **Arbitrary-category representable étalé space equivalence**: For every topological
   space `X` and every locally small category `C` (with no completeness or cocompleteness
   assumptions), `Sh(X, C)` is equivalent to `RepEtCat X C`, sending each sheaf `S` to a
   representable étalé functor whose representing objects are `S.psh.obj`.
3. **Concrete algebraic lifting (`AbCat`)**: For every topological space `X` and every
   `AbCat`-valued presheaf `F`, `F` admits an `AbCat`-valued sheafification `G` whose
   underlying Set-valued presheaf `compPresheaf abForget G.psh` is naturally isomorphic
   to the sheaf of continuous sections of the Set-valued étalé space of
   `compPresheaf abForget F`, compatibly with the sheafification units.
4. **Obstruction for general categories (`FinSetCat`)**: The constant 2-element presheaf
   `constBoolFinPsh` on discrete `ℕ` admits no sheafification in `FinSetCat`.
-/
theorem main :
    (∀ X : TopSpace,
      ∃ (Et : Functor (PshCat X SetCat) (EtCat X))
        (Gamma : Functor (EtCat X) (ShCat X SetCat)),
        compFunctor Gamma (shInclusion X SetCat) = sectFunctor X ∧
        Nonempty (IsEquiv Gamma) ∧
        ∀ F : Presheaf X SetCat,
          ∃ eta : PresheafHom F (Gamma.obj (Et.obj F)).psh,
            IsSheafification F (Gamma.obj (Et.obj F)) eta) ∧
    (∀ (X : TopSpace) (C : Cat.{0}),
      ∃ F : Functor (ShCat X C) (RepEtCat X C),
        Nonempty (IsEquiv F) ∧
        ∀ (S : Sheaf X C) (U : OpenSet X), (F.obj S).repObj U = S.psh.obj U) ∧
    (∀ (X : TopSpace) (F : Presheaf X AbCat),
      ∃ (G : Sheaf X AbCat) (eta : PresheafHom F G.psh) (E : EtSpace X),
        IsSheafification F G eta ∧
        (∃ etaSet : PresheafHom (compPresheaf abForget F) (sectPresheaf E),
          (∀ (H : Sheaf X SetCat) (f : PresheafHom (compPresheaf abForget F) H.psh),
            ∃ u : PresheafHom (sectPresheaf E) H.psh,
              (∀ U : OpenSet X, SetCat.comp (u.app U) (etaSet.app U) = f.app U) ∧
              (∀ u' : PresheafHom (sectPresheaf E) H.psh,
                (∀ U : OpenSet X, SetCat.comp (u'.app U) (etaSet.app U) = f.app U) → u' = u)) ∧
          ∃ (toS : PresheafHom (compPresheaf abForget G.psh) (sectPresheaf E))
            (ofS : PresheafHom (sectPresheaf E) (compPresheaf abForget G.psh)),
            (PshCat X SetCat).comp ofS toS = (PshCat X SetCat).id (compPresheaf abForget G.psh) ∧
            (PshCat X SetCat).comp toS ofS = (PshCat X SetCat).id (sectPresheaf E) ∧
            ∀ U : OpenSet X, SetCat.comp (toS.app U) ((eta.app U).toFun) = etaSet.app U)) ∧
    (¬ ∃ (G : Sheaf discreteNatTop FinSetCat) (eta : PresheafHom constBoolFinPsh G.psh),
        IsSheafification constBoolFinPsh G eta) := by
  sorry

end OMA.S_mo_317101
