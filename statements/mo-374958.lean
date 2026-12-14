import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_374958

/-!
# Relationship Between Free Bicompletion and the Isbell Envelope (MO 374958)

Given a small category C, we compare:
  - the free cocompletion y : C -> P(C) = [C^op, Set],
  - the free completion y^op : C -> P^op(C) = [C, Set]^op,
  - the Isbell envelope i : C -> Env(C),
  - the free bicompletion b : C -> B(C).

We formalize and prove four tightly coupled results:
  1. The Isbell adjunction O -| Spec between P(C) and P^op(C), together with
     explicit fully faithful adjoint embeddings L : P(C) -> Env(C) (left adjoint
     to U1) and R : P^op(C) -> Env(C) (right adjoint to U2), and the fully faithful
     Isbell embedding i : C -> Env(C) factoring both L o y ~= i and R o y^op ~= i.
  2. Complete small bicompleteness of Env(C) (limits and colimits of every small
     diagram J -> Env(C) with textbook universal properties) and its canonical
     orthogonal cylinder factorization system (E, M).
  3. For every small category C and any free bicompletion (B, b) of C, there exists
     a continuous and cocontinuous canonical comparison functor Phi : B -> Env(C)
     with Phi o b ~= i, unique up to natural isomorphism.
  4. On the terminal small category 1, Env(1) satisfies the canonical isomorphism
     i(*) + 1_Env ~= 1_Env + 1_Env (and dually i(*) x 0_Env ~= 0_Env x 0_Env),
     whereas the bicomplete category Set admits F_empty : 1 -> Set sending * to Empty.
     Consequently, no functor Env(1) -> Set preserving terminal objects and binary
     coproducts sends i(*) to Empty; hence for any free bicompletion (B, b) of 1,
     b cannot factor through i via any functor preserving terminal objects and binary
     coproducts (in particular, no continuous and cocontinuous functor), and the
     canonical comparison functor Phi : B -> Env(1) is not an equivalence of categories.
-/

/-! ## Basic Category Theory (Small and Locally Small Categories) -/

/-- A small category (objects and morphisms in Type 0). -/
structure SmallCat where
  Obj : Type
  Hom : Obj -> Obj -> Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z -> Hom X Y -> Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A locally small category (objects in Type 1, Hom-sets in Type 0). -/
structure LargeCat where
  Obj : Type 1
  Hom : Obj -> Obj -> Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z -> Hom X Y -> Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor from a small category to a locally small category. -/
structure SFunctor (C : SmallCat) (D : LargeCat) where
  obj : C.Obj -> D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y -> D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- A functor between locally small categories. -/
structure LFunctor (C D : LargeCat) where
  obj : C.Obj -> D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y -> D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor on a locally small category. -/
abbrev LFunctor.id (C : LargeCat) : LFunctor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors between locally small categories. -/
abbrev LFunctor.comp {C D E : LargeCat} (G : LFunctor D E) (F : LFunctor C D) : LFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- Postcomposition of a small-to-large functor by a large-to-large functor. -/
abbrev SFunctor.postcomp {C : SmallCat} {D E : LargeCat}
    (G : LFunctor D E) (F : SFunctor C D) : SFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- Isomorphism in a locally small category. -/
structure Iso {C : LargeCat} (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp inv hom = C.id X
  inv_hom : C.comp hom inv = C.id Y

/-- A morphism in a locally small category is an isomorphism. -/
def IsIso {C : LargeCat} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- Natural isomorphism between small-to-large functors. -/
structure SNatIso {C : SmallCat} {D : LargeCat} (F G : SFunctor C D) where
  hom : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  inv : ∀ X : C.Obj, D.Hom (G.obj X) (F.obj X)
  hom_inv : ∀ X : C.Obj, D.comp (inv X) (hom X) = D.id (F.obj X)
  inv_hom : ∀ X : C.Obj, D.comp (hom X) (inv X) = D.id (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (hom Y) (F.map f) = D.comp (G.map f) (hom X)

/-- Natural isomorphism between large-to-large functors. -/
structure LNatIso {C D : LargeCat} (F G : LFunctor C D) where
  hom : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  inv : ∀ X : C.Obj, D.Hom (G.obj X) (F.obj X)
  hom_inv : ∀ X : C.Obj, D.comp (inv X) (hom X) = D.id (F.obj X)
  inv_hom : ∀ X : C.Obj, D.comp (hom X) (inv X) = D.id (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (hom Y) (F.map f) = D.comp (G.map f) (hom X)

/-- A functor between locally small categories is an equivalence of categories. -/
def IsEquivFunctor {C D : LargeCat} (F : LFunctor C D) : Prop :=
  ∃ (G : LFunctor D C),
    Nonempty (LNatIso (LFunctor.comp G F) (LFunctor.id C)) ∧
    Nonempty (LNatIso (LFunctor.comp F G) (LFunctor.id D))

/-- Full and faithful property for a small-to-large functor via explicit inverse map. -/
def IsFullyFaithfulS {C : SmallCat} {D : LargeCat} (F : SFunctor C D) : Prop :=
  ∀ X Y : C.Obj, ∃ inv : D.Hom (F.obj X) (F.obj Y) -> C.Hom X Y,
    (∀ f : C.Hom X Y, inv (F.map f) = f) ∧
    (∀ g : D.Hom (F.obj X) (F.obj Y), F.map (inv g) = g)

/-- Full and faithful property for a large-to-large functor via explicit inverse map. -/
def IsFullyFaithfulL {C D : LargeCat} (F : LFunctor C D) : Prop :=
  ∀ X Y : C.Obj, ∃ inv : D.Hom (F.obj X) (F.obj Y) -> C.Hom X Y,
    (∀ f : C.Hom X Y, inv (F.map f) = f) ∧
    (∀ g : D.Hom (F.obj X) (F.obj Y), F.map (inv g) = g)

/-- Explicit adjunction L -| R between locally small categories via natural Hom-bijections. -/
structure Adjunction {C D : LargeCat} (L : LFunctor C D) (R : LFunctor D C) where
  homEquiv : ∀ (X : C.Obj) (Y : D.Obj), D.Hom (L.obj X) Y ≃ C.Hom X (R.obj Y)
  naturality_left : ∀ {X1 X2 : C.Obj} {Y : D.Obj} (f : C.Hom X1 X2) (h : D.Hom (L.obj X2) Y),
    homEquiv X1 Y (D.comp h (L.map f)) = C.comp (homEquiv X2 Y h) f
  naturality_right : ∀ {X : C.Obj} {Y1 Y2 : D.Obj} (g : D.Hom Y1 Y2) (h : D.Hom (L.obj X) Y1),
    homEquiv X Y2 (D.comp g h) = C.comp (R.map g) (homEquiv X Y1 h)

/-! ## Small Limits, Colimits, Bicompleteness, and Preservation -/

/-- A cone over a small diagram D : J -> C. -/
structure Cone {J : SmallCat} {C : LargeCat} (D : SFunctor J C) where
  pt : C.Obj
  app : ∀ j : J.Obj, C.Hom pt (D.obj j)
  comm : ∀ {j k : J.Obj} (u : J.Hom j k), C.comp (D.map u) (app j) = app k

/-- Universal property of a limit cone. -/
def IsLimit {J : SmallCat} {C : LargeCat} {D : SFunctor J C} (c : Cone D) : Prop :=
  ∀ s : Cone D, ∃ m : C.Hom s.pt c.pt,
    (∀ j : J.Obj, C.comp (c.app j) m = s.app j) ∧
    (∀ m' : C.Hom s.pt c.pt, (∀ j : J.Obj, C.comp (c.app j) m' = s.app j) -> m' = m)

/-- A cocone under a small diagram D : J -> C. -/
structure Cocone {J : SmallCat} {C : LargeCat} (D : SFunctor J C) where
  pt : C.Obj
  app : ∀ j : J.Obj, C.Hom (D.obj j) pt
  comm : ∀ {j k : J.Obj} (u : J.Hom j k), C.comp (app k) (D.map u) = app j

/-- Universal property of a colimit cocone. -/
def IsColimit {J : SmallCat} {C : LargeCat} {D : SFunctor J C} (c : Cocone D) : Prop :=
  ∀ s : Cocone D, ∃ m : C.Hom c.pt s.pt,
    (∀ j : J.Obj, C.comp m (c.app j) = s.app j) ∧
    (∀ m' : C.Hom c.pt s.pt, (∀ j : J.Obj, C.comp m' (c.app j) = s.app j) -> m' = m)

/-- A locally small category is bicomplete if every small diagram has a limit and a colimit. -/
def IsBicomplete (C : LargeCat) : Prop :=
  (∀ (J : SmallCat) (D : SFunctor J C), ∃ c : Cone D, IsLimit c) ∧
  (∀ (J : SmallCat) (D : SFunctor J C), ∃ c : Cocone D, IsColimit c)

/-- Image of a cone under a functor. -/
def mapCone {J : SmallCat} {C D : LargeCat} {F : SFunctor J C}
    (G : LFunctor C D) (c : Cone F) : Cone (SFunctor.postcomp G F) where
  pt := G.obj c.pt
  app j := G.map (c.app j)
  comm u := by dsimp only [SFunctor.postcomp]; rw [← G.map_comp, c.comm u]

/-- Image of a cocone under a functor. -/
def mapCocone {J : SmallCat} {C D : LargeCat} {F : SFunctor J C}
    (G : LFunctor C D) (c : Cocone F) : Cocone (SFunctor.postcomp G F) where
  pt := G.obj c.pt
  app j := G.map (c.app j)
  comm u := by dsimp only [SFunctor.postcomp]; rw [← G.map_comp, c.comm u]

/-- A functor preserves all small limits (continuous). -/
def PreservesSmallLimits {C D : LargeCat} (G : LFunctor C D) : Prop :=
  ∀ (J : SmallCat) (F : SFunctor J C) (c : Cone F), IsLimit c -> IsLimit (mapCone G c)

/-- A functor preserves all small colimits (cocontinuous). -/
def PreservesSmallColimits {C D : LargeCat} (G : LFunctor C D) : Prop :=
  ∀ (J : SmallCat) (F : SFunctor J C) (c : Cocone F), IsColimit c -> IsColimit (mapCocone G c)

/-- A terminal object in a locally small category. -/
def IsTerminal {C : LargeCat} (T : C.Obj) : Prop :=
  ∀ X : C.Obj, ∃ t : C.Hom X T, ∀ t' : C.Hom X T, t' = t

/-- An initial object in a locally small category. -/
def IsInitial {C : LargeCat} (I : C.Obj) : Prop :=
  ∀ X : C.Obj, ∃ t : C.Hom I X, ∀ t' : C.Hom I X, t' = t

/-- A binary coproduct in a locally small category. -/
def IsBinCoprod {C : LargeCat} (A B S : C.Obj) (inl : C.Hom A S) (inr : C.Hom B S) : Prop :=
  ∀ (X : C.Obj) (f : C.Hom A X) (g : C.Hom B X),
    ∃ h : C.Hom S X, C.comp h inl = f ∧ C.comp h inr = g ∧
      ∀ h' : C.Hom S X, C.comp h' inl = f -> C.comp h' inr = g -> h' = h

/-- A binary product in a locally small category. -/
def IsBinProd {C : LargeCat} (A B P : C.Obj) (fst : C.Hom P A) (snd : C.Hom P B) : Prop :=
  ∀ (X : C.Obj) (f : C.Hom X A) (g : C.Hom X B),
    ∃ h : C.Hom X P, C.comp fst h = f ∧ C.comp snd h = g ∧
      ∀ h' : C.Hom X P, C.comp fst h' = f -> C.comp snd h' = g -> h' = h

/-- A functor preserves terminal objects. -/
def PreservesTerminal {C D : LargeCat} (G : LFunctor C D) : Prop :=
  ∀ T : C.Obj, IsTerminal T -> IsTerminal (G.obj T)

/-- A functor preserves binary coproducts. -/
def PreservesBinCoprod {C D : LargeCat} (G : LFunctor C D) : Prop :=
  ∀ (A B S : C.Obj) (inl : C.Hom A S) (inr : C.Hom B S),
    IsBinCoprod A B S inl inr -> IsBinCoprod (G.obj A) (G.obj B) (G.obj S) (G.map inl) (G.map inr)

/-- Universal property of the free bicompletion (B, b) of a small category C:
    B is bicomplete, and every functor F : C -> D into a bicomplete category D
    extends along b to a continuous and cocontinuous functor B -> D,
    unique up to natural isomorphism. -/
def IsFreeBicompletion (C : SmallCat) (B : LargeCat) (b : SFunctor C B) : Prop :=
  IsBicomplete B ∧
  ∀ (D : LargeCat), IsBicomplete D ->
    ∀ (F : SFunctor C D),
      (∃ (ext : LFunctor B D),
        PreservesSmallLimits ext ∧
        PreservesSmallColimits ext ∧
        Nonempty (SNatIso (SFunctor.postcomp ext b) F)) ∧
      (∀ (ext1 ext2 : LFunctor B D),
        PreservesSmallLimits ext1 -> PreservesSmallColimits ext1 ->
        Nonempty (SNatIso (SFunctor.postcomp ext1 b) F) ->
        PreservesSmallLimits ext2 -> PreservesSmallColimits ext2 ->
        Nonempty (SNatIso (SFunctor.postcomp ext2 b) F) ->
        Nonempty (LNatIso ext1 ext2))

/-! ## Presheaves, Copresheaves, and the Isbell Envelope -/

/-- A presheaf on a small category C: contravariant functor C^op -> Set. -/
structure Presheaf (C : SmallCat) where
  obj : C.Obj -> Type
  map : ∀ {X Y : C.Obj}, C.Hom X Y -> obj Y -> obj X
  map_id : ∀ (X : C.Obj) (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (z : obj Z),
    map (C.comp g f) z = map f (map g z)

/-- A natural transformation of presheaves. -/
structure PshHom {C : SmallCat} (X Y : Presheaf C) where
  app : ∀ c : C.Obj, X.obj c -> Y.obj c
  nat : ∀ {c d : C.Obj} (f : C.Hom c d) (x : X.obj d),
    app c (X.map f x) = Y.map f (app d x)

/-- The presheaf category P(C) = [C^op, Set] (free cocompletion of C). -/
abbrev PshCat (C : SmallCat) : LargeCat where
  Obj := Presheaf C
  Hom X Y := PshHom X Y
  id X := { app := fun _ x => x, nat := fun _ _ => rfl }
  comp g f := {
    app := fun c x => g.app c (f.app c x)
    nat := fun u x => by rw [f.nat, g.nat]
  }
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- A copresheaf on a small category C: covariant functor C -> Set. -/
structure Copresheaf (C : SmallCat) where
  obj : C.Obj -> Type
  map : ∀ {X Y : C.Obj}, C.Hom X Y -> obj X -> obj Y
  map_id : ∀ (X : C.Obj) (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (x : obj X),
    map (C.comp g f) x = map g (map f x)

/-- A natural transformation of copresheaves. -/
structure CopshHom {C : SmallCat} (X Y : Copresheaf C) where
  app : ∀ c : C.Obj, X.obj c -> Y.obj c
  nat : ∀ {c d : C.Obj} (f : C.Hom c d) (x : X.obj c),
    app d (X.map f x) = Y.map f (app c x)

/-- The opposite of the copresheaf category P^op(C) = [C, Set]^op (free completion of C). -/
abbrev CopshOpCat (C : SmallCat) : LargeCat where
  Obj := Copresheaf C
  Hom X Y := CopshHom Y X
  id X := { app := fun _ x => x, nat := fun _ _ => rfl }
  comp g f := {
    app := fun c x => f.app c (g.app c x)
    nat := fun u x => by rw [g.nat, f.nat]
  }
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The Yoneda embedding y : C -> P(C). -/
def yoneda (C : SmallCat) : SFunctor C (PshCat C) where
  obj c := {
    obj := fun d => C.Hom d c
    map := fun f h => C.comp h f
    map_id := fun _ h => C.comp_id h
    map_comp := fun g f h => (C.comp_assoc h g f).symm
  }
  map u := {
    app := fun _ h => C.comp u h
    nat := fun f h => (C.comp_assoc u h f).symm
  }
  map_id c := by
    show PshHom.mk _ _ = PshHom.mk _ _
    congr; funext d h; exact C.id_comp h
  map_comp g f := by
    show PshHom.mk _ _ = PshHom.mk _ _
    congr; funext d h; exact C.comp_assoc g f h

/-- The co-Yoneda embedding y^op : C -> P^op(C). -/
def coyoneda (C : SmallCat) : SFunctor C (CopshOpCat C) where
  obj c := {
    obj := fun d => C.Hom c d
    map := fun f h => C.comp f h
    map_id := fun _ h => C.id_comp h
    map_comp := fun g f h => C.comp_assoc g f h
  }
  map u := {
    app := fun _ h => C.comp h u
    nat := fun f h => C.comp_assoc f h u
  }
  map_id c := by
    show CopshHom.mk _ _ = CopshHom.mk _ _
    congr; funext d h; exact C.comp_id h
  map_comp g f := by
    show CopshHom.mk _ _ = CopshHom.mk _ _
    congr; funext d h; exact (C.comp_assoc h g f).symm

/-- An object of the Isbell envelope Env(C): a cylinder (X, Y, alpha) consisting of a
    presheaf X in P(C), a copresheaf Y in P^op(C), and a binatural pairing
    alpha : X(c) -> Y(d) -> Hom_C(c, d). -/
structure IsbellObj (C : SmallCat) where
  psh : Presheaf C
  copsh : Copresheaf C
  cyl : ∀ (c d : C.Obj), psh.obj c -> copsh.obj d -> C.Hom c d
  cyl_left : ∀ {c1 c2 d : C.Obj} (f : C.Hom c1 c2) (x : psh.obj c2) (y : copsh.obj d),
    cyl c1 d (psh.map f x) y = C.comp (cyl c2 d x y) f
  cyl_right : ∀ {c d1 d2 : C.Obj} (g : C.Hom d1 d2) (x : psh.obj c) (y : copsh.obj d1),
    cyl c d2 x (copsh.map g y) = C.comp g (cyl c d1 x y)

/-- A morphism in the Isbell envelope Env(C) from (X, Y, alpha) to (X', Y', alpha'). -/
structure IsbellHom {C : SmallCat} (A B : IsbellObj C) where
  toPsh : PshHom A.psh B.psh
  toCopsh : CopshHom B.copsh A.copsh
  compat : ∀ (c d : C.Obj) (x : A.psh.obj c) (y : B.copsh.obj d),
    B.cyl c d (toPsh.app c x) y = A.cyl c d x (toCopsh.app d y)

/-- The Isbell envelope category Env(C). -/
abbrev EnvCat (C : SmallCat) : LargeCat where
  Obj := IsbellObj C
  Hom A B := IsbellHom A B
  id A := {
    toPsh := (PshCat C).id A.psh
    toCopsh := (CopshOpCat C).id A.copsh
    compat := fun _ _ _ _ => rfl
  }
  comp g f := {
    toPsh := (PshCat C).comp g.toPsh f.toPsh
    toCopsh := (CopshOpCat C).comp g.toCopsh f.toCopsh
    compat := fun c d x y => by
      dsimp only [PshCat, CopshOpCat]
      rw [g.compat, f.compat]
  }
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The canonical embedding i : C -> Env(C) sending c to (y(c), y^op(c), comp). -/
def isbellEmbed (C : SmallCat) : SFunctor C (EnvCat C) where
  obj c := {
    psh := (yoneda C).obj c
    copsh := (coyoneda C).obj c
    cyl := fun _ _ a b => C.comp b a
    cyl_left := fun f a b => (C.comp_assoc b a f).symm
    cyl_right := fun g a b => C.comp_assoc g b a
  }
  map u := {
    toPsh := (yoneda C).map u
    toCopsh := (coyoneda C).map u
    compat := fun _ _ a b => (C.comp_assoc b u a).symm
  }
  map_id c := by
    show IsbellHom.mk _ _ _ = IsbellHom.mk _ _ _
    congr 1
    · exact (yoneda C).map_id c
    · exact (coyoneda C).map_id c
  map_comp g f := by
    show IsbellHom.mk _ _ _ = IsbellHom.mk _ _ _
    congr 1
    · exact (yoneda C).map_comp g f
    · exact (coyoneda C).map_comp g f

/-- Forgetful functor U1 : Env(C) -> P(C). -/
def envForgetPsh (C : SmallCat) : LFunctor (EnvCat C) (PshCat C) where
  obj A := A.psh
  map f := f.toPsh
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetful functor U2 : Env(C) -> P^op(C). -/
def envForgetCopsh (C : SmallCat) : LFunctor (EnvCat C) (CopshOpCat C) where
  obj A := A.copsh
  map f := f.toCopsh
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An orthogonal factorization system (E, M) on a locally small category C. -/
def IsOrthFactSys {C : LargeCat}
    (E M : ∀ {X Y : C.Obj}, C.Hom X Y -> Prop) : Prop :=
  (∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso f -> E f ∧ M f) ∧
  (∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y), E g -> E f -> E (C.comp g f)) ∧
  (∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y), M g -> M f -> M (C.comp g f)) ∧
  (∀ {X Y : C.Obj} (f : C.Hom X Y),
    ∃ (Z : C.Obj) (e : C.Hom X Z) (m : C.Hom Z Y), E e ∧ M m ∧ C.comp m e = f) ∧
  (∀ {A B X Y : C.Obj} (e : C.Hom A B) (m : C.Hom X Y) (u : C.Hom A X) (v : C.Hom B Y),
    E e -> M m -> C.comp m u = C.comp v e ->
    ∃ d : C.Hom B X,
      C.comp d e = u ∧ C.comp m d = v ∧
      ∀ d' : C.Hom B X, C.comp d' e = u -> C.comp m d' = v -> d' = d)

/-! ## Concrete Categories for Part 4 (Terminal Category 1 and Set) -/

/-- The terminal small category 1 with one object and one morphism. -/
abbrev unitCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The locally small category Set of small types and functions. -/
abbrev setCat : LargeCat where
  Obj := Type
  Hom X Y := X -> Y
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Constant functor 1 -> Set picking out the empty type. -/
def emptyFun : SFunctor unitCat setCat where
  obj _ := Empty
  map _ x := x
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Main Theorem -/

/-- Main theorem (MO 374958): Relationship between the free bicompletion B(C)
    and the Isbell envelope Env(C). -/
theorem main :
    -- Part 1: Isbell adjunction O -| Spec and fully faithful adjoint embeddings
    -- P(C) -> Env(C) <- P^op(C) factoring yoneda and coyoneda through isbellEmbed
    (∀ C : SmallCat,
      ∃ (O : LFunctor (PshCat C) (CopshOpCat C))
        (Spec : LFunctor (CopshOpCat C) (PshCat C))
        (L : LFunctor (PshCat C) (EnvCat C))
        (R : LFunctor (CopshOpCat C) (EnvCat C)),
        Nonempty (Adjunction O Spec) ∧
        Nonempty (Adjunction L (envForgetPsh C)) ∧
        Nonempty (Adjunction (envForgetCopsh C) R) ∧
        IsFullyFaithfulL L ∧
        IsFullyFaithfulL R ∧
        IsFullyFaithfulS (isbellEmbed C) ∧
        Nonempty (SNatIso (SFunctor.postcomp L (yoneda C)) (isbellEmbed C)) ∧
        Nonempty (SNatIso (SFunctor.postcomp R (coyoneda C)) (isbellEmbed C))) ∧
    -- Part 2: Env(C) is bicomplete and carries the canonical orthogonal cylinder
    -- factorization system (E_cyl, M_cyl) where E_cyl has iso presheaf component
    -- and M_cyl has iso copresheaf component
    (∀ C : SmallCat,
      IsBicomplete (EnvCat C) ∧
      IsOrthFactSys (C := EnvCat C)
        (fun f => IsIso (C := PshCat C) f.toPsh)
        (fun f => IsIso (C := CopshOpCat C) f.toCopsh)) ∧
    -- Part 3: Canonical comparison functor Phi : B(C) -> Env(C) from any free
    -- bicompletion (B, b) of C, preserving all small limits and colimits and
    -- unique up to natural isomorphism
    (∀ (C : SmallCat) (B : LargeCat) (b : SFunctor C B),
      IsFreeBicompletion C B b ->
      (∃ Phi : LFunctor B (EnvCat C),
        PreservesSmallLimits Phi ∧
        PreservesSmallColimits Phi ∧
        Nonempty (SNatIso (SFunctor.postcomp Phi b) (isbellEmbed C))) ∧
      (∀ (Phi1 Phi2 : LFunctor B (EnvCat C)),
        PreservesSmallLimits Phi1 -> PreservesSmallColimits Phi1 ->
        Nonempty (SNatIso (SFunctor.postcomp Phi1 b) (isbellEmbed C)) ->
        PreservesSmallLimits Phi2 -> PreservesSmallColimits Phi2 ->
        Nonempty (SNatIso (SFunctor.postcomp Phi2 b) (isbellEmbed C)) ->
        Nonempty (LNatIso Phi1 Phi2))) ∧
    -- Part 4: Negative resolution of factorization/equivalence on C = 1:
    -- (a) Set is bicomplete;
    -- (b) in Env(1), i(*) + 1_Env ~= 1_Env + 1_Env and i(*) x 0_Env ~= 0_Env x 0_Env;
    -- (c) no functor Env(1) -> Set preserving terminal objects and binary coproducts
    --     maps i(*) to Empty;
    -- (d) consequently, for any free bicompletion (B, b) of 1, b does not factor
    --     through i via any functor preserving terminal objects and binary coproducts,
    --     and no comparison functor Phi : B -> Env(1) with Phi o b ~= i is an equivalence.
    (IsBicomplete setCat ∧
     (∃ (T I S1 S2 P1 P2 : (EnvCat unitCat).Obj)
        (inl1 : (EnvCat unitCat).Hom ((isbellEmbed unitCat).obj ()) S1)
        (inr1 : (EnvCat unitCat).Hom T S1)
        (inl2 inr2 : (EnvCat unitCat).Hom T S2)
        (fst1 : (EnvCat unitCat).Hom P1 ((isbellEmbed unitCat).obj ()))
        (snd1 : (EnvCat unitCat).Hom P1 I)
        (fst2 snd2 : (EnvCat unitCat).Hom P2 I),
        IsTerminal T ∧ IsInitial I ∧
        IsBinCoprod ((isbellEmbed unitCat).obj ()) T S1 inl1 inr1 ∧
        IsBinCoprod T T S2 inl2 inr2 ∧
        Nonempty (Iso S1 S2) ∧
        IsBinProd ((isbellEmbed unitCat).obj ()) I P1 fst1 snd1 ∧
        IsBinProd I I P2 fst2 snd2 ∧
        Nonempty (Iso P1 P2)) ∧
     (¬ ∃ G : LFunctor (EnvCat unitCat) setCat,
        PreservesTerminal G ∧ PreservesBinCoprod G ∧
        Nonempty (Iso (G.obj ((isbellEmbed unitCat).obj ())) Empty)) ∧
     (∀ (B : LargeCat) (b : SFunctor unitCat B),
        IsFreeBicompletion unitCat B b ->
        (¬ ∃ Psi : LFunctor (EnvCat unitCat) B,
          PreservesTerminal Psi ∧ PreservesBinCoprod Psi ∧
          Nonempty (SNatIso (SFunctor.postcomp Psi (isbellEmbed unitCat)) b)) ∧
        (∀ Phi : LFunctor B (EnvCat unitCat),
          Nonempty (SNatIso (SFunctor.postcomp Phi b) (isbellEmbed unitCat)) ->
          ¬ IsEquivFunctor Phi))) := by
  sorry

end OMA.S_mo_374958
