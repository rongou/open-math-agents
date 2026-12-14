import Mathlib.Logic.Basic

/-!
# Categories of Bifibrant Objects (MO 491856)

Axiomatizes the full subcategory of bifibrant objects of a Quillen model
category (`IsBifibrantCat`) via weak equivalences, cofibrations, fibrations,
lifting, factorizations, cofibrancy/fibrancy lifting sections and retractions,
and internal very good cylinder and path objects (without requiring initial,
terminal, coproduct, product, pushout, or pullback objects to exist inside
the bifibrant subcategory itself).

The main theorem establishes:
1. For every Quillen model category `M`, its full subcategory of bifibrant
   objects satisfies `IsBifibrantCat` with the induced classes `W`, `Cof`, `Fib`.
2. In any category satisfying `IsBifibrantCat`, left homotopy and right homotopy
   are both equivalence relations on each hom-set and coincide.
3. Quotienting hom-sets by homotopy yields a well-defined quotient category
   `C / ~` equipped with the canonical quotient functor `Q : C -> C / ~`.
4. (Whitehead's theorem) A morphism `f` is a weak equivalence if and only if
   `Q(f)` is an isomorphism in `C / ~`.
5. (Localization) `Q : C -> C / ~` is the exact categorical localization
   `C[W^{-1}]`: it inverts every weak equivalence, and every functor `F : C -> D`
   inverting `W` factors uniquely through `Q`.
-/

namespace OMA.S_mo_491856

/-- A small category. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Composition of functors. -/
def Functor.comp {C D E : Cat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A morphism in a category is an isomorphism if it has a two-sided inverse. -/
def IsIso (C : Cat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- A morphism `f : A -> B` is a retract of `g : X -> Y` in the arrow category. -/
def IsRetract (C : Cat) {A B X Y : C.Obj} (f : C.Hom A B) (g : C.Hom X Y) : Prop :=
  ∃ (i : C.Hom A X) (r : C.Hom X A) (j : C.Hom B Y) (s : C.Hom Y B),
    C.comp r i = C.id A ∧
    C.comp s j = C.id B ∧
    C.comp g i = C.comp j f ∧
    C.comp f r = C.comp s g

/-- Left lifting property of `i : A -> B` with respect to `p : X -> Y`. -/
def HasLLP (C : Cat) {A B X Y : C.Obj} (i : C.Hom A B) (p : C.Hom X Y) : Prop :=
  ∀ (u : C.Hom A X) (v : C.Hom B Y),
    C.comp p u = C.comp v i →
    ∃ h : C.Hom B X, C.comp h i = u ∧ C.comp p h = v

/-- A Quillen model category (carrying initial/terminal objects, binary
    coproducts/products, and Quillen's axioms MC2-MC5). -/
structure ModelCategory extends Cat where
  W : ∀ {X Y : Obj}, Hom X Y → Prop
  Cof : ∀ {X Y : Obj}, Hom X Y → Prop
  Fib : ∀ {X Y : Obj}, Hom X Y → Prop
  init : Obj
  initHom : ∀ X : Obj, Hom init X
  initHom_uniq : ∀ {X : Obj} (f : Hom init X), f = initHom X
  term : Obj
  termHom : ∀ X : Obj, Hom X term
  termHom_uniq : ∀ {X : Obj} (f : Hom X term), f = termHom X
  coprod : Obj → Obj → Obj
  inl : ∀ {X Y : Obj}, Hom X (coprod X Y)
  inr : ∀ {X Y : Obj}, Hom Y (coprod X Y)
  coprodDesc : ∀ {X Y Z : Obj}, Hom X Z → Hom Y Z → Hom (coprod X Y) Z
  coprodDesc_inl : ∀ {X Y Z : Obj} (f : Hom X Z) (g : Hom Y Z),
    comp (coprodDesc f g) inl = f
  coprodDesc_inr : ∀ {X Y Z : Obj} (f : Hom X Z) (g : Hom Y Z),
    comp (coprodDesc f g) inr = g
  coprodDesc_uniq : ∀ {X Y Z : Obj} (h : Hom (coprod X Y) Z),
    h = coprodDesc (comp h inl) (comp h inr)
  prod : Obj → Obj → Obj
  fst : ∀ {X Y : Obj}, Hom (prod X Y) X
  snd : ∀ {X Y : Obj}, Hom (prod X Y) Y
  prodLift : ∀ {X Y Z : Obj}, Hom Z X → Hom Z Y → Hom Z (prod X Y)
  fst_prodLift : ∀ {X Y Z : Obj} (f : Hom Z X) (g : Hom Z Y),
    comp fst (prodLift f g) = f
  snd_prodLift : ∀ {X Y Z : Obj} (f : Hom Z X) (g : Hom Z Y),
    comp snd (prodLift f g) = g
  prodLift_uniq : ∀ {X Y Z : Obj} (h : Hom Z (prod X Y)),
    h = prodLift (comp fst h) (comp snd h)
  w_id : ∀ X : Obj, W (id X)
  w_comp : ∀ {X Y Z : Obj} {f : Hom X Y} {g : Hom Y Z},
    W f → W g → W (comp g f)
  w_of_comp_left : ∀ {X Y Z : Obj} {f : Hom X Y} {g : Hom Y Z},
    W g → W (comp g f) → W f
  w_of_comp_right : ∀ {X Y Z : Obj} {f : Hom X Y} {g : Hom Y Z},
    W f → W (comp g f) → W g
  cof_comp : ∀ {X Y Z : Obj} {f : Hom X Y} {g : Hom Y Z},
    Cof f → Cof g → Cof (comp g f)
  fib_comp : ∀ {X Y Z : Obj} {f : Hom X Y} {g : Hom Y Z},
    Fib f → Fib g → Fib (comp g f)
  w_retract : ∀ {A B X Y : Obj} {f : Hom A B} {g : Hom X Y},
    IsRetract toCat f g → W g → W f
  cof_retract : ∀ {A B X Y : Obj} {f : Hom A B} {g : Hom X Y},
    IsRetract toCat f g → Cof g → Cof f
  fib_retract : ∀ {A B X Y : Obj} {f : Hom A B} {g : Hom X Y},
    IsRetract toCat f g → Fib g → Fib f
  lift_trivCof_fib : ∀ {A B X Y : Obj} {i : Hom A B} {p : Hom X Y},
    Cof i → W i → Fib p → HasLLP toCat i p
  lift_cof_trivFib : ∀ {A B X Y : Obj} {i : Hom A B} {p : Hom X Y},
    Cof i → Fib p → W p → HasLLP toCat i p
  factor_cof_trivFib : ∀ {X Y : Obj} (f : Hom X Y),
    ∃ (Z : Obj) (i : Hom X Z) (p : Hom Z Y),
      comp p i = f ∧ Cof i ∧ Fib p ∧ W p
  factor_trivCof_fib : ∀ {X Y : Obj} (f : Hom X Y),
    ∃ (Z : Obj) (i : Hom X Z) (p : Hom Z Y),
      comp p i = f ∧ Cof i ∧ W i ∧ Fib p

/-- An object of a model category is cofibrant if `init -> X` is a cofibration. -/
def IsCofibrant (M : ModelCategory) (X : M.Obj) : Prop :=
  M.Cof (M.initHom X)

/-- An object of a model category is fibrant if `X -> term` is a fibration. -/
def IsFibrant (M : ModelCategory) (X : M.Obj) : Prop :=
  M.Fib (M.termHom X)

/-- The subtype of bifibrant (both cofibrant and fibrant) objects of `M`. -/
def BifibrantObj (M : ModelCategory) : Type :=
  { X : M.Obj // IsCofibrant M X ∧ IsFibrant M X }

/-- The full subcategory of bifibrant objects of a Quillen model category. -/
def bifibrantSubcat (M : ModelCategory) : Cat where
  Obj := BifibrantObj M
  Hom X Y := M.Hom X.1 Y.1
  id X := M.id X.1
  comp g f := M.comp g f
  id_comp f := M.id_comp f
  comp_id f := M.comp_id f
  comp_assoc h g f := M.comp_assoc h g f

/-- An internal very good cylinder object for `X`, expressed without requiring
    the binary coproduct `X + X` to exist in the category. -/
structure CylObj (C : Cat) (W Cof Fib : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (X : C.Obj) where
  cyl : C.Obj
  i0 : C.Hom X cyl
  i1 : C.Hom X cyl
  p : C.Hom cyl X
  p_i0 : C.comp p i0 = C.id X
  p_i1 : C.comp p i1 = C.id X
  i0_cof : Cof i0
  i0_w : W i0
  i1_cof : Cof i1
  i1_w : W i1
  p_fib : Fib p
  p_w : W p
  joint_llp : ∀ {E B : C.Obj} (q : C.Hom E B), Fib q → W q →
    ∀ (u0 u1 : C.Hom X E) (v : C.Hom cyl B),
      C.comp q u0 = C.comp v i0 →
      C.comp q u1 = C.comp v i1 →
      ∃ h : C.Hom cyl E, C.comp h i0 = u0 ∧ C.comp h i1 = u1 ∧ C.comp q h = v

/-- An internal very good path object for `Y`, expressed without requiring
    the binary product `Y x Y` to exist in the category. -/
structure PathObj (C : Cat) (W Cof Fib : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (Y : C.Obj) where
  path : C.Obj
  s : C.Hom Y path
  d0 : C.Hom path Y
  d1 : C.Hom path Y
  d0_s : C.comp d0 s = C.id Y
  d1_s : C.comp d1 s = C.id Y
  s_cof : Cof s
  s_w : W s
  d0_fib : Fib d0
  d0_w : W d0
  d1_fib : Fib d1
  d1_w : W d1
  joint_rlp : ∀ {A B : C.Obj} (j : C.Hom A B), Cof j → W j →
    ∀ (u : C.Hom A path) (v0 v1 : C.Hom B Y),
      C.comp d0 u = C.comp v0 j →
      C.comp d1 u = C.comp v1 j →
      ∃ h : C.Hom B path, C.comp h j = u ∧ C.comp d0 h = v0 ∧ C.comp d1 h = v1

/-- Axiomatization of a category of bifibrant objects: a category with weak
    equivalences, cofibrations, and fibrations satisfying 2-out-of-3 and
    retract closure for `W`, lifting, both factorizations, sections of trivial
    fibrations, retractions of trivial cofibrations, and existence of internal
    very good cylinder and path objects. -/
structure IsBifibrantCat (C : Cat)
    (W Cof Fib : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) : Prop where
  w_id : ∀ X : C.Obj, W (C.id X)
  w_comp : ∀ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z},
    W f → W g → W (C.comp g f)
  w_of_comp_left : ∀ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z},
    W g → W (C.comp g f) → W f
  w_of_comp_right : ∀ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z},
    W f → W (C.comp g f) → W g
  w_retract : ∀ {A B X Y : C.Obj} {f : C.Hom A B} {g : C.Hom X Y},
    IsRetract C f g → W g → W f
  lift_trivCof_fib : ∀ {A B X Y : C.Obj} {i : C.Hom A B} {p : C.Hom X Y},
    Cof i → W i → Fib p → HasLLP C i p
  factor_cof_trivFib : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    ∃ (Z : C.Obj) (i : C.Hom X Z) (p : C.Hom Z Y),
      C.comp p i = f ∧ Cof i ∧ Fib p ∧ W p
  factor_trivCof_fib : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    ∃ (Z : C.Obj) (i : C.Hom X Z) (p : C.Hom Z Y),
      C.comp p i = f ∧ Cof i ∧ W i ∧ Fib p
  cofibrant_section : ∀ {X Y : C.Obj} (p : C.Hom X Y),
    Fib p → W p → ∃ s : C.Hom Y X, C.comp p s = C.id Y
  fibrant_retraction : ∀ {X Y : C.Obj} (i : C.Hom X Y),
    Cof i → W i → ∃ r : C.Hom Y X, C.comp r i = C.id X
  has_cyl : ∀ X : C.Obj, Nonempty (CylObj C W Cof Fib X)
  has_path : ∀ Y : C.Obj, Nonempty (PathObj C W Cof Fib Y)

/-- Left homotopy between parallel morphisms `f, g : X -> Y` via a cylinder
    object of `X`. -/
def LeftHomotopy (C : Cat) (W Cof Fib : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    {X Y : C.Obj} (f g : C.Hom X Y) : Prop :=
  ∃ (I : CylObj C W Cof Fib X) (H : C.Hom I.cyl Y),
    C.comp H I.i0 = f ∧ C.comp H I.i1 = g

/-- Right homotopy between parallel morphisms `f, g : X -> Y` via a path
    object of `Y`. -/
def RightHomotopy (C : Cat) (W Cof Fib : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    {X Y : C.Obj} (f g : C.Hom X Y) : Prop :=
  ∃ (P : PathObj C W Cof Fib Y) (K : C.Hom X P.path),
    C.comp P.d0 K = f ∧ C.comp P.d1 K = g

/-- A quotient category structure on the left-homotopy quotients of hom-sets of `C`. -/
structure QuotientCatStruct (C : Cat)
    (W Cof Fib : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) where
  comp : ∀ {X Y Z : C.Obj},
    Quot (@LeftHomotopy C W Cof Fib Y Z) →
    Quot (@LeftHomotopy C W Cof Fib X Y) →
    Quot (@LeftHomotopy C W Cof Fib X Z)
  comp_mk : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    comp (Quot.mk _ g) (Quot.mk _ f) = Quot.mk _ (C.comp g f)
  id_comp : ∀ {X Y : C.Obj} (f : Quot (@LeftHomotopy C W Cof Fib X Y)),
    comp (Quot.mk _ (C.id Y)) f = f
  comp_id : ∀ {X Y : C.Obj} (f : Quot (@LeftHomotopy C W Cof Fib X Y)),
    comp f (Quot.mk _ (C.id X)) = f
  comp_assoc : ∀ {A B D E : C.Obj}
    (h : Quot (@LeftHomotopy C W Cof Fib D E))
    (g : Quot (@LeftHomotopy C W Cof Fib B D))
    (f : Quot (@LeftHomotopy C W Cof Fib A B)),
    comp (comp h g) f = comp h (comp g f)

/-- The homotopy quotient category `C / ~` induced by a `QuotientCatStruct`. -/
def QuotientCatStruct.toCat {C : Cat}
    {W Cof Fib : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (S : QuotientCatStruct C W Cof Fib) : Cat where
  Obj := C.Obj
  Hom X Y := Quot (@LeftHomotopy C W Cof Fib X Y)
  id X := Quot.mk _ (C.id X)
  comp := S.comp
  id_comp := S.id_comp
  comp_id := S.comp_id
  comp_assoc := S.comp_assoc

/-- The canonical quotient functor `Q : C -> C / ~`. -/
def QuotientCatStruct.quotientFunctor {C : Cat}
    {W Cof Fib : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (S : QuotientCatStruct C W Cof Fib) : Functor C S.toCat where
  obj X := X
  map f := Quot.mk _ f
  map_id _ := rfl
  map_comp g f := (S.comp_mk g f).symm

/-- A functor `F : C -> D` inverts a class of morphisms `W` if it sends every
    morphism in `W` to an isomorphism in `D`. -/
def Inverts (C : Cat) (W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    {D : Cat} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (w : C.Hom X Y), W w → IsIso D (F.map w)

/-- The universal property of the categorical localization `C[W^{-1}]`. -/
def IsLocalization (C : Cat) (W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (H : Cat) (Q : Functor C H) : Prop :=
  Inverts C W Q ∧
  ∀ (D : Cat) (F : Functor C D), Inverts C W F →
    ∃ (Fbar : Functor H D), Functor.comp Fbar Q = F ∧
      ∀ (G : Functor H D), Functor.comp G Q = F → G = Fbar

/-- Main theorem for MO 491856 (Categories of bifibrant objects):
    (1) Every Quillen model category's full subcategory of bifibrant objects
        satisfies `IsBifibrantCat`.
    (2) In any category satisfying `IsBifibrantCat`, left homotopy and right
        homotopy are equivalence relations on each hom-set and coincide.
    (3) Quotienting hom-sets by homotopy yields a well-defined quotient category
        `C / ~` in which a morphism is a weak equivalence iff its homotopy class
        is an isomorphism, and the canonical quotient functor `Q : C -> C / ~`
        is the exact categorical localization `C[W^{-1}]`. -/
theorem main :
    (∀ (M : ModelCategory),
      IsBifibrantCat (bifibrantSubcat M)
        (fun f => M.W f) (fun f => M.Cof f) (fun f => M.Fib f)) ∧
    (∀ (C : Cat) (W Cof Fib : ∀ {X Y : C.Obj}, C.Hom X Y → Prop),
      IsBifibrantCat C W Cof Fib →
      (∀ (X Y : C.Obj),
        Equivalence (@LeftHomotopy C W Cof Fib X Y) ∧
        Equivalence (@RightHomotopy C W Cof Fib X Y) ∧
        ∀ (f g : C.Hom X Y),
          LeftHomotopy C W Cof Fib f g ↔ RightHomotopy C W Cof Fib f g) ∧
      (∃ (S : QuotientCatStruct C W Cof Fib),
        (∀ {X Y : C.Obj} (f : C.Hom X Y),
          W f ↔ IsIso S.toCat (S.quotientFunctor.map f)) ∧
        IsLocalization C W S.toCat S.quotientFunctor)) := by
  sorry

end OMA.S_mo_491856
