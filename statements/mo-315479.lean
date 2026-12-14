import Mathlib.Init

/-!
# Derivator of Bousfield localizations: full faithfulness, equivalence, and bijectivity of `dia_2`

Let `Sp` be a strong, stable derivator and let `P` be a finite poset, with `C = Sp(P)` and
`C_2 = Sp(2 × P)`. For a fixed Bousfield localization (characterized by a class of `F`-acyclic
objects closed under desuspension `Σ⁻¹`, with `Z` being `F`-local iff `Hom_C(U, Z) = 0` for
every `F`-acyclic `U`), let `E(P) ⊆ C_2` be the full subcategory of coherent morphisms
`f : X → Y` whose cofiber `C(f)` is `F`-acyclic and whose target `1^* f` is `F`-local.

Using the canonical adjunctions `0_! ⊣ 0^*` and `1_! ⊣ 1^*` between `C` and `C_2` and the
canonical distinguished triangles
  `0_! (0^* f) --(ε_f)--> f --> 1_! (C(f)) --> Σ (0_! (0^* f))` in `C_2`
and
  `0^* f --(dia_2 f)--> 1^* f --> C(f) --> Σ (0^* f)` in `C`,
we state that:
1. The source functor `s_P = 0^*|_{E(P)} : E(P) → C` is fully faithful (for all `f, g ∈ E(P)`,
   `0^* : Hom_{C_2}(f, g) → Hom_C(0^* f, 0^* g)` is bijective).
2. The partial diagram functor `dia_2` restricts to a bijection
   `Hom_{C_2}(f, g) → ArrHom(dia_2 f, dia_2 g)` for all `f, g ∈ E(P)`.
3. Assuming every object of `C` admits a coherent `F`-localization in `E(P)`, the source
   functor `s_P : E(P) → C` is an equivalence of categories (fully faithful and essentially
   surjective).
-/

namespace OMA.S_mo_315479

universe u

/-- A preadditive category (enriched in abelian groups), with diagrammatic composition. -/
structure PreaddCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  zero : (X Y : Obj) → Hom X Y
  add : {X Y : Obj} → Hom X Y → Hom X Y → Hom X Y
  neg : {X Y : Obj} → Hom X Y → Hom X Y
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  neg_add_cancel : ∀ {X Y} (f : Hom X Y), add (neg f) f = zero X Y
  comp_add : ∀ {X Y Z} (f : Hom X Y) (g1 g2 : Hom Y Z),
    comp f (add g1 g2) = add (comp f g1) (comp f g2)
  add_comp : ∀ {X Y Z} (f1 f2 : Hom X Y) (g : Hom Y Z),
    comp (add f1 f2) g = add (comp f1 g) (comp f2 g)

/-- An isomorphism between two objects in a preadditive category. -/
structure Iso {C : PreaddCat.{u}} (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

/-- An additive functor between preadditive categories. -/
structure AddFunctor (C D : PreaddCat.{u}) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)
  map_add : ∀ {X Y} (f g : C.Hom X Y), map (C.add f g) = D.add (map f) (map g)

/-- An adjunction `L ⊣ R` between additive functors. -/
structure Adjunction {C D : PreaddCat.{u}} (L : AddFunctor C D) (R : AddFunctor D C) where
  unit : (X : C.Obj) → C.Hom X (R.obj (L.obj X))
  counit : (Y : D.Obj) → D.Hom (L.obj (R.obj Y)) Y
  unit_nat : ∀ {X X'} (h : C.Hom X X'),
    C.comp h (unit X') = C.comp (unit X) (R.map (L.map h))
  counit_nat : ∀ {Y Y'} (k : D.Hom Y Y'),
    D.comp (L.map (R.map k)) (counit Y') = D.comp (counit Y) k
  left_tri : ∀ X, D.comp (L.map (unit X)) (counit (L.obj X)) = D.id (L.obj X)
  right_tri : ∀ Y, C.comp (unit (R.obj Y)) (R.map (counit Y)) = C.id (R.obj Y)

/-- Triangulated structure on a preadditive category: suspension `Σ`, desuspension `Σ⁻¹` with
    `Σ⁻¹ ⊣ Σ`, and distinguished triangles inducing exact hom-sequences. -/
structure TriangulatedData (D : PreaddCat.{u}) where
  shift : AddFunctor D D
  unshift : AddFunctor D D
  unshift_adj : Adjunction unshift shift
  DistTriangle : {X Y Z : D.Obj} → D.Hom X Y → D.Hom Y Z → D.Hom Z (shift.obj X) → Prop
  hom_exact_mid : ∀ {X Y Z : D.Obj} {a : D.Hom X Y} {b : D.Hom Y Z}
    {c : D.Hom Z (shift.obj X)},
    DistTriangle a b c → ∀ (g : D.Obj) (h : D.Hom Y g),
      D.comp a h = D.zero X g ↔ ∃ k : D.Hom Z g, D.comp b k = h
  hom_exact_left : ∀ {X Y Z : D.Obj} {a : D.Hom X Y} {b : D.Hom Y Z}
    {c : D.Hom Z (shift.obj X)},
    DistTriangle a b c → ∀ (g : D.Obj) (k : D.Hom X g),
      (∃ h : D.Hom Y g, D.comp a h = k) ↔
        D.comp c (shift.map k) = D.zero Z (shift.obj g)

/-- A morphism in the incoherent arrow category `C^2` between `f : X → Y` and `g : A → B`. -/
structure ArrHom {C : PreaddCat.{u}} {X Y A B : C.Obj}
    (f : C.Hom X Y) (g : C.Hom A B) where
  src : C.Hom X A
  tgt : C.Hom Y B
  sq : C.comp f tgt = C.comp src g

/-- The stable arrow derivator data at a finite poset `P`:
    `C = Sp(P)`, `C2 = Sp(2 × P)`, evaluation functors `0^*, 1^*` with left adjoints `0_!, 1_!`,
    the partial diagram functor `dia_2 : C2 → C^2`, and for every coherent morphism `f ∈ C2`
    its cofiber `C(f) ∈ C` fitting into the canonical distinguished triangles in `C2` and `C`. -/
structure ArrowDerivatorData where
  C : PreaddCat.{u}
  C2 : PreaddCat.{u}
  triC : TriangulatedData C
  triC2 : TriangulatedData C2
  eval0 : AddFunctor C2 C
  eval1 : AddFunctor C2 C
  lkan0 : AddFunctor C C2
  lkan1 : AddFunctor C C2
  adj0 : Adjunction lkan0 eval0
  adj1 : Adjunction lkan1 eval1
  eval1_shift : ∀ g : C2.Obj, Iso (eval1.obj (triC2.shift.obj g)) (triC.shift.obj (eval1.obj g))
  diaObj : (f : C2.Obj) → C.Hom (eval0.obj f) (eval1.obj f)
  diaMap_comm : ∀ {f g : C2.Obj} (φ : C2.Hom f g),
    C.comp (diaObj f) (eval1.map φ) = C.comp (eval0.map φ) (diaObj g)
  cofib : C2.Obj → C.Obj
  coh_tri_to : (f : C2.Obj) → C2.Hom f (lkan1.obj (cofib f))
  coh_tri_conn : (f : C2.Obj) → C2.Hom (lkan1.obj (cofib f)) (triC2.shift.obj (lkan0.obj (eval0.obj f)))
  coh_tri_dist : ∀ f : C2.Obj,
    triC2.DistTriangle (adj0.counit f) (coh_tri_to f) (coh_tri_conn f)
  incoh_tri_to : (f : C2.Obj) → C.Hom (eval1.obj f) (cofib f)
  incoh_tri_conn : (f : C2.Obj) → C.Hom (cofib f) (triC.shift.obj (eval0.obj f))
  incoh_tri_dist : ∀ f : C2.Obj,
    triC.DistTriangle (diaObj f) (incoh_tri_to f) (incoh_tri_conn f)

/-- The action of the partial diagram functor `dia_2 : C2 → C^2` on morphisms. -/
def diaMap (D : ArrowDerivatorData.{u}) {f g : D.C2.Obj} (φ : D.C2.Hom f g) :
    ArrHom (D.diaObj f) (D.diaObj g) :=
  ⟨D.eval0.map φ, D.eval1.map φ, D.diaMap_comm φ⟩

/-- Bousfield `F`-localization data on `C = Sp(P)`: a class of `F`-acyclic objects closed under
    `Σ⁻¹`, with every object admitting a coherent `F`-localization in `C2`. -/
structure BousfieldData (D : ArrowDerivatorData.{u}) where
  IsAcyclic : D.C.Obj → Prop
  acyclic_unshift : ∀ U, IsAcyclic U → IsAcyclic (D.triC.unshift.obj U)
  has_localization : ∀ X : D.C.Obj, ∃ f : D.C2.Obj,
    IsAcyclic (D.cofib f) ∧
    (∀ U, IsAcyclic U → ∀ h : D.C.Hom U (D.eval1.obj f), h = D.C.zero U (D.eval1.obj f)) ∧
    Nonempty (Iso (D.eval0.obj f) X)

/-- An object `Z ∈ C` is `F`-local iff `Hom_C(U, Z) = 0` for every `F`-acyclic `U`. -/
def IsLocal {D : ArrowDerivatorData.{u}} (B : BousfieldData D) (Z : D.C.Obj) : Prop :=
  ∀ U, B.IsAcyclic U → ∀ h : D.C.Hom U Z, h = D.C.zero U Z

/-- A coherent morphism `f ∈ C2` lies in the localization subcategory `E(P)` iff its cofiber
    `C(f)` is `F`-acyclic (so `f` is an `F`-equivalence) and its target `1^* f` is `F`-local. -/
def IsFLoc {D : ArrowDerivatorData.{u}} (B : BousfieldData D) (f : D.C2.Obj) : Prop :=
  B.IsAcyclic (D.cofib f) ∧ IsLocal B (D.eval1.obj f)

/-- Bijectivity of a function `α → β`. -/
def IsBijective {α β : Type u} (fn : α → β) : Prop :=
  (∀ x y, fn x = fn y → x = y) ∧ (∀ b, ∃ a, fn a = b)

/-- Main theorem (MO 315479):
    For any stable arrow derivator data `D` with Bousfield localization data `B`:
    1. For all `f, g ∈ E(P)` (`IsFLoc B f` and `IsFLoc B g`), the source functor
       `s_P = 0^* : Hom_{C2}(f, g) → Hom_C(0^* f, 0^* g)` is bijective (full and faithful).
    2. For all `f, g ∈ E(P)`, the partial diagram map
       `dia_2 : Hom_{C2}(f, g) → ArrHom(dia_2 f, dia_2 g)` is bijective.
    3. The source functor `s_P : E(P) → C` is essentially surjective (hence an equivalence of
       categories together with part 1). -/
theorem main :
    ∀ (D : ArrowDerivatorData.{u}) (B : BousfieldData D),
      (∀ (f g : D.C2.Obj), IsFLoc B f → IsFLoc B g →
        IsBijective (fun φ : D.C2.Hom f g => D.eval0.map φ)) ∧
      (∀ (f g : D.C2.Obj), IsFLoc B f → IsFLoc B g →
        IsBijective (fun φ : D.C2.Hom f g => diaMap D φ)) ∧
      (∀ X : D.C.Obj, ∃ f : D.C2.Obj, IsFLoc B f ∧ Nonempty (Iso (D.eval0.obj f) X)) := by
  sorry

end OMA.S_mo_315479
