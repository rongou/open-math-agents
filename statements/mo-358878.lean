import Mathlib.Logic.Basic

/-!
# Representability of Morphisms of Stacks and Presheaves (`mo-358878`)

This file formalizes the compatibility between the definitions of representability of a
morphism `F : X -> Y` of categories fibered in groupoids / prestacks / presheaves over a
base category `C`:
1. **Yoneda correspondence**: pulling back `F : X -> Y` along a morphism `G : h_S -> Y`
   agrees up to natural isomorphism with pulling back along the object `y = G_S(id_S) ∈ Y(S)`.
2. **Identity representability**: `id_X : X -> X` is representable (`X ×_{X, y} h_S ≅ h_S`).
3. **Base change stability**: if `F : X -> Y` is representable, then for any morphism
   `H : Z -> Y`, the projection `X ×_Y Z -> Z` is representable (via the pasting law).
4. **Composition stability**: if `F : X -> Y` and `G : Y -> Z` are representable, then
   `G ∘ F : X -> Z` is representable.
5. **Discrete 2-fiber product reduction**: when the target groupoid fibers are discrete
   (every isomorphism witnesses equality and endomorphisms are unique), the 2-fiber
   product `Σ (x, f), Iso(F x, f^* y)` is naturally equivalent to the 1-categorical
   fiber product `{(x, f) | F x = f^* y}`.
-/

namespace OMA.S_mo_358878

/-- Category axioms on `(Obj, Hom, cid, ccomp)`. -/
def IsCategory {Obj : Type} (Hom : Obj → Obj → Type)
    (cid : ∀ X : Obj, Hom X X)
    (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z) : Prop :=
  (∀ X Y : Obj, ∀ f : Hom X Y, ccomp X Y Y (cid Y) f = f) ∧
  (∀ X Y : Obj, ∀ f : Hom X Y, ccomp X X Y f (cid X) = f) ∧
  (∀ W X Y Z : Obj, ∀ (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    ccomp W Y Z h (ccomp W X Y g f) = ccomp W X Z (ccomp X Y Z h g) f)

/-- Contravariant functor (presheaf) axioms on `(F, map)`. -/
def IsPresheaf {Obj : Type} {Hom : Obj → Obj → Type}
    (cid : ∀ X : Obj, Hom X X)
    (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z)
    (F : Obj → Type) (map : ∀ A B : Obj, Hom A B → F B → F A) : Prop :=
  (∀ X : Obj, ∀ x : F X, map X X (cid X) x = x) ∧
  (∀ X Y Z : Obj, ∀ (g : Hom Y Z) (f : Hom X Y) (z : F Z),
    map X Z (ccomp X Y Z g f) z = map X Y f (map Y Z g z))

/-- Natural transformation between presheaves `X` and `Y`. -/
def IsNatTrans {Obj : Type} {Hom : Obj → Obj → Type}
    {X Y : Obj → Type}
    (mapX : ∀ A B : Obj, Hom A B → X B → X A)
    (mapY : ∀ A B : Obj, Hom A B → Y B → Y A)
    (η : ∀ T : Obj, X T → Y T) : Prop :=
  ∀ (A B : Obj) (f : Hom A B) (x : X B), η A (mapX A B f x) = mapY A B f (η B x)

/-- Natural isomorphism between presheaves `X` and `Y`. -/
def IsNatIso {Obj : Type} {Hom : Obj → Obj → Type}
    {X Y : Obj → Type}
    (mapX : ∀ A B : Obj, Hom A B → X B → X A)
    (mapY : ∀ A B : Obj, Hom A B → Y B → Y A)
    (η : ∀ T : Obj, X T → Y T) : Prop :=
  IsNatTrans mapX mapY η ∧
  ∃ θ : ∀ T : Obj, Y T → X T,
    IsNatTrans mapY mapX θ ∧
    (∀ T : Obj, ∀ x : X T, θ T (η T x) = x) ∧
    (∀ T : Obj, ∀ y : Y T, η T (θ T y) = y)

/-- Fiber product presheaf `(X ×_Y Z)(T) = {(x, z) ∈ X(T) × Z(T) | F_T x = G_T z}`. -/
def FibProd {Obj : Type} (X Y Z : Obj → Type)
    (F : ∀ T : Obj, X T → Y T) (G : ∀ T : Obj, Z T → Y T) (T : Obj) : Type :=
  { p : X T × Z T // F T p.1 = G T p.2 }

/-- Restriction map on a fiber product of presheaves. -/
def fibProdMap {Obj : Type} {Hom : Obj → Obj → Type}
    {X Y Z : Obj → Type}
    (mapX : ∀ A B : Obj, Hom A B → X B → X A)
    (mapY : ∀ A B : Obj, Hom A B → Y B → Y A)
    (mapZ : ∀ A B : Obj, Hom A B → Z B → Z A)
    (F : ∀ T : Obj, X T → Y T) (G : ∀ T : Obj, Z T → Y T)
    (hF : IsNatTrans mapX mapY F) (hG : IsNatTrans mapZ mapY G)
    (A B : Obj) (f : Hom A B) (p : FibProd X Y Z F G B) :
    FibProd X Y Z F G A :=
  ⟨(mapX A B f p.1.1, mapZ A B f p.1.2), by
    rw [hF A B f p.1.1, hG A B f p.1.2, p.2]⟩

/-- A presheaf `X` is representable if it is naturally isomorphic to `h_S = Hom(-, S)` for
some object `S` of `C`. -/
def IsRepresentable {Obj : Type} (Hom : Obj → Obj → Type)
    (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z)
    (X : Obj → Type) (mapX : ∀ A B : Obj, Hom A B → X B → X A) : Prop :=
  ∃ S : Obj, ∃ η : ∀ T : Obj, X T → Hom T S,
    IsNatIso mapX (fun A B f g => ccomp A B S g f) η

/-- A natural transformation `F : X -> Y` is representable if for every `S ∈ Ob(C)` and
every section `y ∈ Y(S)`, the fiber product `X ×_{Y, y} h_S` is representable. -/
def IsRepMorphism {Obj : Type} (Hom : Obj → Obj → Type)
    (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z)
    {X Y : Obj → Type}
    (mapX : ∀ A B : Obj, Hom A B → X B → X A)
    (mapY : ∀ A B : Obj, Hom A B → Y B → Y A)
    (F : ∀ T : Obj, X T → Y T) (hF : IsNatTrans mapX mapY F) : Prop :=
  ∀ (S : Obj) (y : Y S)
    (hy : IsNatTrans (fun A B f g => ccomp A B S g f) mapY (fun T f => mapY T S f y)),
    IsRepresentable Hom ccomp
      (FibProd X Y (fun T => Hom T S) F (fun T f => mapY T S f y))
      (fibProdMap mapX mapY (fun A B f g => ccomp A B S g f) F (fun T f => mapY T S f y) hF hy)

/-- Discrete 2-fiber product over `h_S -> Y` with fiberwise groupoid isomorphisms `Iso`. -/
def TwoFibProd {Obj : Type} (Hom : Obj → Obj → Type)
    (X Y : Obj → Type) (mapY : ∀ A B : Obj, Hom A B → Y B → Y A)
    (Iso : ∀ T : Obj, Y T → Y T → Type)
    (F : ∀ T : Obj, X T → Y T) (S : Obj) (y : Y S) (T : Obj) : Type :=
  Σ p : X T × Hom T S, Iso T (F T p.1) (mapY T S p.2 y)

/-- Main theorem: compatibility of representability definitions via Yoneda, identity
representability, base-change stability, composition stability, and discrete 2-fiber
product reduction. -/
theorem main :
    ∀ {Obj : Type} (Hom : Obj → Obj → Type)
      (cid : ∀ X : Obj, Hom X X)
      (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z)
      {X Y Z : Obj → Type}
      (mapX : ∀ A B : Obj, Hom A B → X B → X A)
      (mapY : ∀ A B : Obj, Hom A B → Y B → Y A)
      (mapZ : ∀ A B : Obj, Hom A B → Z B → Z A),
    IsCategory Hom cid ccomp →
    IsPresheaf cid ccomp X mapX →
    IsPresheaf cid ccomp Y mapY →
    IsPresheaf cid ccomp Z mapZ →
    -- (1) Yoneda correspondence: pulling back along G : h_S -> Y matches pulling back along G_S(id_S)
    (∀ (F : ∀ T : Obj, X T → Y T) (hF : IsNatTrans mapX mapY F)
       (S : Obj) (G : ∀ T : Obj, Hom T S → Y T)
       (hG : IsNatTrans (fun A B f g => ccomp A B S g f) mapY G),
      (∀ T : Obj, ∀ f : Hom T S, G T f = mapY T S f (G S (cid S))) ∧
      ∃ hy : IsNatTrans (fun A B f g => ccomp A B S g f) mapY
          (fun T f => mapY T S f (G S (cid S))),
      ∃ η : ∀ T : Obj,
          FibProd X Y (fun U => Hom U S) F G T →
          FibProd X Y (fun U => Hom U S) F (fun U f => mapY U S f (G S (cid S))) T,
        IsNatIso
          (fibProdMap mapX mapY (fun A B f g => ccomp A B S g f) F G hF hG)
          (fibProdMap mapX mapY (fun A B f g => ccomp A B S g f) F
            (fun U f => mapY U S f (G S (cid S))) hF hy)
          η) ∧
    -- (2) Identity morphism is representable
    (∀ hid : IsNatTrans mapX mapX (fun _ x => x),
      IsRepMorphism Hom ccomp mapX mapX (fun _ x => x) hid) ∧
    -- (3) Base change stability of representable morphisms
    (∀ (F : ∀ T : Obj, X T → Y T) (hF : IsNatTrans mapX mapY F)
       (H : ∀ T : Obj, Z T → Y T) (hH : IsNatTrans mapZ mapY H)
       (hπ : IsNatTrans (fibProdMap mapX mapY mapZ F H hF hH) mapZ (fun _ p => p.1.2)),
      IsRepMorphism Hom ccomp mapX mapY F hF →
      IsRepMorphism Hom ccomp (fibProdMap mapX mapY mapZ F H hF hH) mapZ
        (fun _ p => p.1.2) hπ) ∧
    -- (4) Composition stability of representable morphisms
    (∀ (F : ∀ T : Obj, X T → Y T) (hF : IsNatTrans mapX mapY F)
       (G : ∀ T : Obj, Y T → Z T) (hG : IsNatTrans mapY mapZ G)
       (hGF : IsNatTrans mapX mapZ (fun T x => G T (F T x))),
      IsRepMorphism Hom ccomp mapX mapY F hF →
      IsRepMorphism Hom ccomp mapY mapZ G hG →
      IsRepMorphism Hom ccomp mapX mapZ (fun T x => G T (F T x)) hGF) ∧
    -- (5) Discrete 2-fiber product reduces canonically to the 1-categorical fiber product
    (∀ (F : ∀ T : Obj, X T → Y T) (S : Obj) (y : Y S)
       (Iso : ∀ T : Obj, Y T → Y T → Type)
       (idIso : ∀ T : Obj, ∀ u : Y T, Iso T u u),
      (∀ T : Obj, ∀ u v : Y T, Iso T u v → u = v) →
      (∀ T : Obj, ∀ u : Y T, ∀ α : Iso T u u, α = idIso T u) →
      ∀ T : Obj,
        ∃ to1 : TwoFibProd Hom X Y mapY Iso F S y T →
            FibProd X Y (fun U => Hom U S) F (fun U f => mapY U S f y) T,
        ∃ to2 : FibProd X Y (fun U => Hom U S) F (fun U f => mapY U S f y) T →
            TwoFibProd Hom X Y mapY Iso F S y T,
          (∀ p, to2 (to1 p) = p) ∧ (∀ q, to1 (to2 q) = q)) := by
  sorry

end OMA.S_mo_358878
