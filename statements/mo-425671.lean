import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_425671

/-!
# Formalization of MO 425671: Index-Coclosure for Monoidal Categories

We formalize the category `Poly_C` (the coproduct completion of `C^op`), the notion of an
index-coclosure on a locally small category equipped with a bifunctor `⊗`, and its canonical
characterizations and examples:
1. Exact equivalence between index-coclosures, parametric left adjoints (Diers multi-adjoints)
   along the singleton embedding `yon : C → Poly_C^op`, and genuine left adjoints to the
   product-preserving extension `PolyMap (Y ⊗ -)` on the free product completion `Poly_C^op`.
2. Uniqueness of index-coclosures up to canonical natural isomorphism in `Poly_C`.
3. Preservation of all pullbacks and equalizers (connected limits) by `Y ⊗ -`.
4. Explicit index-coclosures for arbitrary Cartesian categories, extensive coproducts on `Set`,
   and the Dirichlet (`⊗_D`) and substitution (`◁`) products on `Poly_Set`.
-/

/-- A locally small category with objects in `Type 1` and morphisms in `Type 0`. -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A bifunctor `⊗ : C × C → C`. -/
structure Bifunctor (C : Cat) where
  obj : C.Obj → C.Obj → C.Obj
  map : ∀ {X X' Y Y' : C.Obj}, C.Hom X X' → C.Hom Y Y' → C.Hom (obj X Y) (obj X' Y')
  map_id : ∀ (X Y : C.Obj), map (C.id X) (C.id Y) = C.id (obj X Y)
  map_comp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (f₁ : C.Hom X₁ X₂) (f₂ : C.Hom X₂ X₃) (g₁ : C.Hom Y₁ Y₂) (g₂ : C.Hom Y₂ Y₃),
    map (C.comp f₁ f₂) (C.comp g₁ g₂) = C.comp (map f₁ g₁) (map f₂ g₂)

/-- Objects of `Poly_C`, the coproduct completion of `C^op`: pairs `(I, c : I → C)`. -/
structure PolyObj (C : Cat) where
  idx : Type 0
  dir : idx → C.Obj

/-- Morphisms in `Poly_C`: `Poly_C((I, c), (J, d)) = Π i : I, Σ j : J, C(d_j, c_i)`. -/
def PolyHom {C : Cat} (P Q : PolyObj C) : Type 0 :=
  ∀ i : P.idx, Σ j : Q.idx, C.Hom (Q.dir j) (P.dir i)

/-- Identity morphism in `Poly_C`. -/
def polyId {C : Cat} (P : PolyObj C) : PolyHom P P :=
  fun i => ⟨i, C.id (P.dir i)⟩

/-- Composition of morphisms in `Poly_C`. -/
def polyComp {C : Cat} {P Q R : PolyObj C}
    (φ : PolyHom P Q) (ψ : PolyHom Q R) : PolyHom P R :=
  fun i => ⟨(ψ (φ i).1).1, C.comp (ψ (φ i).1).2 (φ i).2⟩

/-- Isomorphism in `Poly_C`. -/
structure PolyIso {C : Cat} (P Q : PolyObj C) where
  toHom : PolyHom P Q
  invHom : PolyHom Q P
  left_inv : polyComp toHom invHom = polyId P
  right_inv : polyComp invHom toHom = polyId Q

/-- The singleton (Yoneda) object `(1, const Z)` in `Poly_C`. -/
def yonObj (C : Cat) (Z : C.Obj) : PolyObj C :=
  ⟨Unit, fun _ => Z⟩

/-- Action of the singleton embedding `yon : C → Poly_C^op` on morphisms `h : Z → Z'`. -/
def yonMap {C : Cat} {Z Z' : C.Obj} (h : C.Hom Z Z') :
    PolyHom (yonObj C Z') (yonObj C Z) :=
  fun _ => ⟨Unit.unit, h⟩

/-- The product-preserving extension of `Y ⊗ -` to `Poly_C` (objectwise on directions). -/
def polyTensorObj {C : Cat} (T : Bifunctor C) (Y : C.Obj) (Q : PolyObj C) :
    PolyObj C :=
  ⟨Q.idx, fun j => T.obj Y (Q.dir j)⟩

/-- Action of `PolyMap (Y ⊗ -)` on morphisms in `Poly_C`. -/
def polyTensorMap {C : Cat} (T : Bifunctor C) (Y : C.Obj)
    {Q Q' : PolyObj C} (ψ : PolyHom Q' Q) :
    PolyHom (polyTensorObj T Y Q') (polyTensorObj T Y Q) :=
  fun j' => ⟨(ψ j').1, T.map (C.id Y) (ψ j').2⟩

/-- An index-coclosure for `(C, ⊗)`: a functorial family `(I, c) : C^op × C → Poly_C` together with
a natural bijection `C(X, Y ⊗ Z) ≃ Σ i : I(X, Y), C(c_i, Z)`. -/
structure IndexCoclosure (C : Cat) (T : Bifunctor C) where
  obj : C.Obj → C.Obj → PolyObj C
  map : ∀ {X X' Y Y' : C.Obj}, C.Hom X' X → C.Hom Y Y' → PolyHom (obj X Y) (obj X' Y')
  map_id : ∀ (X Y : C.Obj), map (C.id X) (C.id Y) = polyId (obj X Y)
  map_comp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (f₁ : C.Hom X₂ X₁) (f₂ : C.Hom X₃ X₂) (g₁ : C.Hom Y₁ Y₂) (g₂ : C.Hom Y₂ Y₃),
    map (C.comp f₂ f₁) (C.comp g₁ g₂) = polyComp (map f₁ g₁) (map f₂ g₂)
  equiv : ∀ (X Y Z : C.Obj),
    C.Hom X (T.obj Y Z) ≃ Σ i : (obj X Y).idx, C.Hom ((obj X Y).dir i) Z
  nat : ∀ {X X' Y Y' Z Z' : C.Obj}
    (f : C.Hom X' X) (g : C.Hom Y Y') (h : C.Hom Z Z') (k : C.Hom X (T.obj Y Z)),
    equiv X' Y' Z' (C.comp f (C.comp k (T.map g h))) =
      ⟨(map f g (equiv X Y Z k).1).1,
        C.comp (map f g (equiv X Y Z k).1).2 (C.comp (equiv X Y Z k).2 h)⟩

/-- A parametric left adjoint (Diers multi-left-adjoint) to `⊗` along `yon : C → Poly_C^op`:
a functorial family `L : C × C^op → Poly_C^op` with natural bijection
`Poly_C^op(L(X, Y), yon(Z)) ≃ C(X, Y ⊗ Z)`. -/
structure ParametricLeftAdjoint (C : Cat) (T : Bifunctor C) where
  Lobj : C.Obj → C.Obj → PolyObj C
  Lmap : ∀ {X X' Y Y' : C.Obj}, C.Hom X' X → C.Hom Y Y' → PolyHom (Lobj X Y) (Lobj X' Y')
  Lmap_id : ∀ (X Y : C.Obj), Lmap (C.id X) (C.id Y) = polyId (Lobj X Y)
  Lmap_comp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (f₁ : C.Hom X₂ X₁) (f₂ : C.Hom X₃ X₂) (g₁ : C.Hom Y₁ Y₂) (g₂ : C.Hom Y₂ Y₃),
    Lmap (C.comp f₂ f₁) (C.comp g₁ g₂) = polyComp (Lmap f₁ g₁) (Lmap f₂ g₂)
  adjEquiv : ∀ (X Y Z : C.Obj),
    PolyHom (yonObj C Z) (Lobj X Y) ≃ C.Hom X (T.obj Y Z)
  adjNat : ∀ {X X' Y Y' Z Z' : C.Obj}
    (f : C.Hom X' X) (g : C.Hom Y Y') (h : C.Hom Z Z')
    (φ : PolyHom (yonObj C Z) (Lobj X Y)),
    adjEquiv X' Y' Z' (polyComp (yonMap h) (polyComp φ (Lmap f g))) =
      C.comp f (C.comp (adjEquiv X Y Z φ) (T.map g h))

/-- A full left adjoint on the free product completion `Poly_C^op` to `PolyMap (Y ⊗ -)` for a fixed
object `Y`, i.e., a functor `L : Poly_C → Poly_C` with natural bijection
`Poly_C^op(L P, Q) ≃ Poly_C^op(P, PolyMap(Y ⊗ -) Q)`. -/
structure PolyLeftAdjoint (C : Cat) (T : Bifunctor C) (Y : C.Obj) where
  Lobj : PolyObj C → PolyObj C
  Lmap : ∀ {P P' : PolyObj C}, PolyHom P P' → PolyHom (Lobj P) (Lobj P')
  Lmap_id : ∀ (P : PolyObj C), Lmap (polyId P) = polyId (Lobj P)
  Lmap_comp : ∀ {P₁ P₂ P₃ : PolyObj C} (φ : PolyHom P₁ P₂) (ψ : PolyHom P₂ P₃),
    Lmap (polyComp φ ψ) = polyComp (Lmap φ) (Lmap ψ)
  adjEquiv : ∀ (P Q : PolyObj C),
    PolyHom Q (Lobj P) ≃ PolyHom (polyTensorObj T Y Q) P
  adjNat : ∀ {P P' Q Q' : PolyObj C}
    (α : PolyHom P P') (β : PolyHom Q' Q) (φ : PolyHom Q (Lobj P)),
    adjEquiv P' Q' (polyComp β (polyComp φ (Lmap α))) =
      polyComp (polyTensorMap T Y β) (polyComp (adjEquiv P Q φ) α)

/-- A pullback cone over a cospan `A → D ← B` in `Cat`. -/
def IsPullback (C : Cat) {P A B D : C.Obj}
    (p₁ : C.Hom P A) (p₂ : C.Hom P B) (f : C.Hom A D) (g : C.Hom B D) : Prop :=
  C.comp p₁ f = C.comp p₂ g ∧
  ∀ {W : C.Obj} (u : C.Hom W A) (v : C.Hom W B),
    C.comp u f = C.comp v g →
    ∃! h : C.Hom W P, C.comp h p₁ = u ∧ C.comp h p₂ = v

/-- An equalizer fork for a parallel pair `f, g : A ⇉ B` in `Cat`. -/
def IsEqualizer (C : Cat) {E A B : C.Obj}
    (e : C.Hom E A) (f g : C.Hom A B) : Prop :=
  C.comp e f = C.comp e g ∧
  ∀ {W : C.Obj} (u : C.Hom W A),
    C.comp u f = C.comp u g →
    ∃! h : C.Hom W E, C.comp h e = u

/-- A binary Cartesian product structure on a category `C`. -/
structure HasBinaryProducts (C : Cat) where
  prod : C.Obj → C.Obj → C.Obj
  fst : ∀ (X Y : C.Obj), C.Hom (prod X Y) X
  snd : ∀ (X Y : C.Obj), C.Hom (prod X Y) Y
  pair : ∀ {W X Y : C.Obj}, C.Hom W X → C.Hom W Y → C.Hom W (prod X Y)
  pair_fst : ∀ {W X Y : C.Obj} (f : C.Hom W X) (g : C.Hom W Y),
    C.comp (pair f g) (fst X Y) = f
  pair_snd : ∀ {W X Y : C.Obj} (f : C.Hom W X) (g : C.Hom W Y),
    C.comp (pair f g) (snd X Y) = g
  pair_uniq : ∀ {W X Y : C.Obj} (h : C.Hom W (prod X Y)),
    pair (C.comp h (fst X Y)) (C.comp h (snd X Y)) = h

/-- The bifunctor induced by binary products on `C`. -/
def prodBifunctor {C : Cat} (P : HasBinaryProducts C) : Bifunctor C where
  obj := P.prod
  map f g := P.pair (C.comp (P.fst _ _) f) (C.comp (P.snd _ _) g)
  map_id X Y := by
    rw [C.comp_id, C.comp_id]
    have h := P.pair_uniq (C.id (P.prod X Y))
    rwa [C.id_comp, C.id_comp] at h
  map_comp f₁ f₂ g₁ g₂ := by
    have h := P.pair_uniq (C.comp (P.pair (C.comp (P.fst _ _) f₁) (C.comp (P.snd _ _) g₁))
      (P.pair (C.comp (P.fst _ _) f₂) (C.comp (P.snd _ _) g₂)))
    rw [← h]
    congr 1
    · calc C.comp (P.fst _ _) (C.comp f₁ f₂)
          = C.comp (C.comp (P.fst _ _) f₁) f₂ := (C.comp_assoc _ _ _).symm
        _ = C.comp (C.comp (P.pair (C.comp (P.fst _ _) f₁) (C.comp (P.snd _ _) g₁))
              (P.fst _ _)) f₂ := by rw [P.pair_fst]
        _ = C.comp (P.pair (C.comp (P.fst _ _) f₁) (C.comp (P.snd _ _) g₁))
              (C.comp (P.fst _ _) f₂) := C.comp_assoc _ _ _
        _ = C.comp (P.pair (C.comp (P.fst _ _) f₁) (C.comp (P.snd _ _) g₁))
              (C.comp (P.pair (C.comp (P.fst _ _) f₂) (C.comp (P.snd _ _) g₂))
                (P.fst _ _)) := by rw [P.pair_fst]
        _ = C.comp (C.comp (P.pair (C.comp (P.fst _ _) f₁) (C.comp (P.snd _ _) g₁))
              (P.pair (C.comp (P.fst _ _) f₂) (C.comp (P.snd _ _) g₂)))
              (P.fst _ _) := (C.comp_assoc _ _ _).symm
    · calc C.comp (P.snd _ _) (C.comp g₁ g₂)
          = C.comp (C.comp (P.snd _ _) g₁) g₂ := (C.comp_assoc _ _ _).symm
        _ = C.comp (C.comp (P.pair (C.comp (P.fst _ _) f₁) (C.comp (P.snd _ _) g₁))
              (P.snd _ _)) g₂ := by rw [P.pair_snd]
        _ = C.comp (P.pair (C.comp (P.fst _ _) f₁) (C.comp (P.snd _ _) g₁))
              (C.comp (P.snd _ _) g₂) := C.comp_assoc _ _ _
        _ = C.comp (P.pair (C.comp (P.fst _ _) f₁) (C.comp (P.snd _ _) g₁))
              (C.comp (P.pair (C.comp (P.fst _ _) f₂) (C.comp (P.snd _ _) g₂))
                (P.snd _ _)) := by rw [P.pair_snd]
        _ = C.comp (C.comp (P.pair (C.comp (P.fst _ _) f₁) (C.comp (P.snd _ _) g₁))
              (P.pair (C.comp (P.fst _ _) f₂) (C.comp (P.snd _ _) g₂)))
              (P.snd _ _) := (C.comp_assoc _ _ _).symm

/-- The category `Set` of small types and functions. -/
def SetCat : Cat where
  Obj := Type 0
  Hom A B := A → B
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The coproduct (disjoint union) bifunctor on `Set`. -/
def setSumBifunctor : Bifunctor SetCat where
  obj A B := Sum A B
  map f g := Sum.map f g
  map_id _ _ := funext fun x => by cases x <;> rfl
  map_comp _ _ _ _ := funext fun x => by cases x <;> rfl

/-- The category `Poly_C` as a `Cat`. -/
def PolyCat (C : Cat) : Cat where
  Obj := PolyObj C
  Hom := PolyHom
  id := polyId
  comp := polyComp
  id_comp φ := funext fun i => Sigma.ext rfl (heq_of_eq (C.comp_id (φ i).2))
  comp_id φ := funext fun i => Sigma.ext rfl (heq_of_eq (C.id_comp (φ i).2))
  comp_assoc φ ψ χ := funext fun i =>
    Sigma.ext rfl (heq_of_eq (C.comp_assoc (χ (ψ (φ i).1).1).2 (ψ (φ i).1).2 (φ i).2).symm)

/-- The Dirichlet tensor product `⊗_D` on `Poly_Set`:
`(B, q) ⊗_D (C, r) = (B × C, (b, c) ↦ q_b × r_c)`. -/
def polyDirichletBifunctor : Bifunctor (PolyCat SetCat) where
  obj P Q := ⟨P.idx × Q.idx, fun bc => P.dir bc.1 × Q.dir bc.2⟩
  map φ ψ := fun bc =>
    ⟨((φ bc.1).1, (ψ bc.2).1), fun pq => ((φ bc.1).2 pq.1, (ψ bc.2).2 pq.2)⟩
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl

/-- The substitution (composition) product `◁` on `Poly_Set`:
`(B, q) ◁ (C, r) = (Σ b : B, (q_b → C), (b, γ) ↦ Σ d : q_b, r_(γ d))`. -/
def polySubstBifunctor : Bifunctor (PolyCat SetCat) where
  obj P Q := ⟨Σ b : P.idx, P.dir b → Q.idx, fun bγ => Σ d : P.dir bγ.1, Q.dir (bγ.2 d)⟩
  map φ ψ := fun bγ =>
    ⟨⟨(φ bγ.1).1, fun d' => (ψ (bγ.2 ((φ bγ.1).2 d'))).1⟩,
      fun dr => ⟨(φ bγ.1).2 dr.1, (ψ (bγ.2 ((φ bγ.1).2 dr.1))).2 dr.2⟩⟩
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl

/--
Main theorem for MO 425671 (*Index-coclosure for monoidal categories, generalizing products and
lextensive coproducts*):
1. **Canonical characterization**: For any category `C` and bifunctor `T`, index-coclosures are
   in canonical bijection with parametric left adjoints (Diers multi-left-adjoints) along
   `yon : C → Poly_C^op`, and every index-coclosure extends to a full left adjoint to
   `PolyMap (Y ⊗ -)` on the free product completion `Poly_C^op`.
2. **Uniqueness**: Any two index-coclosures for `(C, T)` are canonically naturally isomorphic
   in `Poly_C`.
3. **Connected-limit preservation**: If `(C, T)` admits an index-coclosure, then `Y ⊗ -` preserves
   all pullbacks and all equalizers for every object `Y`.
4. **Canonical examples**: Arbitrary Cartesian categories `(C, ×)`, the extensive coproduct
   `(Set, +)`, and both the Dirichlet product `⊗_D` and substitution product `◁` on `Poly_Set`
   all admit explicit index-coclosures.
-/
theorem main :
    (∀ (C : Cat) (T : Bifunctor C),
      Nonempty (IndexCoclosure C T ≃ ParametricLeftAdjoint C T) ∧
      (IndexCoclosure C T → ∀ Y : C.Obj, Nonempty (PolyLeftAdjoint C T Y))) ∧
    (∀ (C : Cat) (T : Bifunctor C) (E₁ E₂ : IndexCoclosure C T),
      ∃ iso : ∀ X Y : C.Obj, PolyIso (E₁.obj X Y) (E₂.obj X Y),
        ∀ {X X' Y Y' : C.Obj} (f : C.Hom X' X) (g : C.Hom Y Y'),
          polyComp (E₁.map f g) (iso X' Y').toHom = polyComp (iso X Y).toHom (E₂.map f g)) ∧
    (∀ (C : Cat) (T : Bifunctor C),
      IndexCoclosure C T →
      ∀ Y : C.Obj,
        (∀ {P A B D : C.Obj} (p₁ : C.Hom P A) (p₂ : C.Hom P B)
            (f : C.Hom A D) (g : C.Hom B D),
          IsPullback C p₁ p₂ f g →
          IsPullback C (T.map (C.id Y) p₁) (T.map (C.id Y) p₂)
            (T.map (C.id Y) f) (T.map (C.id Y) g)) ∧
        (∀ {E A B : C.Obj} (e : C.Hom E A) (f g : C.Hom A B),
          IsEqualizer C e f g →
          IsEqualizer C (T.map (C.id Y) e) (T.map (C.id Y) f) (T.map (C.id Y) g))) ∧
    ((∀ (C : Cat) (P : HasBinaryProducts C),
        Nonempty (IndexCoclosure C (prodBifunctor P))) ∧
      Nonempty (IndexCoclosure SetCat setSumBifunctor) ∧
      Nonempty (IndexCoclosure (PolyCat SetCat) polyDirichletBifunctor) ∧
      Nonempty (IndexCoclosure (PolyCat SetCat) polySubstBifunctor)) := by
  sorry

end OMA.S_mo_425671
