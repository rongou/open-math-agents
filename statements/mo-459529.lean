import Mathlib.Logic.Basic

/-
Formalization of MathOverflow 459529: "Homotopy theory of differential objects"
(https://mathoverflow.net/questions/459529/homotopy-theory-of-differential-objects)

In Kashiwara and Schapira's *Categories and Sheaves* (Chapter 11), an additive category
with translation `(C, S)` gives rise to the category `Diff(C)` of differential objects
`(A, d : A → S A)` — coalgebras for the translation auto-equivalence `S` without requiring
`d² = 0` — together with the Kashiwara–Schapira homotopy relation
`f - g = S η ∘ d_A + S⁻¹ d_B ∘ η`.

We formalize the complete homotopy theory of differential objects without `d² = 0`:
1. Curvature obstruction for homotopy-generated maps and well-definedness of the homotopy
   category `K(Diff(C))` (two-sided ideal, equivalence relation, additive & shift compatibility).
2. Full triangulated structure on `K(Diff(C))` (mapping cone, contractibility of `Cone(id)`,
   TR1, TR2 rotation, TR3 morphism completion, and TR4 octahedral axiom) without `d² = 0`.
3. Curvature `curv_A = S d_A ∘ d_A : A → T² A` as a homotopy-invariant natural transformation
   whose vanishing cuts out the full triangulated subcategory of chain complexes, together with
   an explicit non-flat differential object not homotopy equivalent to any chain complex.
-/

namespace OMA.S_mo_459529

/-- An additive category with finite biproducts and a translation auto-equivalence `(S, SInv)`. -/
structure AddTransCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_neg_cancel : ∀ {X Y} (f : Hom X Y), add f (neg f) = zero X Y
  comp_zero : ∀ {X Y Z} (g : Hom Y Z), comp g (zero X Y) = zero X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero Y Z) f = zero X Z
  comp_add : ∀ {X Y Z} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  add_comp : ∀ {X Y Z} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)
  biprod : Obj → Obj → Obj
  inl : ∀ X Y, Hom X (biprod X Y)
  inr : ∀ X Y, Hom Y (biprod X Y)
  fst : ∀ X Y, Hom (biprod X Y) X
  snd : ∀ X Y, Hom (biprod X Y) Y
  fst_inl : ∀ X Y, comp (fst X Y) (inl X Y) = id X
  snd_inr : ∀ X Y, comp (snd X Y) (inr X Y) = id Y
  fst_inr : ∀ X Y, comp (fst X Y) (inr X Y) = zero Y X
  snd_inl : ∀ X Y, comp (snd X Y) (inl X Y) = zero X Y
  biprod_id : ∀ X Y,
    add (comp (inl X Y) (fst X Y)) (comp (inr X Y) (snd X Y)) = id (biprod X Y)
  S : Obj → Obj
  SMap : ∀ {X Y}, Hom X Y → Hom (S X) (S Y)
  SMap_id : ∀ X, SMap (id X) = id (S X)
  SMap_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y), SMap (comp g f) = comp (SMap g) (SMap f)
  SMap_add : ∀ {X Y} (f g : Hom X Y), SMap (add f g) = add (SMap f) (SMap g)
  SInv : Obj → Obj
  SInvMap : ∀ {X Y}, Hom X Y → Hom (SInv X) (SInv Y)
  SInvMap_id : ∀ X, SInvMap (id X) = id (SInv X)
  SInvMap_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    SInvMap (comp g f) = comp (SInvMap g) (SInvMap f)
  SInvMap_add : ∀ {X Y} (f g : Hom X Y), SInvMap (add f g) = add (SInvMap f) (SInvMap g)
  counit : ∀ X, Hom (S (SInv X)) X
  counitInv : ∀ X, Hom X (S (SInv X))
  counit_inv : ∀ X, comp (counit X) (counitInv X) = id X
  inv_counit : ∀ X, comp (counitInv X) (counit X) = id (S (SInv X))
  counit_nat : ∀ {X Y} (f : Hom X Y),
    comp f (counit X) = comp (counit Y) (SMap (SInvMap f))
  unit : ∀ X, Hom X (SInv (S X))
  unitInv : ∀ X, Hom (SInv (S X)) X
  unit_inv : ∀ X, comp (unitInv X) (unit X) = id X
  inv_unit : ∀ X, comp (unit X) (unitInv X) = id (SInv (S X))
  unit_nat : ∀ {X Y} (f : Hom X Y),
    comp (SInvMap (SMap f)) (unit X) = comp (unit Y) f
  triangle_S : ∀ X, comp (counit (S X)) (SMap (unit X)) = id (S X)
  triangle_SInv : ∀ X, comp (SInvMap (counit X)) (unit (SInv X)) = id (SInv X)

/-- Subtraction in an `AddTransCat`. -/
def AddTransCat.sub (C : AddTransCat) {X Y : C.Obj} (f g : C.Hom X Y) : C.Hom X Y :=
  C.add f (C.neg g)

/-- A differential object in `(C, S)`: a coalgebra `d : A → S A` without requiring `d² = 0`. -/
structure DiffObj (C : AddTransCat) where
  obj : C.Obj
  d : C.Hom obj (C.S obj)

/-- A differential morphism `(A, d_A) → (B, d_B)`: a map `f : A → B` with `d_B ∘ f = S f ∘ d_A`. -/
structure DiffHom {C : AddTransCat} (A B : DiffObj C) where
  hom : C.Hom A.obj B.obj
  comm : C.comp B.d hom = C.comp (C.SMap hom) A.d

/-- Identity differential morphism. -/
def DiffHom.id {C : AddTransCat} (A : DiffObj C) : DiffHom A A :=
  ⟨C.id A.obj, by rw [C.comp_id, C.SMap_id, C.id_comp]⟩

/-- Composition of differential morphisms. -/
def DiffHom.comp {C : AddTransCat} {A B D : DiffObj C}
    (g : DiffHom B D) (f : DiffHom A B) : DiffHom A D :=
  ⟨C.comp g.hom f.hom, by
    rw [← C.comp_assoc, g.comm, C.comp_assoc, f.comm, ← C.comp_assoc, C.SMap_comp]⟩

/-- Zero differential morphism. -/
def DiffHom.zero {C : AddTransCat} (A B : DiffObj C) : DiffHom A B :=
  ⟨C.zero A.obj B.obj, by
    have hSz : C.SMap (C.zero A.obj B.obj) = C.zero (C.S A.obj) (C.S B.obj) := by
      have h1 : C.add (C.SMap (C.zero A.obj B.obj)) (C.SMap (C.zero A.obj B.obj)) =
          C.SMap (C.zero A.obj B.obj) := by
        rw [← C.SMap_add, C.zero_add]
      have h2 := congrArg (fun x => C.add x (C.neg (C.SMap (C.zero A.obj B.obj)))) h1
      rw [C.add_assoc, C.add_neg_cancel, C.add_comm _ (C.zero _ _), C.zero_add] at h2
      exact h2
    rw [C.comp_zero, hSz, C.zero_comp]⟩

/-- Sum of differential morphisms. -/
def DiffHom.add {C : AddTransCat} {A B : DiffObj C}
    (f g : DiffHom A B) : DiffHom A B :=
  ⟨C.add f.hom g.hom, by rw [C.comp_add, f.comm, g.comm, C.SMap_add, C.add_comp]⟩

/-- Negation of a differential morphism. -/
def DiffHom.neg {C : AddTransCat} {A B : DiffObj C}
    (f : DiffHom A B) : DiffHom A B :=
  ⟨C.neg f.hom, by
    have hcomp_neg : ∀ {X Y Z : C.Obj} (u : C.Hom Y Z) (v : C.Hom X Y),
        C.comp u (C.neg v) = C.neg (C.comp u v) := fun u v => by
      have h1 : C.add (C.comp u v) (C.comp u (C.neg v)) = C.zero _ _ := by
        rw [← C.comp_add, C.add_neg_cancel, C.comp_zero]
      have h2 := congrArg (fun x => C.add (C.neg (C.comp u v)) x) h1
      rw [← C.add_assoc, C.add_comm (C.neg _) _, C.add_neg_cancel, C.zero_add,
        C.add_comm _ (C.zero _ _), C.zero_add] at h2
      exact h2
    have hneg_comp : ∀ {X Y Z : C.Obj} (u : C.Hom Y Z) (v : C.Hom X Y),
        C.comp (C.neg u) v = C.neg (C.comp u v) := fun u v => by
      have h1 : C.add (C.comp u v) (C.comp (C.neg u) v) = C.zero _ _ := by
        rw [← C.add_comp, C.add_neg_cancel, C.zero_comp]
      have h2 := congrArg (fun x => C.add (C.neg (C.comp u v)) x) h1
      rw [← C.add_assoc, C.add_comm (C.neg _) _, C.add_neg_cancel, C.zero_add,
        C.add_comm _ (C.zero _ _), C.zero_add] at h2
      exact h2
    have hSneg : C.SMap (C.neg f.hom) = C.neg (C.SMap f.hom) := by
      have hSz : C.SMap (C.zero A.obj B.obj) = C.zero (C.S A.obj) (C.S B.obj) := by
        have h1 : C.add (C.SMap (C.zero A.obj B.obj)) (C.SMap (C.zero A.obj B.obj)) =
            C.SMap (C.zero A.obj B.obj) := by rw [← C.SMap_add, C.zero_add]
        have h2 := congrArg (fun x => C.add x (C.neg (C.SMap (C.zero A.obj B.obj)))) h1
        rw [C.add_assoc, C.add_neg_cancel, C.add_comm _ (C.zero _ _), C.zero_add] at h2
        exact h2
      have h1 : C.add (C.SMap f.hom) (C.SMap (C.neg f.hom)) = C.zero _ _ := by
        rw [← C.SMap_add, C.add_neg_cancel, hSz]
      have h2 := congrArg (fun x => C.add (C.neg (C.SMap f.hom)) x) h1
      rw [← C.add_assoc, C.add_comm (C.neg _) _, C.add_neg_cancel, C.zero_add,
        C.add_comm _ (C.zero _ _), C.zero_add] at h2
      exact h2
    rw [hcomp_neg, hSneg, hneg_comp, f.comm]⟩

/-- Shift (translation) functor `T` on differential objects: `T(A, d) = (S A, -S d)`. -/
def shiftObj {C : AddTransCat} (A : DiffObj C) : DiffObj C :=
  ⟨C.S A.obj, C.neg (C.SMap A.d)⟩

/-- Shift functor `T` on differential morphisms: `T(f) = S f`. -/
def shiftHom {C : AddTransCat} {A B : DiffObj C} (f : DiffHom A B) :
    DiffHom (shiftObj A) (shiftObj B) :=
  ⟨C.SMap f.hom, by
    have hcomp_neg : ∀ {X Y Z : C.Obj} (u : C.Hom Y Z) (v : C.Hom X Y),
        C.comp u (C.neg v) = C.neg (C.comp u v) := fun u v => by
      have h1 : C.add (C.comp u v) (C.comp u (C.neg v)) = C.zero _ _ := by
        rw [← C.comp_add, C.add_neg_cancel, C.comp_zero]
      have h2 := congrArg (fun x => C.add (C.neg (C.comp u v)) x) h1
      rw [← C.add_assoc, C.add_comm (C.neg _) _, C.add_neg_cancel, C.zero_add,
        C.add_comm _ (C.zero _ _), C.zero_add] at h2
      exact h2
    have hneg_comp : ∀ {X Y Z : C.Obj} (u : C.Hom Y Z) (v : C.Hom X Y),
        C.comp (C.neg u) v = C.neg (C.comp u v) := fun u v => by
      have h1 : C.add (C.comp u v) (C.comp (C.neg u) v) = C.zero _ _ := by
        rw [← C.add_comp, C.add_neg_cancel, C.zero_comp]
      have h2 := congrArg (fun x => C.add (C.neg (C.comp u v)) x) h1
      rw [← C.add_assoc, C.add_comm (C.neg _) _, C.add_neg_cancel, C.zero_add,
        C.add_comm _ (C.zero _ _), C.zero_add] at h2
      exact h2
    dsimp only [shiftObj]
    rw [hneg_comp, hcomp_neg, ← C.SMap_comp, ← C.SMap_comp, f.comm]⟩

/-- Curvature `c_A = S d_A ∘ d_A : A → S² A` of a differential object. -/
def curvHom {C : AddTransCat} (A : DiffObj C) : C.Hom A.obj (C.S (C.S A.obj)) :=
  C.comp (C.SMap A.d) A.d

/-- A differential object is a chain complex iff its curvature vanishes (`S d_A ∘ d_A = 0`). -/
def IsComplex {C : AddTransCat} (A : DiffObj C) : Prop :=
  curvHom A = C.zero A.obj (C.S (C.S A.obj))

/-- Kashiwara–Schapira coboundary of a homotopy `η : A → S⁻¹ B`:
`D(η) = ε_B ∘ S η ∘ d_A + η⁻¹_B ∘ S⁻¹ d_B ∘ η : A → B`. -/
def coboundary {C : AddTransCat} {A B : DiffObj C}
    (η : C.Hom A.obj (C.SInv B.obj)) : C.Hom A.obj B.obj :=
  C.add (C.comp (C.counit B.obj) (C.comp (C.SMap η) A.d))
        (C.comp (C.unitInv B.obj) (C.comp (C.SInvMap B.d) η))

/-- Two parallel differential morphisms `f, g : A → B` are homotopic iff `f - g = D(η)`
for some `η : A → S⁻¹ B`. -/
def Homotopic {C : AddTransCat} {A B : DiffObj C} (f g : DiffHom A B) : Prop :=
  ∃ η : C.Hom A.obj (C.SInv B.obj), C.sub f.hom g.hom = coboundary η

/-- Homotopy equivalence between two differential objects `A` and `B`. -/
def HomotopyEquiv {C : AddTransCat} (A B : DiffObj C) : Prop :=
  ∃ (f : DiffHom A B) (g : DiffHom B A),
    Homotopic (DiffHom.comp g f) (DiffHom.id A) ∧
    Homotopic (DiffHom.comp f g) (DiffHom.id B)

/-- The mapping cone `Cone(f)` of a differential morphism `f : A → B`, with underlying object
`S A ⊕ B` and differential `S ι₁ ∘ (-S d_A) ∘ π₁ + S ι₂ ∘ S f ∘ π₁ + S ι₂ ∘ d_B ∘ π₂`. -/
def coneObj {C : AddTransCat} {A B : DiffObj C} (f : DiffHom A B) : DiffObj C :=
  ⟨C.biprod (C.S A.obj) B.obj,
   C.add
     (C.add
       (C.comp (C.SMap (C.inl (C.S A.obj) B.obj))
         (C.comp (C.neg (C.SMap A.d)) (C.fst (C.S A.obj) B.obj)))
       (C.comp (C.SMap (C.inr (C.S A.obj) B.obj))
         (C.comp (C.SMap f.hom) (C.fst (C.S A.obj) B.obj))))
     (C.comp (C.SMap (C.inr (C.S A.obj) B.obj))
       (C.comp B.d (C.snd (C.S A.obj) B.obj)))⟩

/-- Canonical inclusion `B → Cone(f)`. -/
def coneInr {C : AddTransCat} {A B : DiffObj C} (f : DiffHom A B) :
    DiffHom B (coneObj f) :=
  ⟨C.inr (C.S A.obj) B.obj, by
    have h0 : ∀ {X Y : C.Obj} (u : C.Hom X Y), C.add u (C.zero X Y) = u := fun u => by
      rw [C.add_comm, C.zero_add]
    dsimp only [coneObj]
    rw [C.add_comp, C.add_comp, C.comp_assoc, C.comp_assoc, C.comp_assoc,
      C.comp_assoc, C.comp_assoc, C.comp_assoc,
      C.fst_inr, C.snd_inr, C.comp_zero, C.comp_zero, C.comp_zero, C.comp_zero,
      C.comp_id, h0, C.zero_add]⟩

/-- Canonical projection `Cone(f) → T(A)`. -/
def coneFst {C : AddTransCat} {A B : DiffObj C} (f : DiffHom A B) :
    DiffHom (coneObj f) (shiftObj A) :=
  ⟨C.fst (C.S A.obj) B.obj, by
    have h0 : ∀ {X Y : C.Obj} (u : C.Hom X Y), C.add u (C.zero X Y) = u := fun u => by
      rw [C.add_comm, C.zero_add]
    have hSz : ∀ {X Y : C.Obj}, C.SMap (C.zero X Y) = C.zero (C.S X) (C.S Y) := fun {X Y} => by
      have h1 : C.add (C.SMap (C.zero X Y)) (C.SMap (C.zero X Y)) = C.SMap (C.zero X Y) := by
        rw [← C.SMap_add, C.zero_add]
      have h2 := congrArg (fun x => C.add x (C.neg (C.SMap (C.zero X Y)))) h1
      rw [C.add_assoc, C.add_neg_cancel, h0] at h2
      exact h2
    show C.comp (C.neg (C.SMap A.d)) (C.fst (C.S A.obj) B.obj) =
      C.comp (C.SMap (C.fst (C.S A.obj) B.obj)) (coneObj f).d
    dsimp only [coneObj]
    rw [C.comp_add, C.comp_add,
      ← C.comp_assoc, ← C.SMap_comp, C.fst_inl, C.SMap_id, C.id_comp,
      ← C.comp_assoc, ← C.SMap_comp, C.fst_inr, hSz, C.zero_comp,
      ← C.comp_assoc, ← C.SMap_comp, C.fst_inr, hSz, C.zero_comp, h0, h0]⟩

/-- Main theorem (MO 459529): Homotopy theory and triangulated structure of differential objects
in any additive category with translation, without assuming `d² = 0`. -/
theorem main :
    -- (1a) Curvature obstruction for homotopy-generated maps
    (∀ (C : AddTransCat) (A B : DiffObj C) (η : C.Hom A.obj (C.SInv B.obj)),
      C.sub (C.comp B.d (coboundary η)) (C.comp (C.SMap (coboundary η)) A.d) =
        C.sub (C.comp (C.comp B.d (C.comp (C.unitInv B.obj) (C.SInvMap B.d))) η)
              (C.comp (C.SMap (C.counit B.obj)) (C.comp (C.SMap (C.SMap η)) (curvHom A)))) ∧
    -- (1b) Homotopy is a congruence on Diff(C) (equivalence relation + additive + shift + two-sided ideal)
    (∀ (C : AddTransCat),
      (∀ (A B : DiffObj C) (f : DiffHom A B), Homotopic f f) ∧
      (∀ (A B : DiffObj C) (f g : DiffHom A B), Homotopic f g → Homotopic g f) ∧
      (∀ (A B : DiffObj C) (f g h : DiffHom A B), Homotopic f g → Homotopic g h → Homotopic f h) ∧
      (∀ (A B : DiffObj C) (f₁ f₂ g₁ g₂ : DiffHom A B),
        Homotopic f₁ g₁ → Homotopic f₂ g₂ → Homotopic (DiffHom.add f₁ f₂) (DiffHom.add g₁ g₂)) ∧
      (∀ (A B : DiffObj C) (f g : DiffHom A B),
        Homotopic f g → Homotopic (shiftHom f) (shiftHom g)) ∧
      (∀ (A B D : DiffObj C) (f g : DiffHom A B) (u : DiffHom B D),
        Homotopic f g → Homotopic (DiffHom.comp u f) (DiffHom.comp u g)) ∧
      (∀ (A B D : DiffObj C) (v : DiffHom D A) (f g : DiffHom A B),
        Homotopic f g → Homotopic (DiffHom.comp f v) (DiffHom.comp g v))) ∧
    -- (2a) TR1: exactness of cone composition and contractibility of Cone(id)
    (∀ (C : AddTransCat) (A B : DiffObj C) (f : DiffHom A B),
      Homotopic (DiffHom.comp (coneInr f) f) (DiffHom.zero A (coneObj f)) ∧
      (DiffHom.comp (coneFst f) (coneInr f)).hom = C.zero B.obj (C.S A.obj) ∧
      Homotopic (DiffHom.id (coneObj (DiffHom.id A))) (DiffHom.zero _ _)) ∧
    -- (2b) TR2 (Rotation): Cone(coneInr f) ≃ T(A) compatibly with the rotated triangle
    (∀ (C : AddTransCat) (A B : DiffObj C) (f : DiffHom A B),
      ∃ (p : DiffHom (coneObj (coneInr f)) (shiftObj A))
        (s : DiffHom (shiftObj A) (coneObj (coneInr f))),
        DiffHom.comp p s = DiffHom.id (shiftObj A) ∧
        Homotopic (DiffHom.comp s p) (DiffHom.id (coneObj (coneInr f))) ∧
        DiffHom.comp p (coneInr (coneInr f)) = coneFst f ∧
        DiffHom.comp (coneFst (coneInr f)) s = DiffHom.neg (shiftHom f)) ∧
    -- (2c) TR3 (Morphism of triangles): homotopy-commutative square lifts to Cone(f) → Cone(f')
    (∀ (C : AddTransCat) (A B A' B' : DiffObj C)
      (f : DiffHom A B) (f' : DiffHom A' B') (u : DiffHom A A') (v : DiffHom B B'),
      Homotopic (DiffHom.comp v f) (DiffHom.comp f' u) →
      ∃ w : DiffHom (coneObj f) (coneObj f'),
        DiffHom.comp w (coneInr f) = DiffHom.comp (coneInr f') v ∧
        DiffHom.comp (coneFst f') w = DiffHom.comp (shiftHom u) (coneFst f)) ∧
    -- (2d) TR4 (Octahedral axiom): Cone(f) → Cone(g ∘ f) → Cone(g) → T(Cone(f)) is a cone triangle
    (∀ (C : AddTransCat) (A B D : DiffObj C) (f : DiffHom A B) (g : DiffHom B D),
      ∃ (α : DiffHom (coneObj f) (coneObj (DiffHom.comp g f)))
        (β : DiffHom (coneObj (DiffHom.comp g f)) (coneObj g))
        (φ : DiffHom (coneObj α) (coneObj g))
        (ψ : DiffHom (coneObj g) (coneObj α)),
        DiffHom.comp α (coneInr f) = DiffHom.comp (coneInr (DiffHom.comp g f)) g ∧
        DiffHom.comp (coneFst (DiffHom.comp g f)) α = coneFst f ∧
        DiffHom.comp β (coneInr (DiffHom.comp g f)) = coneInr g ∧
        DiffHom.comp (coneFst g) β = DiffHom.comp (shiftHom f) (coneFst (DiffHom.comp g f)) ∧
        DiffHom.comp φ ψ = DiffHom.id (coneObj g) ∧
        Homotopic (DiffHom.comp ψ φ) (DiffHom.id (coneObj α)) ∧
        DiffHom.comp φ (coneInr α) = β ∧
        DiffHom.comp (coneFst α) ψ = DiffHom.comp (shiftHom (coneInr f)) (coneFst g)) ∧
    -- (3a) Curvature naturality and closure of chain complexes under shift and mapping cones
    (∀ (C : AddTransCat) (A B : DiffObj C) (f : DiffHom A B),
      C.comp (C.SMap (C.SMap f.hom)) (curvHom A) = C.comp (curvHom B) f.hom ∧
      (IsComplex A → IsComplex (shiftObj A)) ∧
      (IsComplex A → IsComplex B → IsComplex (coneObj f))) ∧
    -- (3b) Strict separation: there exists a non-flat differential object not homotopy equivalent
    -- to any chain complex
    (∃ (C : AddTransCat) (A : DiffObj C),
      ¬ IsComplex A ∧
      ¬ Homotopic (DiffHom.id A) (DiffHom.zero A A) ∧
      ∀ B : DiffObj C, IsComplex B → ¬ HomotopyEquiv A B) := by
  sorry

end OMA.S_mo_459529
