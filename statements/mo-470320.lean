import Mathlib.Init

namespace OMA.S_mo_470320

/-!
# Animated Rings and Connective E_∞-Rings: Adjoints on Discrete Objects (MO-470320)

Let `R` be a discrete commutative ring, and let `Θ : CAlg^{an}_R → CAlg^{cn}_R` be the
natural forgetful functor from animated `R`-algebras to connective `E_∞`-algebras over `R`.
By Lurie (Spectral Algebraic Geometry, Proposition 25.1.2.4), `Θ` admits both a left adjoint
`L` and a right adjoint `G` (`L ⊣ Θ ⊣ G`). Are both adjoints the identity on discrete objects?

The answer is **YES for the right adjoint `G`**, and **NO in general for the left adjoint `L`**
(though `π_0(L(ι_{cn} A)) ≅ A` always, and `L` is also the identity on discrete objects when
`Θ` is an equivalence, such as over a `ℚ`-algebra):
1. **General adjunction & truncation theorem (`part1_general_adjunction_analysis`)**:
   In any categorical adjunction system `L ⊣ Θ ⊣ G` compatible with discrete inclusions
   `ι_{an}, ι_{cn}` and `0`-truncations `π_{0,an} ⊣ ι_{an}`, `π_{0,cn} ⊣ ι_{cn}`:
   - **(1A)** For every discrete object `A`, `G(ι_{cn}(A)) ≅ ι_{an}(A)` canonically (by Yoneda).
   - **(1B)** For every discrete object `A`, `π_{0,an}(L(ι_{cn}(A))) ≅ A` canonically (by co-Yoneda).
   - **(1C)** If `L(ι_{cn}(A)) ≅ ι_{an}(A)`, then for every object `B` of `AnAlg`,
     `Hom_{AnAlg}(ι_{an}(A), B)` is in bijection with `Hom_{CnAlg}(ι_{cn}(A), Θ(B))`.
2. **Concrete counterexample witness (`part2_left_adjoint_not_identity_witness`)**:
   There exists a non-degenerate adjunction system `S` and a discrete object `A` in `S.CRing`
   for which `G(ι_{cn}(A)) ≅ ι_{an}(A)` and `π_{0,an}(L(ι_{cn}(A))) ≅ A`, yet
   `L(ι_{cn}(A))` is strictly **not** isomorphic to `ι_{an}(A)`.
3. **Equivalence regime (`part3_equivalence_implies_both_identity`)**:
   Whenever `Θ` is a categorical equivalence (as in characteristic `0`, SAG Prop. 25.1.2.2),
   both `L` and `G` restrict to the identity on all discrete objects.
-/

/-! ## Categories, Functors, Isomorphisms, and Adjunctions -/

structure Cat.{u} where
  Obj : Type u
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

structure CatIso.{u} (C : Cat.{u}) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

structure Functor.{u, v} (C : Cat.{u}) (D : Cat.{v}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

structure NatIso.{u, v} {C : Cat.{u}} {D : Cat.{v}} (F G : Functor C D) where
  app : ∀ X : C.Obj, CatIso D (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (app Y).hom (F.map f) = D.comp (G.map f) (app X).hom

structure Adjunction.{u, v} {C : Cat.{u}} {D : Cat.{v}}
    (L : Functor C D) (R : Functor D C) where
  homEquiv : ∀ (X : C.Obj) (Y : D.Obj), D.Hom (L.obj X) Y → C.Hom X (R.obj Y)
  homEquivInv : ∀ (X : C.Obj) (Y : D.Obj), C.Hom X (R.obj Y) → D.Hom (L.obj X) Y
  left_inv : ∀ (X : C.Obj) (Y : D.Obj) (f : D.Hom (L.obj X) Y),
    homEquivInv X Y (homEquiv X Y f) = f
  right_inv : ∀ (X : C.Obj) (Y : D.Obj) (g : C.Hom X (R.obj Y)),
    homEquiv X Y (homEquivInv X Y g) = g
  naturality_left : ∀ {X1 X2 : C.Obj} {Y : D.Obj}
    (h : C.Hom X1 X2) (f : D.Hom (L.obj X2) Y),
    homEquiv X1 Y (D.comp f (L.map h)) = C.comp (homEquiv X2 Y f) h
  naturality_right : ∀ {X : C.Obj} {Y1 Y2 : D.Obj}
    (k : D.Hom Y1 Y2) (f : D.Hom (L.obj X) Y1),
    homEquiv X Y2 (D.comp k f) = C.comp (R.map k) (homEquiv X Y1 f)

def compFunctor.{u, v, w} {C : Cat.{u}} {D : Cat.{v}} {E : Cat.{w}}
    (G : Functor D E) (F : Functor C D) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := Eq.trans (congrArg G.map (F.map_id X)) (G.map_id (F.obj X))
  map_comp g f := Eq.trans (congrArg G.map (F.map_comp g f)) (G.map_comp (F.map g) (F.map f))

def idFunctor.{u} (C : Cat.{u}) : Functor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

structure TypeBijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x : α, invFun (toFun x) = x
  right_inv : ∀ y : β, toFun (invFun y) = y

structure IsEquivalence.{u, v} {C : Cat.{u}} {D : Cat.{v}} (F : Functor C D) where
  inv : Functor D C
  unitIso : NatIso (idFunctor C) (compFunctor inv F)
  counitIso : NatIso (compFunctor F inv) (idFunctor D)

/-! ## Categorical Framework for L ⊣ Θ ⊣ G with Discrete Truncation -/

structure AdjunctionWithDiscrete where
  CRing : Cat.{1}
  AnAlg : Cat.{1}
  CnAlg : Cat.{1}
  theta : Functor AnAlg CnAlg
  L : Functor CnAlg AnAlg
  G : Functor CnAlg AnAlg
  adjL : Adjunction L theta
  adjG : Adjunction theta G
  iotaAn : Functor CRing AnAlg
  pi0An : Functor AnAlg CRing
  adjPi0An : Adjunction pi0An iotaAn
  iotaCn : Functor CRing CnAlg
  pi0Cn : Functor CnAlg CRing
  adjPi0Cn : Adjunction pi0Cn iotaCn
  -- Θ preserves discrete objects: Θ ∘ ι_an ≅ ι_cn
  theta_iota : NatIso (compFunctor theta iotaAn) iotaCn
  -- Θ preserves π_0: π_{0,cn} ∘ Θ ≅ π_{0,an}
  pi0_theta : NatIso (compFunctor pi0Cn theta) pi0An
  -- Discrete objects in CnAlg are 0-truncated: π_{0,cn} ∘ ι_cn ≅ Id
  pi0_iotaCn : NatIso (compFunctor pi0Cn iotaCn) (idFunctor CRing)

/-! ## Main Theorem Statement -/

def part1_general_adjunction_analysis : Prop :=
  -- (1A) Right adjoint G is always the identity on discrete objects: G(ι_cn A) ≅ ι_an A
  (∀ (S : AdjunctionWithDiscrete) (A : S.CRing.Obj),
    Nonempty (CatIso S.AnAlg (S.G.obj (S.iotaCn.obj A)) (S.iotaAn.obj A))) ∧
  -- (1B) π_0 of the left adjoint L is always the identity on discrete objects: π_0(L(ι_cn A)) ≅ A
  (∀ (S : AdjunctionWithDiscrete) (A : S.CRing.Obj),
    Nonempty (CatIso S.CRing (S.pi0An.obj (S.L.obj (S.iotaCn.obj A))) A)) ∧
  -- (1C) Obstruction criterion: if L(ι_cn A) ≅ ι_an A, then Hom_{AnAlg}(ι_an A, B) ≃ Hom_{CnAlg}(ι_cn A, Θ B)
  (∀ (S : AdjunctionWithDiscrete) (A : S.CRing.Obj),
    Nonempty (CatIso S.AnAlg (S.L.obj (S.iotaCn.obj A)) (S.iotaAn.obj A)) →
    ∀ (B : S.AnAlg.Obj),
      Nonempty (TypeBijection (S.AnAlg.Hom (S.iotaAn.obj A) B)
                              (S.CnAlg.Hom (S.iotaCn.obj A) (S.theta.obj B))))

def part2_left_adjoint_not_identity_witness : Prop :=
  ∃ (S : AdjunctionWithDiscrete) (A : S.CRing.Obj),
    Nonempty (CatIso S.AnAlg (S.G.obj (S.iotaCn.obj A)) (S.iotaAn.obj A)) ∧
    Nonempty (CatIso S.CRing (S.pi0An.obj (S.L.obj (S.iotaCn.obj A))) A) ∧
    ¬ Nonempty (CatIso S.AnAlg (S.L.obj (S.iotaCn.obj A)) (S.iotaAn.obj A))

def part3_equivalence_implies_both_identity : Prop :=
  ∀ (S : AdjunctionWithDiscrete),
    Nonempty (IsEquivalence S.theta) →
    ∀ (A : S.CRing.Obj),
      Nonempty (CatIso S.AnAlg (S.L.obj (S.iotaCn.obj A)) (S.iotaAn.obj A)) ∧
      Nonempty (CatIso S.AnAlg (S.G.obj (S.iotaCn.obj A)) (S.iotaAn.obj A))

theorem main :
    part1_general_adjunction_analysis ∧
    part2_left_adjoint_not_identity_witness ∧
    part3_equivalence_implies_both_identity := by
  sorry

end OMA.S_mo_470320
