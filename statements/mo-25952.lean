import Mathlib.Init

/-!
# Factorization of Symplectic Isomorphisms of Abelian Varieties (MO 25952)

Formalization of Orlov's factorization property for symplectic isomorphisms of
abelian varieties (D. Orlov, *Derived categories of coherent sheaves on Abelian
varieties and equivalences between them*, Izv. Math. 66 (2002), 569-594, and
arXiv:alg-geom/9712017v4 Appendix):

For any two abelian varieties `A` and `B` with duals `A^` and `B^`, every
symplectic isomorphism `f : A × A^ -> B × B^` (satisfying `f⁻¹ = f†`, where
`f†` is the transposed symplectic adjoint matrix) can be factored as
`f = f₁ ∘ f₂` with symplectic isomorphisms `f₁ : A × A^ -> B × B^` and
`f₂ : A × A^ -> A × A^` whose `(1,2)`-entries are isogenies.
-/

namespace OMA.S_mo_25952

/-- Natural-number scalar multiplication in an additive structure. -/
def natSMul {M : Type} (add : M → M → M) (zero : M) : Nat → M → M
  | 0, _ => zero
  | n + 1, x => add (natSMul add zero n x) x

/-- Integer scalar multiplication in an additive group. -/
def intSMul {M : Type} (add : M → M → M) (zero : M) (neg : M → M) : Int → M → M
  | Int.ofNat n, x => natSMul add zero n x
  | Int.negSucc n, x => neg (natSMul add zero (n + 1) x)

/-- Finite sum over `Fin n` in an additive structure. -/
def finSum {M : Type} (add : M → M → M) (zero : M) : {n : Nat} → (Fin n → M) → M
  | 0, _ => zero
  | _ + 1, f => add (finSum add zero (fun i => f i.castSucc)) (f (Fin.last _))

/--
An abstract category of abelian varieties over a field, recording the standard
structural properties of abelian varieties:
- an additive category with binary biproducts and a dimension function,
- a contravariant additive duality functor `dual` with canonical biduality
  isomorphism `bidual : X ≅ X^^`,
- torsion-free finite-rank Hom groups,
- an additive, cyclic, duality-invariant integer trace on endomorphisms,
- existence of polarizations (symmetric isogenies satisfying Rosati positivity),
- Poincaré complete reducibility (a non-isogeny between equal-dimensional
  abelian varieties has a nonzero endomorphism in its kernel).
-/
structure AbelianVarietyCategory where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  zero : {X Y : Obj} → Hom X Y
  add : {X Y : Obj} → Hom X Y → Hom X Y → Hom X Y
  neg : {X Y : Obj} → Hom X Y → Hom X Y
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y} (f : Hom X Y), add zero f = f
  add_neg : ∀ {X Y} (f : Hom X Y), add f (neg f) = zero
  comp_add : ∀ {X Y Z} (g : Hom Y Z) (f1 f2 : Hom X Y),
    comp g (add f1 f2) = add (comp g f1) (comp g f2)
  add_comp : ∀ {X Y Z} (g1 g2 : Hom Y Z) (f : Hom X Y),
    comp (add g1 g2) f = add (comp g1 f) (comp g2 f)
  comp_zero : ∀ {X Y Z} (g : Hom Y Z), comp g (zero (X := X) (Y := Y)) = zero
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero (X := Y) (Y := Z)) f = zero
  /-- Binary product (biproduct) of abelian varieties. -/
  prod : Obj → Obj → Obj
  fst : {X Y : Obj} → Hom (prod X Y) X
  snd : {X Y : Obj} → Hom (prod X Y) Y
  inl : {X Y : Obj} → Hom X (prod X Y)
  inr : {X Y : Obj} → Hom Y (prod X Y)
  fst_inl : ∀ {X Y}, comp (fst (X := X) (Y := Y)) inl = id X
  fst_inr : ∀ {X Y}, comp (fst (X := X) (Y := Y)) inr = zero
  snd_inl : ∀ {X Y}, comp (snd (X := X) (Y := Y)) inl = zero
  snd_inr : ∀ {X Y}, comp (snd (X := X) (Y := Y)) inr = id Y
  biproduct_id : ∀ {X Y},
    add (comp (inl (X := X) (Y := Y)) fst) (comp inr snd) = id (prod X Y)
  /-- Dimension of an abelian variety. -/
  dim : Obj → Nat
  dim_iso : ∀ {X Y} (f : Hom X Y) (g : Hom Y X),
    comp g f = id X → comp f g = id Y → dim X = dim Y
  dim_prod : ∀ X Y, dim (prod X Y) = dim X + dim Y
  /-- Dual abelian variety functor and canonical biduality isomorphism. -/
  dual : Obj → Obj
  dualMap : {X Y : Obj} → Hom X Y → Hom (dual Y) (dual X)
  dualMap_id : ∀ X, dualMap (id X) = id (dual X)
  dualMap_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    dualMap (comp g f) = comp (dualMap f) (dualMap g)
  dualMap_add : ∀ {X Y} (f g : Hom X Y),
    dualMap (add f g) = add (dualMap f) (dualMap g)
  dim_dual : ∀ X, dim (dual X) = dim X
  bidual : (X : Obj) → Hom X (dual (dual X))
  bidualInv : (X : Obj) → Hom (dual (dual X)) X
  bidual_inv_left : ∀ X, comp (bidualInv X) (bidual X) = id X
  bidual_inv_right : ∀ X, comp (bidual X) (bidualInv X) = id (dual (dual X))
  bidual_natural : ∀ {X Y} (f : Hom X Y),
    comp (dualMap (dualMap f)) (bidual X) = comp (bidual Y) f
  bidual_dual_coh : ∀ X,
    comp (dualMap (bidual X)) (bidual (dual X)) = id (dual X)
  /-- `Hom(X, Y)` is torsion-free and of finite rank over `ℤ`. -/
  hom_torsion_free : ∀ {X Y} (n : Nat), n > 0 → ∀ (f : Hom X Y),
    natSMul add zero n f = zero → f = zero
  hom_fin_rank : ∀ X Y, ∃ D : Nat, ∀ u : Fin (D + 1) → Hom X Y,
    ∃ c : Fin (D + 1) → Int,
      (∃ i, c i ≠ 0) ∧
      finSum add zero (fun i => intSMul add zero neg (c i) (u i)) = zero
  /-- Integer trace on endomorphisms of an abelian variety. -/
  tr : {X : Obj} → Hom X X → Int
  tr_add : ∀ {X} (f g : Hom X X), tr (add f g) = tr f + tr g
  tr_mul_comm : ∀ {X Y} (g : Hom Y X) (f : Hom X Y), tr (comp g f) = tr (comp f g)
  tr_dual : ∀ {X} (f : Hom X X), tr (dualMap f) = tr f
  /-- Polarizations and Rosati positivity. -/
  IsPolarization : {X : Obj} → Hom X (dual X) → Prop
  exists_polarization : ∀ X, ∃ lam : Hom X (dual X), IsPolarization lam
  pol_isIsogeny : ∀ {X} {lam : Hom X (dual X)}, IsPolarization lam →
    ∃ (n : Nat), n > 0 ∧ ∃ psi : Hom (dual X) X,
      comp psi lam = natSMul add zero n (id X) ∧
      comp lam psi = natSMul add zero n (id (dual X))
  pol_symm : ∀ {X} {lam : Hom X (dual X)}, IsPolarization lam →
    comp (dualMap lam) (bidual X) = lam
  pol_rosati_pos : ∀ {X Y} {lamX : Hom X (dual X)} {lamY : Hom Y (dual Y)}
    {n : Nat} {psiX : Hom (dual X) X},
    IsPolarization lamX → IsPolarization lamY →
    n > 0 →
    comp psiX lamX = natSMul add zero n (id X) →
    comp lamX psiX = natSMul add zero n (id (dual X)) →
    ∀ (u : Hom (dual Y) (dual X)), u ≠ zero →
      0 < tr (comp lamY (comp (bidualInv Y) (comp (dualMap u) (comp (bidual X) (comp psiX u)))))
  /-- Poincaré complete reducibility witness for non-isogenies of equal dimension. -/
  poincare_kernel_witness : ∀ {X Y} (f : Hom X Y),
    dim X = dim Y →
    ¬ (∃ (n : Nat), n > 0 ∧ ∃ g : Hom Y X,
        comp g f = natSMul add zero n (id X) ∧
        comp f g = natSMul add zero n (id Y)) →
    ∃ w : Hom X X, w ≠ zero ∧ comp f w = zero

/-- A morphism `f : X -> Y` is an isogeny if it is invertible up to multiplication
by a positive integer `n`. -/
def IsIsogeny (C : AbelianVarietyCategory) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ (n : Nat), n > 0 ∧ ∃ g : C.Hom Y X,
    C.comp g f = natSMul C.add C.zero n (C.id X) ∧
    C.comp f g = natSMul C.add C.zero n (C.id Y)

/-- A `2 × 2` matrix representing a morphism `A × A^ -> B × B^`. -/
structure DualPairMatrix (C : AbelianVarietyCategory) (A B : C.Obj) where
  a11 : C.Hom A B
  a12 : C.Hom (C.dual A) B
  a21 : C.Hom A (C.dual B)
  a22 : C.Hom (C.dual A) (C.dual B)

/-- The identity `2 × 2` matrix on `A × A^`. -/
def DualPairMatrix.id (C : AbelianVarietyCategory) (A : C.Obj) : DualPairMatrix C A A where
  a11 := C.id A
  a12 := C.zero
  a21 := C.zero
  a22 := C.id (C.dual A)

/-- Composition of `2 × 2` matrix morphisms `B × B^ -> D × D^` and `A × A^ -> B × B^`. -/
def DualPairMatrix.comp {C : AbelianVarietyCategory} {A B D : C.Obj}
    (g : DualPairMatrix C B D) (f : DualPairMatrix C A B) : DualPairMatrix C A D where
  a11 := C.add (C.comp g.a11 f.a11) (C.comp g.a12 f.a21)
  a12 := C.add (C.comp g.a11 f.a12) (C.comp g.a12 f.a22)
  a21 := C.add (C.comp g.a21 f.a11) (C.comp g.a22 f.a21)
  a22 := C.add (C.comp g.a21 f.a12) (C.comp g.a22 f.a22)

/-- The symplectic adjoint `f† : B × B^ -> A × A^` of `f : A × A^ -> B × B^`,
represented by the matrix `((a22^, -a12^), (-a21^, a11^))`. -/
def DualPairMatrix.dagger {C : AbelianVarietyCategory} {A B : C.Obj}
    (f : DualPairMatrix C A B) : DualPairMatrix C B A where
  a11 := C.comp (C.bidualInv A) (C.comp (C.dualMap f.a22) (C.bidual B))
  a12 := C.neg (C.comp (C.bidualInv A) (C.dualMap f.a12))
  a21 := C.neg (C.comp (C.dualMap f.a21) (C.bidual B))
  a22 := C.dualMap f.a11

/-- A symplectic isomorphism `f : A × A^ -> B × B^`, i.e., a matrix morphism
satisfying `f⁻¹ = f†`. -/
structure SymplecticIso (C : AbelianVarietyCategory) (A B : C.Obj) where
  mat : DualPairMatrix C A B
  left_inv : DualPairMatrix.comp mat.dagger mat = DualPairMatrix.id C A
  right_inv : DualPairMatrix.comp mat mat.dagger = DualPairMatrix.id C B

/--
**Main Theorem (MO 25952 / Orlov's Factorization Property)**:
Every symplectic isomorphism `f : A × A^ -> B × B^` between abelian varieties
can be factored as `f = f₁ ∘ f₂`, where `f₁ : A × A^ -> B × B^` and
`f₂ : A × A^ -> A × A^` are symplectic isomorphisms whose `(1,2)`-entries are
isogenies.
-/
theorem main :
    ∀ (C : AbelianVarietyCategory) (A B : C.Obj) (f : SymplecticIso C A B),
      ∃ (f1 : SymplecticIso C A B) (f2 : SymplecticIso C A A),
        DualPairMatrix.comp f1.mat f2.mat = f.mat ∧
        IsIsogeny C f1.mat.a12 ∧
        IsIsogeny C f2.mat.a12 := by
  sorry

end OMA.S_mo_25952
