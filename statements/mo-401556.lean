import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs

namespace OMA.S_mo_401556

/-! ### 1. Abelian Groups, Torsion, and Exactness -/

/-- A bundled additive abelian group. -/
structure AbGroup where
  carrier : Type*
  instAddCommGroup : AddCommGroup carrier

instance abGroupAddCommGroup (M : AbGroup) : AddCommGroup M.carrier :=
  M.instAddCommGroup

/-- Positive natural numbers `ℕ₊`. -/
abbrev PosNat := { n : ℕ // 0 < n }

/-- An abelian group `M` is torsion if every element is annihilated by some positive integer. -/
def IsTorsion (M : AbGroup) : Prop :=
  ∀ x : M.carrier, ∃ n : PosNat, n.1 • x = 0

/-- Exactness of `A → B → C` at `B`. -/
def ExactAt {A B C : AbGroup} (f : A.carrier →+ B.carrier) (g : B.carrier →+ C.carrier) : Prop :=
  ∀ b : B.carrier, g b = 0 ↔ ∃ a : A.carrier, f a = b

/-- The kernel of an additive homomorphism, as an `AbGroup`. -/
def KerAb {M N : AbGroup} (f : M.carrier →+ N.carrier) : AbGroup where
  carrier := { x : M.carrier // f x = 0 }
  instAddCommGroup :=
    letI : Zero { x : M.carrier // f x = 0 } := ⟨⟨0, map_zero f⟩⟩
    letI : Add { x : M.carrier // f x = 0 } :=
      ⟨fun x y => ⟨x.1 + y.1, by rw [map_add, x.2, y.2, add_zero]⟩⟩
    letI : Neg { x : M.carrier // f x = 0 } :=
      ⟨fun x => ⟨-x.1, by rw [map_neg, x.2, neg_zero]⟩⟩
    { add := (· + ·)
      add_assoc := fun x y z => Subtype.ext (add_assoc x.1 y.1 z.1)
      zero := 0
      zero_add := fun x => Subtype.ext (zero_add x.1)
      add_zero := fun x => Subtype.ext (add_zero x.1)
      nsmul := nsmulRec
      neg := Neg.neg
      sub := fun x y => ⟨x.1 - y.1, by rw [map_sub, x.2, y.2, sub_self]⟩
      sub_eq_add_neg := fun x y => Subtype.ext (sub_eq_add_neg x.1 y.1)
      zsmul := zsmulRec
      neg_add_cancel := fun x => Subtype.ext (neg_add_cancel x.1)
      add_comm := fun x y => Subtype.ext (add_comm x.1 y.1) }

/-- Direct product of two `AbGroup`s. -/
def ProdAb (M N : AbGroup) : AbGroup where
  carrier := M.carrier × N.carrier
  instAddCommGroup :=
    letI : Zero (M.carrier × N.carrier) := ⟨(0, 0)⟩
    letI : Add (M.carrier × N.carrier) := ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩
    letI : Neg (M.carrier × N.carrier) := ⟨fun x => (-x.1, -x.2)⟩
    { add := (· + ·)
      add_assoc := fun x y z => Prod.ext (add_assoc x.1 y.1 z.1) (add_assoc x.2 y.2 z.2)
      zero := 0
      zero_add := fun x => Prod.ext (zero_add x.1) (zero_add x.2)
      add_zero := fun x => Prod.ext (add_zero x.1) (add_zero x.2)
      nsmul := nsmulRec
      neg := Neg.neg
      sub := fun x y => (x.1 - y.1, x.2 - y.2)
      sub_eq_add_neg := fun x y => Prod.ext (sub_eq_add_neg x.1 y.1) (sub_eq_add_neg x.2 y.2)
      zsmul := zsmulRec
      neg_add_cancel := fun x => Prod.ext (neg_add_cancel x.1) (neg_add_cancel x.2)
      add_comm := fun x y => Prod.ext (add_comm x.1 y.1) (add_comm x.2 y.2) }

/-- Masked subgroup of `ℤ`: isomorphic to `ℤ` when `P` holds and `0` otherwise. -/
def intMask (P : Prop) : AbGroup where
  carrier := { z : ℤ // P ∨ z = 0 }
  instAddCommGroup :=
    letI : Zero { z : ℤ // P ∨ z = 0 } := ⟨⟨0, Or.inr rfl⟩⟩
    letI : Add { z : ℤ // P ∨ z = 0 } :=
      ⟨fun x y => ⟨x.1 + y.1, match x.2, y.2 with
        | Or.inl hp, _ => Or.inl hp
        | _, Or.inl hp => Or.inl hp
        | Or.inr hx, Or.inr hy => Or.inr (by rw [hx, hy, add_zero])⟩⟩
    letI : Neg { z : ℤ // P ∨ z = 0 } :=
      ⟨fun x => ⟨-x.1, match x.2 with
        | Or.inl hp => Or.inl hp
        | Or.inr hx => Or.inr (by rw [hx, neg_zero])⟩⟩
    { add := (· + ·)
      add_assoc := fun x y z => Subtype.ext (add_assoc x.1 y.1 z.1)
      zero := 0
      zero_add := fun x => Subtype.ext (zero_add x.1)
      add_zero := fun x => Subtype.ext (add_zero x.1)
      nsmul := nsmulRec
      neg := Neg.neg
      sub := fun x y => ⟨x.1 - y.1, match x.2, y.2 with
        | Or.inl hp, _ => Or.inl hp
        | _, Or.inl hp => Or.inl hp
        | Or.inr hx, Or.inr hy => Or.inr (by rw [hx, hy, sub_self])⟩
      sub_eq_add_neg := fun x y => Subtype.ext (sub_eq_add_neg x.1 y.1)
      zsmul := zsmulRec
      neg_add_cancel := fun x => Subtype.ext (neg_add_cancel x.1)
      add_comm := fun x y => Subtype.ext (add_comm x.1 y.1) }

/-! ### 2. Non-Negative Cochain Complexes, Cohomology, and Kernel Complex `Γ'_Z` -/

/-- A non-negatively graded cochain complex of abelian groups (modeling `Γ(X, I^•)`, `Γ(Z, I^•)`). -/
structure NonnegComplex where
  obj : ℕ → AbGroup
  d : ∀ n : ℕ, (obj n).carrier →+ (obj (n + 1)).carrier
  d_comp_d : ∀ n x, d (n + 1) (d n x) = 0

/-- A cochain map between non-negative cochain complexes of abelian groups. -/
structure CochainMap (A B : NonnegComplex) where
  f : ∀ n : ℕ, (A.obj n).carrier →+ (B.obj n).carrier
  comm : ∀ n x, B.d n (f n x) = f (n + 1) (A.d n x)

/-- Degree-0 cohomology `H⁰(A) = Ker(d⁰)`. -/
def cohom0 (A : NonnegComplex) : AbGroup :=
  KerAb (A.d 0)

/-- Coboundary equivalence relation on `Z^{n+1}(A) = Ker(d^{n+1})`. -/
def cohomSuccSetoid (A : NonnegComplex) (n : ℕ) : Setoid (KerAb (A.d (n + 1))).carrier where
  r x y := ∃ w : (A.obj n).carrier, A.d n w = x.1 - y.1
  iseqv :=
    { refl := fun x => ⟨0, by rw [map_zero, sub_self]⟩
      symm := fun {x y} ⟨w, hw⟩ => ⟨-w, by rw [map_neg, hw, neg_sub]⟩
      trans := fun {x y z} ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ =>
        ⟨w₁ + w₂, by rw [map_add, h₁, h₂, sub_add_sub_cancel]⟩ }

/-- Degree-`(n + 1)` cohomology `H^{n+1}(A) = Z^{n+1}(A) / B^{n+1}(A)`. -/
def cohomSucc (A : NonnegComplex) (n : ℕ) : AbGroup where
  carrier := Quotient (cohomSuccSetoid A n)
  instAddCommGroup :=
    letI : Zero (Quotient (cohomSuccSetoid A n)) := ⟨Quotient.mk (cohomSuccSetoid A n) 0⟩
    letI : Add (Quotient (cohomSuccSetoid A n)) :=
      ⟨Quotient.lift₂ (fun x y => Quotient.mk (cohomSuccSetoid A n) (x + y))
        (fun x₁ y₁ x₂ y₂ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => Quotient.sound
          ⟨w₁ + w₂, by
            rw [map_add, h₁, h₂]
            show (x₁.1 - x₂.1) + (y₁.1 - y₂.1) = (x₁.1 + y₁.1) - (x₂.1 + y₂.1)
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_add_add_comm]⟩)⟩
    letI : Neg (Quotient (cohomSuccSetoid A n)) :=
      ⟨Quotient.lift (fun x => Quotient.mk (cohomSuccSetoid A n) (-x))
        (fun x y ⟨w, hw⟩ => Quotient.sound ⟨-w, by
          rw [map_neg, hw]
          show -(x.1 - y.1) = -x.1 - -y.1
          rw [neg_sub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]⟩)⟩
    { zero := 0
      add := (· + ·)
      nsmul := nsmulRec
      neg := Neg.neg
      zsmul := zsmulRec
      add_assoc := fun a b c => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        induction c using Quotient.ind with | _ z =>
        exact congrArg (Quotient.mk (cohomSuccSetoid A n)) (add_assoc x y z)
      zero_add := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (cohomSuccSetoid A n)) (zero_add x)
      add_zero := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (cohomSuccSetoid A n)) (add_zero x)
      neg_add_cancel := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (cohomSuccSetoid A n)) (neg_add_cancel x)
      add_comm := fun a b => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        exact congrArg (Quotient.mk (cohomSuccSetoid A n)) (add_comm x y) }

/-- Induced map `H⁰(f) : H⁰(A) → H⁰(B)`. -/
def cohomMap0 {A B : NonnegComplex} (f : CochainMap A B) :
    (cohom0 A).carrier →+ (cohom0 B).carrier where
  toFun x := ⟨f.f 0 x.1, by rw [f.comm 0 x.1, x.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (f.f 0))
  map_add' x y := Subtype.ext (map_add (f.f 0) x.1 y.1)

/-- Induced map `H^{n+1}(f) : H^{n+1}(A) → H^{n+1}(B)`. -/
def cohomMapSucc {A B : NonnegComplex} (f : CochainMap A B) (n : ℕ) :
    (cohomSucc A n).carrier →+ (cohomSucc B n).carrier where
  toFun := Quotient.lift
    (fun x => Quotient.mk (cohomSuccSetoid B n)
      ⟨f.f (n + 1) x.1, by rw [f.comm (n + 1) x.1, x.2, map_zero]⟩)
    (fun x y ⟨w, hw⟩ => Quotient.sound ⟨f.f n w, by rw [f.comm n w, hw, map_sub]⟩)
  map_zero' := congrArg (Quotient.mk (cohomSuccSetoid B n)) (Subtype.ext (map_zero (f.f (n + 1))))
  map_add' a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    exact congrArg (Quotient.mk (cohomSuccSetoid B n)) (Subtype.ext (map_add (f.f (n + 1)) x.1 y.1))

/-- The modified global sections complex `Γ'_Z(I^•) = Ker(r : A^• → B^•)`, whose degree-`n`
    term is `Ker(r^n : A^n → B^n)`. -/
def kerComplex {A B : NonnegComplex} (r : CochainMap A B) : NonnegComplex where
  obj n := KerAb (r.f n)
  d n :=
    { toFun := fun x => ⟨A.d n x.1, by rw [← r.comm n x.1, x.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero (A.d n))
      map_add' := fun x y => Subtype.ext (map_add (A.d n) x.1 y.1) }
  d_comp_d n x := Subtype.ext (A.d_comp_d n x.1)

/-- The canonical inclusion cochain map `Ker(r) ↪ A`. -/
def kerIncl {A B : NonnegComplex} (r : CochainMap A B) : CochainMap (kerComplex r) A where
  f _ :=
    { toFun := fun x => x.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm _ _ := rfl

/-! ### 3. Connecting Homomorphisms for Degreewise Surjective `r : A^• ↠ B^•` -/

/-- Degree-0 connecting homomorphism `δ⁰ : H⁰(B) → H¹(Ker(r))` for degreewise surjective `r`. -/
noncomputable def connHom0 {A B : NonnegComplex} (r : CochainMap A B)
    (hsurj : ∀ n : ℕ, Function.Surjective (r.f n)) :
    (cohom0 B).carrier →+ (cohomSucc (kerComplex r) 0).carrier where
  toFun b :=
    let a := Classical.choose (hsurj 0 b.1)
    have ha : r.f 0 a = b.1 := Classical.choose_spec (hsurj 0 b.1)
    Quotient.mk (cohomSuccSetoid (kerComplex r) 0)
      ⟨⟨A.d 0 a, by rw [← r.comm 0 a, ha, b.2]⟩, Subtype.ext (A.d_comp_d 0 a)⟩
  map_zero' := by
    let a := Classical.choose (hsurj 0 (0 : (B.obj 0).carrier))
    have ha : r.f 0 a = 0 := Classical.choose_spec (hsurj 0 0)
    apply Quotient.sound
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    show A.d 0 a = A.d 0 a - 0
    rw [sub_zero]
  map_add' b₁ b₂ := by
    let a₁ := Classical.choose (hsurj 0 b₁.1)
    have ha₁ : r.f 0 a₁ = b₁.1 := Classical.choose_spec (hsurj 0 b₁.1)
    let a₂ := Classical.choose (hsurj 0 b₂.1)
    have ha₂ : r.f 0 a₂ = b₂.1 := Classical.choose_spec (hsurj 0 b₂.1)
    let a₁₂ := Classical.choose (hsurj 0 (b₁.1 + b₂.1))
    have ha₁₂ : r.f 0 a₁₂ = b₁.1 + b₂.1 := Classical.choose_spec (hsurj 0 (b₁.1 + b₂.1))
    apply Quotient.sound
    refine ⟨⟨a₁₂ - (a₁ + a₂), by rw [map_sub, map_add, ha₁₂, ha₁, ha₂, sub_self]⟩, Subtype.ext ?_⟩
    show A.d 0 (a₁₂ - (a₁ + a₂)) = A.d 0 a₁₂ - (A.d 0 a₁ + A.d 0 a₂)
    rw [map_sub, map_add]

/-- Degree-`(n + 1)` connecting homomorphism `δ^{n+1} : H^{n+1}(B) → H^{n+2}(Ker(r))`
    for degreewise surjective `r`. -/
noncomputable def connHomSucc {A B : NonnegComplex} (r : CochainMap A B)
    (hsurj : ∀ n : ℕ, Function.Surjective (r.f n)) (n : ℕ) :
    (cohomSucc B n).carrier →+ (cohomSucc (kerComplex r) (n + 1)).carrier where
  toFun := Quotient.lift
    (fun b =>
      let a := Classical.choose (hsurj (n + 1) b.1)
      have ha : r.f (n + 1) a = b.1 := Classical.choose_spec (hsurj (n + 1) b.1)
      Quotient.mk (cohomSuccSetoid (kerComplex r) (n + 1))
        ⟨⟨A.d (n + 1) a, by rw [← r.comm (n + 1) a, ha, b.2]⟩, Subtype.ext (A.d_comp_d (n + 1) a)⟩)
    (fun b₁ b₂ ⟨w, hw⟩ => by
      let a₁ := Classical.choose (hsurj (n + 1) b₁.1)
      have ha₁ : r.f (n + 1) a₁ = b₁.1 := Classical.choose_spec (hsurj (n + 1) b₁.1)
      let a₂ := Classical.choose (hsurj (n + 1) b₂.1)
      have ha₂ : r.f (n + 1) a₂ = b₂.1 := Classical.choose_spec (hsurj (n + 1) b₂.1)
      let u := Classical.choose (hsurj n w)
      have hu : r.f n u = w := Classical.choose_spec (hsurj n w)
      apply Quotient.sound
      refine ⟨⟨a₁ - a₂ - A.d n u, by
        rw [map_sub, map_sub, ha₁, ha₂, ← r.comm n u, hu, hw, sub_self]⟩, Subtype.ext ?_⟩
      show A.d (n + 1) (a₁ - a₂ - A.d n u) = A.d (n + 1) a₁ - A.d (n + 1) a₂
      rw [map_sub, map_sub, A.d_comp_d n u, sub_zero])
  map_zero' := by
    let a := Classical.choose (hsurj (n + 1) (0 : (B.obj (n + 1)).carrier))
    have ha : r.f (n + 1) a = 0 := Classical.choose_spec (hsurj (n + 1) 0)
    apply Quotient.sound
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    show A.d (n + 1) a = A.d (n + 1) a - 0
    rw [sub_zero]
  map_add' x y := by
    induction x using Quotient.ind with | _ b₁ =>
    induction y using Quotient.ind with | _ b₂ =>
    let a₁ := Classical.choose (hsurj (n + 1) b₁.1)
    have ha₁ : r.f (n + 1) a₁ = b₁.1 := Classical.choose_spec (hsurj (n + 1) b₁.1)
    let a₂ := Classical.choose (hsurj (n + 1) b₂.1)
    have ha₂ : r.f (n + 1) a₂ = b₂.1 := Classical.choose_spec (hsurj (n + 1) b₂.1)
    let a₁₂ := Classical.choose (hsurj (n + 1) (b₁.1 + b₂.1))
    have ha₁₂ : r.f (n + 1) a₁₂ = b₁.1 + b₂.1 := Classical.choose_spec (hsurj (n + 1) (b₁.1 + b₂.1))
    apply Quotient.sound
    refine ⟨⟨a₁₂ - (a₁ + a₂), by rw [map_sub, map_add, ha₁₂, ha₁, ha₂, sub_self]⟩, Subtype.ext ?_⟩
    show A.d (n + 1) (a₁₂ - (a₁ + a₂)) = A.d (n + 1) a₁₂ - (A.d (n + 1) a₁ + A.d (n + 1) a₂)
    rw [map_sub, map_add]

/-! ### 4. Shifted Mapping Cone `Cone(r)[-1]` and Comparison Quasi-Isomorphism -/

/-- The shifted mapping cone `Cone(r)[-1]` of `r : A^• → B^•`:
    degree `0` is `A⁰`, degree `n + 1` is `A^{n+1} × B^n`, with
    `d⁰(a) = (d_A⁰ a, r⁰ a)` and `d^{n+1}(a, b) = (d_A^{n+1} a, r^{n+1} a - d_B^n b)`. -/
def shiftCone {A B : NonnegComplex} (r : CochainMap A B) : NonnegComplex where
  obj n := match n with
    | 0 => A.obj 0
    | k + 1 => ProdAb (A.obj (k + 1)) (B.obj k)
  d n := match n with
    | 0 =>
      { toFun := fun a => (A.d 0 a, r.f 0 a)
        map_zero' := Prod.ext (map_zero (A.d 0)) (map_zero (r.f 0))
        map_add' := fun x y => Prod.ext (map_add (A.d 0) x y) (map_add (r.f 0) x y) }
    | k + 1 =>
      { toFun := fun p => (A.d (k + 1) p.1, r.f (k + 1) p.1 - B.d k p.2)
        map_zero' := Prod.ext
          (by show A.d (k + 1) 0 = 0; exact map_zero (A.d (k + 1)))
          (by show r.f (k + 1) 0 - B.d k 0 = 0; rw [map_zero, map_zero, sub_self])
        map_add' := fun p q => Prod.ext
          (by show A.d (k + 1) (p.1 + q.1) = A.d (k + 1) p.1 + A.d (k + 1) q.1
              exact map_add (A.d (k + 1)) p.1 q.1)
          (by show r.f (k + 1) (p.1 + q.1) - B.d k (p.2 + q.2) =
                (r.f (k + 1) p.1 - B.d k p.2) + (r.f (k + 1) q.1 - B.d k q.2)
              rw [map_add, map_add, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
                add_add_add_comm]) }
  d_comp_d n := match n with
    | 0 => fun a => Prod.ext
        (by show A.d 1 (A.d 0 a) = 0; exact A.d_comp_d 0 a)
        (by show r.f 1 (A.d 0 a) - B.d 0 (r.f 0 a) = 0; rw [r.comm 0 a, sub_self])
    | k + 1 => fun p => Prod.ext
        (by show A.d (k + 2) (A.d (k + 1) p.1) = 0; exact A.d_comp_d (k + 1) p.1)
        (by show r.f (k + 2) (A.d (k + 1) p.1) - B.d (k + 1) (r.f (k + 1) p.1 - B.d k p.2) = 0
            rw [map_sub, B.d_comp_d k p.2, sub_zero, r.comm (k + 1) p.1, sub_self])

/-- Canonical cochain inclusion `Ker(r) → Cone(r)[-1]`, sending `a ↦ a` in degree `0`
    and `a ↦ (a, 0)` in degree `k + 1`. -/
def kerToShiftCone {A B : NonnegComplex} (r : CochainMap A B) :
    CochainMap (kerComplex r) (shiftCone r) where
  f n := match n with
    | 0 =>
      { toFun := fun x => x.1
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    | k + 1 =>
      { toFun := fun x => (x.1, 0)
        map_zero' := Prod.ext rfl rfl
        map_add' := fun _ _ => Prod.ext rfl (add_zero (0 : (B.obj k).carrier)).symm }
  comm n := match n with
    | 0 => fun x => Prod.ext rfl (by show r.f 0 x.1 = 0; exact x.2)
    | k + 1 => fun x => Prod.ext rfl
        (by show r.f (k + 1) x.1 - B.d k 0 = 0; rw [x.2, map_zero, sub_self])

/-! ### 5. Explicit Boundary Counterexample at Degree `m + 1` (e.g. `2n + 2`) -/

/-- Counterexample source complex `A_m`: `ℤ` in degrees `m` and `m + 1` with `d^m = id_ℤ`,
    and `0` elsewhere; acyclic in all degrees. -/
def counterexA (m : ℕ) : NonnegComplex where
  obj k := intMask (k = m ∨ k = m + 1)
  d k :=
    if h : k = m then
      { toFun := fun x => ⟨x.1, Or.inl (Or.inr (congrArg (· + 1) h))⟩
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl }
    else
      { toFun := fun _ => 0
        map_zero' := rfl
        map_add' := fun _ _ => (add_zero _).symm }
  d_comp_d k x := by
    by_cases h : k = m
    · have h1 : k + 1 ≠ m := by omega
      rw [dif_pos h, dif_neg h1]
      rfl
    · rw [dif_neg h]
      by_cases h1 : k + 1 = m
      · rw [dif_pos h1]; rfl
      · rw [dif_neg h1]; rfl

/-- Counterexample target complex `B_m`: `ℤ` in degree `m` and `0` elsewhere. -/
def counterexB (m : ℕ) : NonnegComplex where
  obj k := intMask (k = m)
  d _ :=
    { toFun := fun _ => 0
      map_zero' := rfl
      map_add' := fun _ _ => (add_zero _).symm }
  d_comp_d _ _ := rfl

/-- Degreewise surjective restriction map `r_m : A_m ↠ B_m`, identity in degree `m` and `0`
    elsewhere, whose kernel complex has `H^{m+1}(Ker r_m) ≅ ℤ` (non-torsion). -/
def counterexMap (m : ℕ) : CochainMap (counterexA m) (counterexB m) where
  f k :=
    if h : k = m then
      { toFun := fun x => ⟨x.1, Or.inl h⟩
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl }
    else
      { toFun := fun _ => 0
        map_zero' := rfl
        map_add' := fun _ _ => (add_zero _).symm }
  comm k x := by
    show (0 : (intMask (k + 1 = m)).carrier) = _
    by_cases h : k = m
    · have h1 : k + 1 ≠ m := by omega
      dsimp only [counterexA]
      rw [dif_pos h, dif_neg h1]
      rfl
    · dsimp only [counterexA]
      rw [dif_neg h]
      by_cases h1 : k + 1 = m
      · rw [dif_pos h1]; rfl
      · rw [dif_neg h1]; rfl

/-! ### 6. Main Theorem -/

/-- Complete resolution of the cohomology of the modified global sections functor
    `Γ'_Z(I^•) = Ker(Γ(X, I^•) → Γ(Z, I^•))` and its torsion threshold relative to `X` and `Z`:
    1. (Long Exact Sequence) For any degreewise surjective restriction cochain map
       `r : A^• ↠ B^•` of non-negative cochain complexes of abelian groups, the cohomology of
       `Γ'_Z = Ker(r)` fits into a canonical long exact sequence
       `0 → H⁰(Ker r) → H⁰(A) → H⁰(B) → H¹(Ker r) → H¹(A) → H¹(B) → H²(Ker r) → ⋯`.
    2. (Derived-Category Identification) The canonical cochain map `Ker(r) → Cone(r)[-1]`
       is a quasi-isomorphism in all degrees `n ≥ 0`, identifying `RΓ'_Z` with the shifted
       mapping cone `Cone(RΓ(X) → RΓ(Z))[-1]`.
    3. (Torsion Preservation, Exact Boundary Criterion, and Mayer-Vietoris Union-of-Faces Shift)
       For any threshold `N = m + 1 ≥ 1` (e.g. `N = 2n + 2` for `R lim_r μ_{l^r}^{⊗ n}` over `𝔽_p`):
       (a) if `H^{k+1}(A)` and `H^{k+1}(B)` are torsion for all `k + 1 ≥ N`, then `H^{k+1}(Ker r)`
           is torsion for all `k + 1 ≥ N + 1` (i.e. `i ≥ 2n + 3`);
       (b) assuming `H^N(A)` is torsion, `H^N(Ker r)` is torsion if and only if
           `Coker(H^{N-1}(A) → H^{N-1}(B))` is torsion;
       (c) in any Mayer-Vietoris exact sequence `C → M → D₁ × D₂` (modeling faces `Z = Z₁ ∪ Z₂`),
           if `C, D₁, D₂` are torsion then `M` is torsion.
    4. (Counterexample at the Boundary `i = N = m + 1`) For every `m : ℕ` (in particular
       `m = 2n + 1`, so `N = 2n + 2`), `counterexMap m : counterexA m ↠ counterexB m` is a
       degreewise surjective cochain map with `H^i(A_m) = 0` for all `i` and `H^i(B_m) = 0` for
       all `i ≥ m + 1`, yet `H^{m+1}(Ker(counterexMap m))` is not torsion. -/
theorem main :
    (∀ (A B : NonnegComplex) (r : CochainMap A B)
      (hsurj : ∀ n : ℕ, Function.Surjective (r.f n)),
      Function.Injective (cohomMap0 (kerIncl r)) ∧
      ExactAt (cohomMap0 (kerIncl r)) (cohomMap0 r) ∧
      ExactAt (cohomMap0 r) (connHom0 r hsurj) ∧
      ExactAt (connHom0 r hsurj) (cohomMapSucc (kerIncl r) 0) ∧
      (∀ n : ℕ,
        ExactAt (cohomMapSucc (kerIncl r) n) (cohomMapSucc r n) ∧
        ExactAt (cohomMapSucc r n) (connHomSucc r hsurj n) ∧
        ExactAt (connHomSucc r hsurj n) (cohomMapSucc (kerIncl r) (n + 1)))) ∧
    (∀ (A B : NonnegComplex) (r : CochainMap A B),
      (∀ n : ℕ, Function.Surjective (r.f n)) →
      Function.Bijective (cohomMap0 (kerToShiftCone r)) ∧
      (∀ n : ℕ, Function.Bijective (cohomMapSucc (kerToShiftCone r) n))) ∧
    ((∀ (A B : NonnegComplex) (r : CochainMap A B)
        (_hsurj : ∀ n : ℕ, Function.Surjective (r.f n)) (m : ℕ),
        (∀ k : ℕ, m ≤ k → IsTorsion (cohomSucc A k)) →
        (∀ k : ℕ, m ≤ k → IsTorsion (cohomSucc B k)) →
        (∀ k : ℕ, m + 1 ≤ k → IsTorsion (cohomSucc (kerComplex r) k))) ∧
     (∀ (A B : NonnegComplex) (r : CochainMap A B)
        (_hsurj : ∀ n : ℕ, Function.Surjective (r.f n)),
        IsTorsion (cohomSucc A 0) →
        (IsTorsion (cohomSucc (kerComplex r) 0) ↔
          ∀ y : (cohom0 B).carrier, ∃ d : PosNat, ∃ x : (cohom0 A).carrier,
            cohomMap0 r x = d.1 • y)) ∧
     (∀ (A B : NonnegComplex) (r : CochainMap A B)
        (_hsurj : ∀ n : ℕ, Function.Surjective (r.f n)) (m : ℕ),
        IsTorsion (cohomSucc A (m + 1)) →
        (IsTorsion (cohomSucc (kerComplex r) (m + 1)) ↔
          ∀ y : (cohomSucc B m).carrier, ∃ d : PosNat, ∃ x : (cohomSucc A m).carrier,
            cohomMapSucc r m x = d.1 • y)) ∧
     (∀ (C M D₁ D₂ : AbGroup)
        (f : C.carrier →+ M.carrier) (g : M.carrier →+ (ProdAb D₁ D₂).carrier),
        ExactAt f g → IsTorsion C → IsTorsion D₁ → IsTorsion D₂ → IsTorsion M)) ∧
    (∀ m : ℕ,
      (∀ k : ℕ, Function.Surjective ((counterexMap m).f k)) ∧
      (∀ x : (cohom0 (counterexA m)).carrier, x = 0) ∧
      (∀ k : ℕ, ∀ x : (cohomSucc (counterexA m) k).carrier, x = 0) ∧
      (∀ k : ℕ, m ≤ k → ∀ x : (cohomSucc (counterexB m) k).carrier, x = 0) ∧
      ¬ IsTorsion (cohomSucc (kerComplex (counterexMap m)) m)) := by
  sorry

end OMA.S_mo_401556
