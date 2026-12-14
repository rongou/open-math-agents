import Mathlib.Logic.Basic

/-!
# Constructions with Superschemes via Kan Extensions (MathOverflow 390095)

Let `CAlg` be the category of commutative unital rings and `S-CAlg` be the category of
supercommutative `ℤ/2`-graded unital rings. We have a base adjoint triple
`L ⊣ i ⊣ R` between `Aff = CAlg^op` and `SAff = S-CAlg^op` (equivalently
`R^op ⊣ i^op ⊣ L^op` between `S-CAlg` and `CAlg`), where:
- `L^op(A) = A₀` takes the even part,
- `i^op(B) = (B, 0)` includes purely even rings,
- `R^op(A) = A₀ / (A₁ · A₁)` takes the bosonic quotient (dividing out the odd ideal).

Taking left and right Kan extensions induces an adjoint quintuple
`L_! ⊣ L^* ⊣ i^* ⊣ R^* ⊣ R_*`
between the presheaf categories `PSh(SAff)` and `PSh(Aff)` (with `L^* ≅ i_!`, `i^* ≅ R_!`,
and `R^* ≅ i_*`).

This file formalizes:
1. The base adjoint triple `i^op ⊣ L^op` and `R^op ⊣ i^op` with `i^op` fully faithful.
2. The induced adjoint quintuple `L_! ⊣ L^* ⊣ i^* ⊣ R^* ⊣ R_*` on presheaf categories,
   with `L^*` and `R^*` fully faithful.
3. Restriction of the top three functors `L_! ⊣ L^* ⊣ i^*` to affine (super)schemes
   (bosonic quotient, purely even inclusion, bosonic reduction).
4. Descent of the bottom two functors `R^*` and `R_*` to the Zariski and Super-Zariski topoi
   (preservation of Zariski and Super-Zariski sheaves).
5. Negative answer to the main question: `R^*` does NOT restrict to a functor from schemes
   to superschemes — for every field `k`, `R^*(𝔸¹_k)` is a Super-Zariski sheaf that is not
   a superscheme (not covered by Zariski-open affine subfunctors).
6. Concrete descriptions of `R_*` on fundamental superschemes:
   - over any ring `B` where `2` is invertible, `R_*(𝔸^{0|1})(B)` is a singleton;
   - over `ℤ`, every section of `R_*(𝔸^{1|0})` on `ℤ[x]` has constant evaluation on `ℤ[x]`;
   - over `𝔽₂`, `R_*(𝔸^{1|0})(𝔽₂[x]/(x²))` admits a nontrivial Frobenius-square section
     whose purely even restriction vanishes.
-/

namespace OMA.S_mo_390095

universe u v w

/-- Two-argument quotient lift helper. -/
def quotLift2 {α : Type u} {β : Type v} {γ : Type w}
    {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (f : α → β → γ)
    (h₂ : ∀ a b₁ b₂, r₂ b₁ b₂ → f a b₁ = f a b₂)
    (h₁ : ∀ a₁ a₂ b, r₁ a₁ a₂ → f a₁ b = f a₂ b) :
    Quot r₁ → Quot r₂ → γ :=
  fun x y => Quot.lift (fun a => Quot.lift (fun b => f a b) (h₂ a) y)
    (fun a₁ a₂ ha => Quot.inductionOn y fun b => h₁ a₁ a₂ b ha) x

/-- A commutative unital ring. -/
structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A unital ring homomorphism between commutative rings. -/
structure CRingHom (A B : CRing) where
  toFun : A.Carrier → B.Carrier
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- Identity ring homomorphism. -/
def CRingHom.id (A : CRing) : CRingHom A A where
  toFun x := x
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Composition of ring homomorphisms. -/
def CRingHom.comp {A B C : CRing} (g : CRingHom B C) (f : CRingHom A B) : CRingHom A C where
  toFun x := g.toFun (f.toFun x)
  map_one := by rw [f.map_one, g.map_one]
  map_add x y := by rw [f.map_add, g.map_add]
  map_mul x y := by rw [f.map_mul, g.map_mul]

/-- A `ℤ/2`-graded supercommutative unital ring `A = A₀ ⊕ A₁` (with `x² = 0` for odd `x`). -/
structure SuperCRing where
  even : CRing
  Odd : Type
  oddZero : Odd
  oddAdd : Odd → Odd → Odd
  oddNeg : Odd → Odd
  odd_add_assoc : ∀ x y z, oddAdd (oddAdd x y) z = oddAdd x (oddAdd y z)
  odd_zero_add : ∀ x, oddAdd oddZero x = x
  odd_add_comm : ∀ x y, oddAdd x y = oddAdd y x
  odd_neg_add : ∀ x, oddAdd (oddNeg x) x = oddZero
  smul : even.Carrier → Odd → Odd
  smul_one : ∀ x, smul even.one x = x
  smul_mul : ∀ a b x, smul (even.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (oddAdd x y) = oddAdd (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (even.add a b) x = oddAdd (smul a x) (smul b x)
  mulOO : Odd → Odd → even.Carrier
  mulOO_self : ∀ x, mulOO x x = even.zero
  mulOO_antisymm : ∀ x y, mulOO x y = even.neg (mulOO y x)
  mulOO_add_left : ∀ x y z, mulOO (oddAdd x y) z = even.add (mulOO x z) (mulOO y z)
  mulOO_smul_left : ∀ a x y, mulOO (smul a x) y = even.mul a (mulOO x y)
  mulOO_assoc : ∀ x y z, smul (mulOO x y) z = smul (mulOO y z) x

/-- A `ℤ/2`-graded unital homomorphism of supercommutative rings. -/
structure SuperCRingHom (A B : SuperCRing) where
  evenHom : CRingHom A.even B.even
  oddFun : A.Odd → B.Odd
  map_oddAdd : ∀ x y, oddFun (A.oddAdd x y) = B.oddAdd (oddFun x) (oddFun y)
  map_smul : ∀ a x, oddFun (A.smul a x) = B.smul (evenHom.toFun a) (oddFun x)
  map_mulOO : ∀ x y, evenHom.toFun (A.mulOO x y) = B.mulOO (oddFun x) (oddFun y)

/-- Identity homomorphism of supercommutative rings. -/
def SuperCRingHom.id (A : SuperCRing) : SuperCRingHom A A where
  evenHom := CRingHom.id A.even
  oddFun x := x
  map_oddAdd _ _ := rfl
  map_smul _ _ := rfl
  map_mulOO _ _ := rfl

/-- Composition of supercommutative ring homomorphisms. -/
def SuperCRingHom.comp {A B C : SuperCRing}
    (g : SuperCRingHom B C) (f : SuperCRingHom A B) : SuperCRingHom A C where
  evenHom := CRingHom.comp g.evenHom f.evenHom
  oddFun x := g.oddFun (f.oddFun x)
  map_oddAdd x y := by rw [f.map_oddAdd, g.map_oddAdd]
  map_smul a x := by rw [f.map_smul, g.map_smul]; rfl
  map_mulOO x y := by dsimp only [CRingHom.comp]; rw [f.map_mulOO, g.map_mulOO]

/-- A predicate expressing that a commutative ring is a field. -/
structure IsFieldRing (k : CRing) : Prop where
  zero_ne_one : k.zero ≠ k.one
  inv_exists : ∀ a : k.Carrier, a ≠ k.zero → ∃ b : k.Carrier, k.mul a b = k.one

/-- `i^op : CAlg → S-CAlg`, inclusion of purely even commutative rings. -/
def iOp (B : CRing) : SuperCRing where
  even := B
  Odd := PUnit
  oddZero := PUnit.unit
  oddAdd _ _ := PUnit.unit
  oddNeg _ := PUnit.unit
  odd_add_assoc _ _ _ := rfl
  odd_zero_add _ := rfl
  odd_add_comm _ _ := rfl
  odd_neg_add _ := rfl
  smul _ _ := PUnit.unit
  smul_one _ := rfl
  smul_mul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mulOO _ _ := B.zero
  mulOO_self _ := rfl
  mulOO_antisymm _ _ := by
    have h0 : B.add (B.neg B.zero) B.zero = B.zero := B.neg_add B.zero
    rw [B.add_comm, B.zero_add] at h0
    exact h0.symm
  mulOO_add_left _ _ _ := (B.zero_add B.zero).symm
  mulOO_smul_left a _ _ := by
    have h1 := B.mul_add a B.zero B.zero
    rw [B.zero_add] at h1
    have h2 := congrArg (B.add (B.neg (B.mul a B.zero))) h1
    rw [B.neg_add, ← B.add_assoc, B.neg_add, B.zero_add] at h2
    exact h2
  mulOO_assoc _ _ _ := rfl

/-- Action of `i^op` on ring homomorphisms. -/
def iOpHom {B C : CRing} (f : CRingHom B C) : SuperCRingHom (iOp B) (iOp C) where
  evenHom := f
  oddFun _ := PUnit.unit
  map_oddAdd _ _ := rfl
  map_smul _ _ := rfl
  map_mulOO _ _ := by
    change f.toFun B.zero = C.zero
    have h1 := f.map_add B.zero B.zero
    rw [B.zero_add] at h1
    have h2 := congrArg (C.add (C.neg (f.toFun B.zero))) h1
    rw [C.neg_add, ← C.add_assoc, C.neg_add, C.zero_add] at h2
    exact h2.symm

/-- `L^op : S-CAlg → CAlg`, taking the even part `A₀`. -/
def LOp (A : SuperCRing) : CRing := A.even

/-- Action of `L^op` on superring homomorphisms. -/
def LOpHom {A B : SuperCRing} (f : SuperCRingHom A B) : CRingHom (LOp A) (LOp B) := f.evenHom

/-- Membership in the ideal `A₁ · A₁ ⊆ A₀` generated by products of two odd elements. -/
inductive InOddSq (A : SuperCRing) : A.even.Carrier → Prop
  | zero : InOddSq A A.even.zero
  | prod (x y : A.Odd) : InOddSq A (A.mulOO x y)
  | add {a b : A.even.Carrier} : InOddSq A a → InOddSq A b → InOddSq A (A.even.add a b)

/-- Equivalence relation `a - b ∈ A₁ · A₁` on `A₀`. -/
def oddSqRel (A : SuperCRing) (a b : A.even.Carrier) : Prop :=
  InOddSq A (A.even.add a (A.even.neg b))

/-- `R^op : S-CAlg → CAlg`, the bosonic reduction ring `A₀ / (A₁ · A₁)`. -/
def ROp (A : SuperCRing) : CRing where
  Carrier := Quot (oddSqRel A)
  zero := Quot.mk (oddSqRel A) A.even.zero
  one := Quot.mk (oddSqRel A) A.even.one
  add := quotLift2 (fun a b => Quot.mk (oddSqRel A) (A.even.add a b))
    (fun a b₁ b₂ hb => Quot.sound (by
      have hneg_add : ∀ u v : A.even.Carrier,
          A.even.neg (A.even.add u v) = A.even.add (A.even.neg u) (A.even.neg v) := by
        intro u v
        have h1 : A.even.add (A.even.add u v) (A.even.add (A.even.neg u) (A.even.neg v)) = A.even.zero := by
          rw [A.even.add_assoc, ← A.even.add_assoc v (A.even.neg u), A.even.add_comm v (A.even.neg u),
            A.even.add_assoc (A.even.neg u) v, A.even.add_comm v (A.even.neg v), A.even.neg_add,
            A.even.add_comm (A.even.neg u) A.even.zero, A.even.zero_add, A.even.add_comm, A.even.neg_add]
        have h2 := congrArg (A.even.add (A.even.neg (A.even.add u v))) h1
        rw [← A.even.add_assoc, A.even.neg_add, A.even.zero_add,
          A.even.add_comm (A.even.neg (A.even.add u v)) A.even.zero, A.even.zero_add] at h2
        exact h2.symm
      show InOddSq A (A.even.add (A.even.add a b₁) (A.even.neg (A.even.add a b₂)))
      rw [hneg_add, A.even.add_assoc a b₁, ← A.even.add_assoc b₁ (A.even.neg a),
        A.even.add_comm b₁ (A.even.neg a), A.even.add_assoc (A.even.neg a) b₁,
        ← A.even.add_assoc a (A.even.neg a), A.even.add_comm a (A.even.neg a),
        A.even.neg_add, A.even.zero_add]
      exact hb))
    (fun a₁ a₂ b ha => Quot.sound (by
      have hneg_add : ∀ u v : A.even.Carrier,
          A.even.neg (A.even.add u v) = A.even.add (A.even.neg u) (A.even.neg v) := by
        intro u v
        have h1 : A.even.add (A.even.add u v) (A.even.add (A.even.neg u) (A.even.neg v)) = A.even.zero := by
          rw [A.even.add_assoc, ← A.even.add_assoc v (A.even.neg u), A.even.add_comm v (A.even.neg u),
            A.even.add_assoc (A.even.neg u) v, A.even.add_comm v (A.even.neg v), A.even.neg_add,
            A.even.add_comm (A.even.neg u) A.even.zero, A.even.zero_add, A.even.add_comm, A.even.neg_add]
        have h2 := congrArg (A.even.add (A.even.neg (A.even.add u v))) h1
        rw [← A.even.add_assoc, A.even.neg_add, A.even.zero_add,
          A.even.add_comm (A.even.neg (A.even.add u v)) A.even.zero, A.even.zero_add] at h2
        exact h2.symm
      show InOddSq A (A.even.add (A.even.add a₁ b) (A.even.neg (A.even.add a₂ b)))
      rw [hneg_add, A.even.add_comm (A.even.neg a₂) (A.even.neg b),
        A.even.add_assoc a₁ b, ← A.even.add_assoc b (A.even.neg b),
        A.even.add_comm b (A.even.neg b), A.even.neg_add, A.even.zero_add]
      exact ha))
  neg := Quot.lift
    (fun a => Quot.mk (oddSqRel A) (A.even.neg a))
    (fun a₁ a₂ ha => Quot.sound (by
      have hneg_add : ∀ u v : A.even.Carrier,
          A.even.neg (A.even.add u v) = A.even.add (A.even.neg u) (A.even.neg v) := by
        intro u v
        have h1 : A.even.add (A.even.add u v) (A.even.add (A.even.neg u) (A.even.neg v)) = A.even.zero := by
          rw [A.even.add_assoc, ← A.even.add_assoc v (A.even.neg u), A.even.add_comm v (A.even.neg u),
            A.even.add_assoc (A.even.neg u) v, A.even.add_comm v (A.even.neg v), A.even.neg_add,
            A.even.add_comm (A.even.neg u) A.even.zero, A.even.zero_add, A.even.add_comm, A.even.neg_add]
        have h2 := congrArg (A.even.add (A.even.neg (A.even.add u v))) h1
        rw [← A.even.add_assoc, A.even.neg_add, A.even.zero_add,
          A.even.add_comm (A.even.neg (A.even.add u v)) A.even.zero, A.even.zero_add] at h2
        exact h2.symm
      have hodd_neg : ∀ {a}, InOddSq A a → InOddSq A (A.even.neg a) := by
        intro a h
        induction h with
        | zero =>
          have h0 : A.even.neg A.even.zero = A.even.zero := by
            have h1 := A.even.neg_add A.even.zero
            rw [A.even.add_comm, A.even.zero_add] at h1
            exact h1
          rw [h0]; exact InOddSq.zero
        | prod x y => rw [← A.mulOO_antisymm y x]; exact InOddSq.prod y x
        | add _ _ iha ihb => rw [hneg_add]; exact InOddSq.add iha ihb
      show InOddSq A (A.even.add (A.even.neg a₁) (A.even.neg (A.even.neg a₂)))
      rw [← hneg_add]
      exact hodd_neg ha))
  mul := quotLift2 (fun a b => Quot.mk (oddSqRel A) (A.even.mul a b))
    (fun a b₁ b₂ hb => Quot.sound (by
      have hmul_zero : ∀ r : A.even.Carrier, A.even.mul r A.even.zero = A.even.zero := by
        intro r
        have h1 := A.even.mul_add r A.even.zero A.even.zero
        rw [A.even.zero_add] at h1
        have h2 := congrArg (A.even.add (A.even.neg (A.even.mul r A.even.zero))) h1
        rw [A.even.neg_add, ← A.even.add_assoc, A.even.neg_add, A.even.zero_add] at h2
        exact h2.symm
      have hmul_neg : ∀ r s : A.even.Carrier, A.even.mul r (A.even.neg s) = A.even.neg (A.even.mul r s) := by
        intro r s
        have h1 : A.even.add (A.even.mul r (A.even.neg s)) (A.even.mul r s) = A.even.zero := by
          rw [← A.even.mul_add, A.even.neg_add, hmul_zero]
        have h2 := congrArg (fun t => A.even.add t (A.even.neg (A.even.mul r s))) h1
        rw [A.even.add_assoc, A.even.add_comm (A.even.mul r s), A.even.neg_add,
          A.even.add_comm _ A.even.zero, A.even.zero_add, A.even.zero_add] at h2
        exact h2
      have hodd_mul : ∀ r {u}, InOddSq A u → InOddSq A (A.even.mul r u) := by
        intro r u hu
        induction hu with
        | zero => rw [hmul_zero]; exact InOddSq.zero
        | prod x y => rw [← A.mulOO_smul_left r x y]; exact InOddSq.prod (A.smul r x) y
        | add _ _ iha ihb => rw [A.even.mul_add]; exact InOddSq.add iha ihb
      show InOddSq A (A.even.add (A.even.mul a b₁) (A.even.neg (A.even.mul a b₂)))
      rw [← hmul_neg, ← A.even.mul_add]
      exact hodd_mul a hb))
    (fun a₁ a₂ b ha => Quot.sound (by
      have hmul_zero : ∀ r : A.even.Carrier, A.even.mul r A.even.zero = A.even.zero := by
        intro r
        have h1 := A.even.mul_add r A.even.zero A.even.zero
        rw [A.even.zero_add] at h1
        have h2 := congrArg (A.even.add (A.even.neg (A.even.mul r A.even.zero))) h1
        rw [A.even.neg_add, ← A.even.add_assoc, A.even.neg_add, A.even.zero_add] at h2
        exact h2.symm
      have hmul_neg : ∀ r s : A.even.Carrier, A.even.mul r (A.even.neg s) = A.even.neg (A.even.mul r s) := by
        intro r s
        have h1 : A.even.add (A.even.mul r (A.even.neg s)) (A.even.mul r s) = A.even.zero := by
          rw [← A.even.mul_add, A.even.neg_add, hmul_zero]
        have h2 := congrArg (fun t => A.even.add t (A.even.neg (A.even.mul r s))) h1
        rw [A.even.add_assoc, A.even.add_comm (A.even.mul r s), A.even.neg_add,
          A.even.add_comm _ A.even.zero, A.even.zero_add, A.even.zero_add] at h2
        exact h2
      have hodd_mul : ∀ r {u}, InOddSq A u → InOddSq A (A.even.mul r u) := by
        intro r u hu
        induction hu with
        | zero => rw [hmul_zero]; exact InOddSq.zero
        | prod x y => rw [← A.mulOO_smul_left r x y]; exact InOddSq.prod (A.smul r x) y
        | add _ _ iha ihb => rw [A.even.mul_add]; exact InOddSq.add iha ihb
      show InOddSq A (A.even.add (A.even.mul a₁ b) (A.even.neg (A.even.mul a₂ b)))
      rw [A.even.mul_comm a₁ b, A.even.mul_comm a₂ b, ← hmul_neg, ← A.even.mul_add]
      exact hodd_mul b ha))
  add_assoc x y z := Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    congrArg (Quot.mk (oddSqRel A)) (A.even.add_assoc a b c)
  zero_add x := Quot.inductionOn x fun a => congrArg (Quot.mk (oddSqRel A)) (A.even.zero_add a)
  add_comm x y := Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    congrArg (Quot.mk (oddSqRel A)) (A.even.add_comm a b)
  neg_add x := Quot.inductionOn x fun a => congrArg (Quot.mk (oddSqRel A)) (A.even.neg_add a)
  mul_assoc x y z := Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    congrArg (Quot.mk (oddSqRel A)) (A.even.mul_assoc a b c)
  one_mul x := Quot.inductionOn x fun a => congrArg (Quot.mk (oddSqRel A)) (A.even.one_mul a)
  mul_comm x y := Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    congrArg (Quot.mk (oddSqRel A)) (A.even.mul_comm a b)
  mul_add x y z := Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    congrArg (Quot.mk (oddSqRel A)) (A.even.mul_add a b c)

/-- Canonical quotient map `A₀ → R^op(A) = A₀ / (A₁ · A₁)`. -/
def ROpQuot (A : SuperCRing) : CRingHom A.even (ROp A) where
  toFun := Quot.mk (oddSqRel A)
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Action of `R^op` on superring homomorphisms. -/
def ROpHom {A B : SuperCRing} (f : SuperCRingHom A B) : CRingHom (ROp A) (ROp B) where
  toFun := Quot.lift (fun a => Quot.mk (oddSqRel B) (f.evenHom.toFun a)) (fun a₁ a₂ ha =>
    Quot.sound (by
      have hzero : f.evenHom.toFun A.even.zero = B.even.zero := by
        have h1 := f.evenHom.map_add A.even.zero A.even.zero
        rw [A.even.zero_add] at h1
        have h2 := congrArg (B.even.add (B.even.neg (f.evenHom.toFun A.even.zero))) h1
        rw [B.even.neg_add, ← B.even.add_assoc, B.even.neg_add, B.even.zero_add] at h2
        exact h2.symm
      have hneg : ∀ a, f.evenHom.toFun (A.even.neg a) = B.even.neg (f.evenHom.toFun a) := by
        intro a
        have h1 : B.even.add (f.evenHom.toFun (A.even.neg a)) (f.evenHom.toFun a) = B.even.zero := by
          rw [← f.evenHom.map_add, A.even.neg_add, hzero]
        have h2 := congrArg (fun t => B.even.add t (B.even.neg (f.evenHom.toFun a))) h1
        rw [B.even.add_assoc, B.even.add_comm (f.evenHom.toFun a), B.even.neg_add,
          B.even.add_comm _ B.even.zero, B.even.zero_add, B.even.zero_add] at h2
        exact h2
      show InOddSq B (B.even.add (f.evenHom.toFun a₁) (B.even.neg (f.evenHom.toFun a₂)))
      rw [← hneg, ← f.evenHom.map_add]
      have hmap : ∀ {u}, InOddSq A u → InOddSq B (f.evenHom.toFun u) := by
        intro u hu
        induction hu with
        | zero => rw [hzero]; exact InOddSq.zero
        | prod x y => rw [f.map_mulOO]; exact InOddSq.prod (f.oddFun x) (f.oddFun y)
        | add _ _ iha ihb => rw [f.evenHom.map_add]; exact InOddSq.add iha ihb
      exact hmap ha))
  map_one := congrArg (Quot.mk (oddSqRel B)) f.evenHom.map_one
  map_add x y := Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    congrArg (Quot.mk (oddSqRel B)) (f.evenHom.map_add a b)
  map_mul x y := Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    congrArg (Quot.mk (oddSqRel B)) (f.evenHom.map_mul a b)

/-- A bijection between two types. -/
structure Bijection (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- A presheaf on `Aff = CAlg^op` (covariant functor `CRing → Type 1`). -/
structure AffPSh where
  obj : CRing → Type 1
  map : ∀ {A B : CRing}, CRingHom A B → obj A → obj B
  map_id : ∀ (A : CRing) (x : obj A), map (CRingHom.id A) x = x
  map_comp : ∀ {A B C : CRing} (g : CRingHom B C) (f : CRingHom A B) (x : obj A),
    map (CRingHom.comp g f) x = map g (map f x)

/-- Natural transformation in `PSh(Aff)`. -/
structure AffNat (F G : AffPSh) where
  app : ∀ (B : CRing), F.obj B → G.obj B
  naturality : ∀ {B C : CRing} (f : CRingHom B C) (x : F.obj B),
    app C (F.map f x) = G.map f (app B x)

/-- Identity natural transformation in `PSh(Aff)`. -/
def AffNat.id (F : AffPSh) : AffNat F F where
  app _ x := x
  naturality _ _ := rfl

/-- Composition of natural transformations in `PSh(Aff)`. -/
def AffNat.comp {F G H : AffPSh} (β : AffNat G H) (α : AffNat F G) : AffNat F H where
  app B x := β.app B (α.app B x)
  naturality f x := by rw [α.naturality, β.naturality]

/-- Isomorphism in `PSh(Aff)`. -/
structure AffIso (F G : AffPSh) where
  hom : AffNat F G
  inv : AffNat G F
  hom_inv : AffNat.comp inv hom = AffNat.id F
  inv_hom : AffNat.comp hom inv = AffNat.id G

/-- A presheaf on `SAff = S-CAlg^op` (covariant functor `SuperCRing → Type 1`). -/
structure SAffPSh where
  obj : SuperCRing → Type 1
  map : ∀ {A B : SuperCRing}, SuperCRingHom A B → obj A → obj B
  map_id : ∀ (A : SuperCRing) (x : obj A), map (SuperCRingHom.id A) x = x
  map_comp : ∀ {A B C : SuperCRing} (g : SuperCRingHom B C) (f : SuperCRingHom A B) (x : obj A),
    map (SuperCRingHom.comp g f) x = map g (map f x)

/-- Natural transformation in `PSh(SAff)`. -/
structure SAffNat (F G : SAffPSh) where
  app : ∀ (A : SuperCRing), F.obj A → G.obj A
  naturality : ∀ {A B : SuperCRing} (f : SuperCRingHom A B) (x : F.obj A),
    app B (F.map f x) = G.map f (app A x)

/-- Identity natural transformation in `PSh(SAff)`. -/
def SAffNat.id (F : SAffPSh) : SAffNat F F where
  app _ x := x
  naturality _ _ := rfl

/-- Composition of natural transformations in `PSh(SAff)`. -/
def SAffNat.comp {F G H : SAffPSh} (β : SAffNat G H) (α : SAffNat F G) : SAffNat F H where
  app A x := β.app A (α.app A x)
  naturality f x := by rw [α.naturality, β.naturality]

/-- Isomorphism in `PSh(SAff)`. -/
structure SAffIso (F G : SAffPSh) where
  hom : SAffNat F G
  inv : SAffNat G F
  hom_inv : SAffNat.comp inv hom = SAffNat.id F
  inv_hom : SAffNat.comp hom inv = SAffNat.id G

/-- Representable affine scheme `Spec(B)` in `PSh(Aff)`. -/
def specAff (B : CRing) : AffPSh where
  obj C := ULift (CRingHom B C)
  map f x := ULift.up (CRingHom.comp f x.down)
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Representable affine superscheme `Spec(A)` in `PSh(SAff)`. -/
def specSAff (A : SuperCRing) : SAffPSh where
  obj C := ULift (SuperCRingHom A C)
  map f x := ULift.up (SuperCRingHom.comp f x.down)
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Raw generators for the left Kan extension `L_!(F)(B) = ∫^A Hom(A₀, B) × F(A)`. -/
structure LShriekGen (F : SAffPSh) (B : CRing) : Type 1 where
  src : SuperCRing
  hom : CRingHom (LOp src) B
  elem : F.obj src

/-- Coend relation for `L_!(F)(B)`. -/
inductive LShriekRel (F : SAffPSh) (B : CRing) : LShriekGen F B → LShriekGen F B → Prop
  | step {A₁ A₂ : SuperCRing} (u : SuperCRingHom A₁ A₂) (g : CRingHom (LOp A₂) B) (x : F.obj A₁) :
      LShriekRel F B ⟨A₁, CRingHom.comp g (LOpHom u), x⟩ ⟨A₂, g, F.map u x⟩

/-- 1st functor of the quintuple: `L_! : PSh(SAff) → PSh(Aff)` (bosonic quotient). -/
def LShriek (F : SAffPSh) : AffPSh where
  obj B := Quot (LShriekRel F B)
  map {B C} h := Quot.lift
    (fun t => Quot.mk (LShriekRel F C) ⟨t.src, CRingHom.comp h t.hom, t.elem⟩)
    (fun _ _ hr => by
      cases hr with
      | step u g x => exact Quot.sound (LShriekRel.step u (CRingHom.comp h g) x))
  map_id _ x := Quot.inductionOn x fun _ => rfl
  map_comp _ _ x := Quot.inductionOn x fun _ => rfl

/-- 2nd functor of the quintuple: `L^* ≅ i_! : PSh(Aff) → PSh(SAff)` (purely even inclusion). -/
def LPull (G : AffPSh) : SAffPSh where
  obj A := G.obj (LOp A)
  map f x := G.map (LOpHom f) x
  map_id A x := G.map_id (LOp A) x
  map_comp g f x := G.map_comp (LOpHom g) (LOpHom f) x

/-- 3rd functor of the quintuple: `i^* ≅ R_! : PSh(SAff) → PSh(Aff)` (bosonic reduction). -/
def IPull (F : SAffPSh) : AffPSh where
  obj B := F.obj (iOp B)
  map f x := F.map (iOpHom f) x
  map_id B x := F.map_id (iOp B) x
  map_comp g f x := F.map_comp (iOpHom g) (iOpHom f) x

/-- 4th functor of the quintuple: `R^* ≅ i_* : PSh(Aff) → PSh(SAff)` (restriction along bosonic reduction). -/
def RPull (G : AffPSh) : SAffPSh where
  obj A := G.obj (ROp A)
  map f x := G.map (ROpHom f) x
  map_id A x := by
    have hid : ROpHom (SuperCRingHom.id A) = CRingHom.id (ROp A) := by
      cases h : ROpHom (SuperCRingHom.id A) with
      | mk tf _ _ _ =>
        have hfun : tf = fun y => y := funext fun y => Quot.inductionOn y fun a => by
          have e := congrArg (fun m => m.toFun (Quot.mk (oddSqRel A) a)) h
          exact e.symm
        subst hfun
        rfl
    rw [hid]
    exact G.map_id (ROp A) x
  map_comp {A B C} g f x := by
    have hcomp : ROpHom (SuperCRingHom.comp g f) = CRingHom.comp (ROpHom g) (ROpHom f) := by
      cases h1 : ROpHom (SuperCRingHom.comp g f) with
      | mk tf1 _ _ _ =>
        cases h2 : CRingHom.comp (ROpHom g) (ROpHom f) with
        | mk tf2 _ _ _ =>
          have hfun : tf1 = tf2 := funext fun y => Quot.inductionOn y fun a => by
            have e1 := congrArg (fun m => m.toFun (Quot.mk (oddSqRel A) a)) h1
            have e2 := congrArg (fun m => m.toFun (Quot.mk (oddSqRel A) a)) h2
            exact e1.symm.trans e2
          subst hfun
          rfl
    rw [hcomp]
    exact G.map_comp (ROpHom g) (ROpHom f) x

/-- Action of `R^*` on natural transformations. -/
def RPullNat {G₁ G₂ : AffPSh} (α : AffNat G₁ G₂) : SAffNat (RPull G₁) (RPull G₂) where
  app A x := α.app (ROp A) x
  naturality f x := α.naturality (ROpHom f) x

/-- Natural transformation `specAff C → specAff B` induced by `f : B → C`. -/
def specAffMap {B C : CRing} (f : CRingHom B C) : AffNat (specAff C) (specAff B) where
  app _ x := ULift.up (CRingHom.comp x.down f)
  naturality _ _ := rfl

/-- 5th functor of the quintuple: `R_* : PSh(SAff) → PSh(Aff)` (right Kan extension along `R`). -/
def RStar (F : SAffPSh) : AffPSh where
  obj B := SAffNat (RPull (specAff B)) F
  map f η := SAffNat.comp η (RPullNat (specAffMap f))
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Power `f^n` in a commutative ring `B`. -/
def cringPow (B : CRing) (f : B.Carrier) : Nat → B.Carrier
  | 0 => B.one
  | n + 1 => B.mul (cringPow B f n) f

/-- Localization relation on `B × Nat` for inverting `f ∈ B`. -/
def locRel (B : CRing) (f : B.Carrier) (p q : B.Carrier × Nat) : Prop :=
  ∃ k : Nat, B.mul (cringPow B f k) (B.mul (cringPow B f q.2) p.1) =
    B.mul (cringPow B f k) (B.mul (cringPow B f p.2) q.1)

/-- Localization `B_f` of a commutative ring `B` at `f ∈ B`. -/
def locRing (B : CRing) (f : B.Carrier) : CRing where
  Carrier := Quot (locRel B f)
  zero := Quot.mk (locRel B f) (B.zero, 0)
  one := Quot.mk (locRel B f) (B.one, 0)
  add := quotLift2
    (fun p q => Quot.mk (locRel B f)
      (B.add (B.mul (cringPow B f q.2) p.1) (B.mul (cringPow B f p.2) q.1), p.2 + q.2))
    (fun p q₁ q₂ ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hpow_add : ∀ m n, cringPow B f (m + n) = B.mul (cringPow B f m) (cringPow B f n) := by
        intro m n; induction n with
        | zero => show cringPow B f m = B.mul (cringPow B f m) B.one; rw [B.mul_comm, B.one_mul]
        | succ n ih => show B.mul (cringPow B f (m + n)) f = B.mul (cringPow B f m) (B.mul (cringPow B f n) f); rw [ih, B.mul_assoc]
      dsimp only
      rw [hpow_add, hpow_add, B.mul_add, B.mul_add, B.mul_add, B.mul_add]
      have h1 : B.mul (cringPow B f k)
          (B.mul (B.mul (cringPow B f p.2) (cringPow B f q₂.2)) (B.mul (cringPow B f q₁.2) p.1)) =
        B.mul (cringPow B f k)
          (B.mul (B.mul (cringPow B f p.2) (cringPow B f q₁.2)) (B.mul (cringPow B f q₂.2) p.1)) := by
        congr 1
        rw [B.mul_assoc (cringPow B f p.2), B.mul_assoc (cringPow B f p.2),
          ← B.mul_assoc (cringPow B f q₂.2), ← B.mul_assoc (cringPow B f q₁.2),
          B.mul_comm (cringPow B f q₂.2) (cringPow B f q₁.2)]
      have h2 : B.mul (cringPow B f k)
          (B.mul (B.mul (cringPow B f p.2) (cringPow B f q₂.2)) (B.mul (cringPow B f p.2) q₁.1)) =
        B.mul (cringPow B f k)
          (B.mul (B.mul (cringPow B f p.2) (cringPow B f q₁.2)) (B.mul (cringPow B f p.2) q₂.1)) := by
        have hm : ∀ (a b c : B.Carrier),
            B.mul (cringPow B f k) (B.mul (B.mul a b) (B.mul a c)) =
            B.mul (B.mul a a) (B.mul (cringPow B f k) (B.mul b c)) := by
          intro a b c
          rw [← B.mul_assoc (cringPow B f k), B.mul_comm (cringPow B f k) (B.mul a b),
            B.mul_assoc (B.mul a b), B.mul_assoc a b,
            ← B.mul_assoc b (cringPow B f k), B.mul_comm b (cringPow B f k),
            B.mul_assoc (cringPow B f k) b, ← B.mul_assoc b a c, B.mul_comm b a,
            B.mul_assoc a b c, ← B.mul_assoc (cringPow B f k) a, B.mul_comm (cringPow B f k) a,
            B.mul_assoc a (cringPow B f k), ← B.mul_assoc a a]
        rw [hm, hm, hk]
      rw [h1, h2]⟩)
    (fun p₁ p₂ q ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hpow_add : ∀ m n, cringPow B f (m + n) = B.mul (cringPow B f m) (cringPow B f n) := by
        intro m n; induction n with
        | zero => show cringPow B f m = B.mul (cringPow B f m) B.one; rw [B.mul_comm, B.one_mul]
        | succ n ih => show B.mul (cringPow B f (m + n)) f = B.mul (cringPow B f m) (B.mul (cringPow B f n) f); rw [ih, B.mul_assoc]
      dsimp only
      rw [hpow_add, hpow_add, B.mul_add, B.mul_add, B.mul_add, B.mul_add]
      have h1 : B.mul (cringPow B f k)
          (B.mul (B.mul (cringPow B f p₂.2) (cringPow B f q.2)) (B.mul (cringPow B f q.2) p₁.1)) =
        B.mul (cringPow B f k)
          (B.mul (B.mul (cringPow B f p₁.2) (cringPow B f q.2)) (B.mul (cringPow B f q.2) p₂.1)) := by
        have hm : ∀ (a b c : B.Carrier),
            B.mul (cringPow B f k) (B.mul (B.mul a b) (B.mul b c)) =
            B.mul (B.mul b b) (B.mul (cringPow B f k) (B.mul a c)) := by
          intro a b c
          rw [B.mul_comm a b, ← B.mul_assoc (cringPow B f k),
            B.mul_comm (cringPow B f k) (B.mul b a), B.mul_assoc (B.mul b a), B.mul_assoc b a,
            ← B.mul_assoc a (cringPow B f k), B.mul_comm a (cringPow B f k),
            B.mul_assoc (cringPow B f k) a, ← B.mul_assoc a b c, B.mul_comm a b,
            B.mul_assoc b a c, ← B.mul_assoc (cringPow B f k) b, B.mul_comm (cringPow B f k) b,
            B.mul_assoc b (cringPow B f k), ← B.mul_assoc b b]
        rw [hm, hm, hk]
      have h2 : B.mul (cringPow B f k)
          (B.mul (B.mul (cringPow B f p₂.2) (cringPow B f q.2)) (B.mul (cringPow B f p₁.2) q.1)) =
        B.mul (cringPow B f k)
          (B.mul (B.mul (cringPow B f p₁.2) (cringPow B f q.2)) (B.mul (cringPow B f p₂.2) q.1)) := by
        congr 1
        rw [B.mul_comm (cringPow B f p₂.2) (cringPow B f q.2),
          B.mul_comm (cringPow B f p₁.2) (cringPow B f q.2),
          B.mul_assoc (cringPow B f q.2), B.mul_assoc (cringPow B f q.2),
          ← B.mul_assoc (cringPow B f p₂.2), ← B.mul_assoc (cringPow B f p₁.2),
          B.mul_comm (cringPow B f p₂.2) (cringPow B f p₁.2)]
      rw [h1, h2]⟩)
  neg := Quot.lift
    (fun p => Quot.mk (locRel B f) (B.neg p.1, p.2))
    (fun p q ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hmul_zero : ∀ a : B.Carrier, B.mul a B.zero = B.zero := by
        intro a; have h1 := B.mul_add a B.zero B.zero; rw [B.zero_add] at h1
        have h2 := congrArg (B.add (B.neg (B.mul a B.zero))) h1
        rw [B.neg_add, ← B.add_assoc, B.neg_add, B.zero_add] at h2; exact h2.symm
      have hmul_neg : ∀ a b : B.Carrier, B.mul a (B.neg b) = B.neg (B.mul a b) := by
        intro a b
        have h1 : B.add (B.mul a (B.neg b)) (B.mul a b) = B.zero := by rw [← B.mul_add, B.neg_add, hmul_zero]
        have h2 := congrArg (fun t => B.add t (B.neg (B.mul a b))) h1
        rw [B.add_assoc, B.add_comm (B.mul a b), B.neg_add, B.add_comm _ B.zero, B.zero_add, B.zero_add] at h2
        exact h2
      dsimp only; rw [hmul_neg, hmul_neg, hmul_neg, hmul_neg, hk]⟩)
  mul := quotLift2
    (fun p q => Quot.mk (locRel B f) (B.mul p.1 q.1, p.2 + q.2))
    (fun p q₁ q₂ ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hpow_add : ∀ m n, cringPow B f (m + n) = B.mul (cringPow B f m) (cringPow B f n) := by
        intro m n; induction n with
        | zero => show cringPow B f m = B.mul (cringPow B f m) B.one; rw [B.mul_comm, B.one_mul]
        | succ n ih => show B.mul (cringPow B f (m + n)) f = B.mul (cringPow B f m) (B.mul (cringPow B f n) f); rw [ih, B.mul_assoc]
      dsimp only
      rw [hpow_add, hpow_add]
      have hm : ∀ (a b c d : B.Carrier),
          B.mul (cringPow B f k) (B.mul (B.mul a b) (B.mul c d)) =
          B.mul (B.mul a c) (B.mul (cringPow B f k) (B.mul b d)) := by
        intro a b c d
        rw [← B.mul_assoc (cringPow B f k), B.mul_comm (cringPow B f k) (B.mul a b),
          B.mul_assoc (B.mul a b), B.mul_assoc a b,
          ← B.mul_assoc b (cringPow B f k), B.mul_comm b (cringPow B f k),
          B.mul_assoc (cringPow B f k) b, ← B.mul_assoc b c d, B.mul_comm b c,
          B.mul_assoc c b d, ← B.mul_assoc (cringPow B f k) c, B.mul_comm (cringPow B f k) c,
          B.mul_assoc c (cringPow B f k), ← B.mul_assoc a c]
      rw [hm, hm, hk]⟩)
    (fun p₁ p₂ q ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hpow_add : ∀ m n, cringPow B f (m + n) = B.mul (cringPow B f m) (cringPow B f n) := by
        intro m n; induction n with
        | zero => show cringPow B f m = B.mul (cringPow B f m) B.one; rw [B.mul_comm, B.one_mul]
        | succ n ih => show B.mul (cringPow B f (m + n)) f = B.mul (cringPow B f m) (B.mul (cringPow B f n) f); rw [ih, B.mul_assoc]
      dsimp only
      rw [hpow_add, hpow_add]
      have hm : ∀ (a b c d : B.Carrier),
          B.mul (cringPow B f k) (B.mul (B.mul a b) (B.mul c d)) =
          B.mul (B.mul b d) (B.mul (cringPow B f k) (B.mul a c)) := by
        intro a b c d
        rw [B.mul_comm a b, B.mul_comm c d, ← B.mul_assoc (cringPow B f k),
          B.mul_comm (cringPow B f k) (B.mul b a), B.mul_assoc (B.mul b a), B.mul_assoc b a,
          ← B.mul_assoc a (cringPow B f k), B.mul_comm a (cringPow B f k),
          B.mul_assoc (cringPow B f k) a, ← B.mul_assoc a d c, B.mul_comm a d,
          B.mul_assoc d a c, ← B.mul_assoc (cringPow B f k) d, B.mul_comm (cringPow B f k) d,
          B.mul_assoc d (cringPow B f k), ← B.mul_assoc b d]
      rw [hm, hm, hk]⟩)
  add_assoc x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r => Quot.sound ⟨0, by
    have hpow_add : ∀ m n, cringPow B f (m + n) = B.mul (cringPow B f m) (cringPow B f n) := by
      intro m n; induction n with
      | zero => show cringPow B f m = B.mul (cringPow B f m) B.one; rw [B.mul_comm, B.one_mul]
      | succ n ih => show B.mul (cringPow B f (m + n)) f = B.mul (cringPow B f m) (B.mul (cringPow B f n) f); rw [ih, B.mul_assoc]
    dsimp only [cringPow]
    rw [B.one_mul, B.one_mul, hpow_add, hpow_add, hpow_add, hpow_add, hpow_add,
      B.mul_add, B.mul_add, B.mul_add, B.mul_add, B.mul_add, B.mul_add, B.add_assoc]
    have h1 : B.mul (B.mul (cringPow B f p.2) (B.mul (cringPow B f q.2) (cringPow B f r.2)))
        (B.mul (cringPow B f r.2) (B.mul (cringPow B f q.2) p.1)) =
      B.mul (B.mul (B.mul (cringPow B f p.2) (cringPow B f q.2)) (cringPow B f r.2))
        (B.mul (B.mul (cringPow B f q.2) (cringPow B f r.2)) p.1) := by
      rw [← B.mul_assoc (cringPow B f p.2) (cringPow B f q.2) (cringPow B f r.2),
        B.mul_comm (cringPow B f r.2) (B.mul (cringPow B f q.2) p.1),
        B.mul_assoc (cringPow B f q.2) p.1, B.mul_comm p.1 (cringPow B f r.2),
        ← B.mul_assoc (cringPow B f q.2)]
    have h2 : B.mul (B.mul (cringPow B f p.2) (B.mul (cringPow B f q.2) (cringPow B f r.2)))
        (B.mul (cringPow B f r.2) (B.mul (cringPow B f p.2) q.1)) =
      B.mul (B.mul (B.mul (cringPow B f p.2) (cringPow B f q.2)) (cringPow B f r.2))
        (B.mul (cringPow B f p.2) (B.mul (cringPow B f r.2) q.1)) := by
      rw [← B.mul_assoc (cringPow B f p.2) (cringPow B f q.2) (cringPow B f r.2),
        ← B.mul_assoc (cringPow B f r.2) (cringPow B f p.2),
        B.mul_comm (cringPow B f r.2) (cringPow B f p.2), B.mul_assoc (cringPow B f p.2) (cringPow B f r.2) q.1]
    have h3 : B.mul (B.mul (cringPow B f p.2) (B.mul (cringPow B f q.2) (cringPow B f r.2)))
        (B.mul (B.mul (cringPow B f p.2) (cringPow B f q.2)) r.1) =
      B.mul (B.mul (B.mul (cringPow B f p.2) (cringPow B f q.2)) (cringPow B f r.2))
        (B.mul (cringPow B f p.2) (B.mul (cringPow B f q.2) r.1)) := by
      rw [← B.mul_assoc (cringPow B f p.2) (cringPow B f q.2) (cringPow B f r.2),
        B.mul_assoc (cringPow B f p.2) (cringPow B f q.2) r.1]
    rw [h1, h2, h3]⟩
  zero_add x := Quot.inductionOn x fun p => Quot.sound ⟨0, by
    have hmul_zero : ∀ a : B.Carrier, B.mul a B.zero = B.zero := by
      intro a; have h1 := B.mul_add a B.zero B.zero; rw [B.zero_add] at h1
      have h2 := congrArg (B.add (B.neg (B.mul a B.zero))) h1
      rw [B.neg_add, ← B.add_assoc, B.neg_add, B.zero_add] at h2; exact h2.symm
    dsimp only [cringPow]
    rw [B.one_mul, B.one_mul, B.one_mul, hmul_zero, B.zero_add, Nat.zero_add]⟩
  add_comm x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.sound ⟨0, by
    dsimp only [cringPow]
    rw [B.one_mul, B.one_mul, Nat.add_comm p.2 q.2, B.add_comm]⟩
  neg_add x := Quot.inductionOn x fun p => Quot.sound ⟨0, by
    have hmul_zero : ∀ a : B.Carrier, B.mul a B.zero = B.zero := by
      intro a; have h1 := B.mul_add a B.zero B.zero; rw [B.zero_add] at h1
      have h2 := congrArg (B.add (B.neg (B.mul a B.zero))) h1
      rw [B.neg_add, ← B.add_assoc, B.neg_add, B.zero_add] at h2; exact h2.symm
    have hmul_neg : ∀ a b : B.Carrier, B.mul a (B.neg b) = B.neg (B.mul a b) := by
      intro a b
      have h1 : B.add (B.mul a (B.neg b)) (B.mul a b) = B.zero := by rw [← B.mul_add, B.neg_add, hmul_zero]
      have h2 := congrArg (fun t => B.add t (B.neg (B.mul a b))) h1
      rw [B.add_assoc, B.add_comm (B.mul a b), B.neg_add, B.add_comm _ B.zero, B.zero_add, B.zero_add] at h2
      exact h2
    dsimp only [cringPow]
    rw [B.one_mul, B.one_mul, B.one_mul, hmul_neg, B.neg_add, hmul_zero]⟩
  mul_assoc x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r => Quot.sound ⟨0, by
    dsimp only [cringPow]
    rw [B.one_mul, B.one_mul, Nat.add_assoc, B.mul_assoc]⟩
  one_mul x := Quot.inductionOn x fun p => Quot.sound ⟨0, by
    dsimp only [cringPow]
    rw [B.one_mul, B.one_mul, B.one_mul, Nat.zero_add]⟩
  mul_comm x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.sound ⟨0, by
    dsimp only [cringPow]
    rw [B.one_mul, B.one_mul, Nat.add_comm p.2 q.2, B.mul_comm p.1 q.1]⟩
  mul_add x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r => Quot.sound ⟨0, by
    have hpow_add : ∀ m n, cringPow B f (m + n) = B.mul (cringPow B f m) (cringPow B f n) := by
      intro m n; induction n with
      | zero => show cringPow B f m = B.mul (cringPow B f m) B.one; rw [B.mul_comm, B.one_mul]
      | succ n ih => show B.mul (cringPow B f (m + n)) f = B.mul (cringPow B f m) (B.mul (cringPow B f n) f); rw [ih, B.mul_assoc]
    dsimp only [cringPow]
    rw [B.one_mul, B.one_mul, hpow_add, hpow_add, hpow_add, hpow_add, hpow_add,
      B.mul_add, B.mul_add, B.mul_add]
    have h1 : B.mul (B.mul (B.mul (cringPow B f p.2) (cringPow B f q.2))
          (B.mul (cringPow B f p.2) (cringPow B f r.2)))
        (B.mul p.1 (B.mul (cringPow B f r.2) q.1)) =
      B.mul (B.mul (cringPow B f p.2) (B.mul (cringPow B f q.2) (cringPow B f r.2)))
        (B.mul (B.mul (cringPow B f p.2) (cringPow B f r.2)) (B.mul p.1 q.1)) := by
      have ha : ∀ (a b c d e : B.Carrier),
          B.mul (B.mul (B.mul a b) (B.mul a c)) (B.mul d (B.mul c e)) =
          B.mul (B.mul a (B.mul b c)) (B.mul (B.mul a c) (B.mul d e)) := by
        intro a b c d e
        rw [B.mul_assoc (B.mul a b) (B.mul a c),
          B.mul_comm d (B.mul c e), ← B.mul_assoc (B.mul a c) (B.mul c e) d,
          B.mul_comm (B.mul a c) (B.mul c e), B.mul_assoc (B.mul c e) (B.mul a c) d,
          ← B.mul_assoc (B.mul a b) (B.mul c e), ← B.mul_assoc (B.mul a b) c e,
          B.mul_assoc a b c, B.mul_assoc (B.mul a (B.mul b c)) e,
          B.mul_comm e (B.mul (B.mul a c) d), B.mul_assoc (B.mul a c) d e]
      exact ha _ _ _ _ _
    have h2 : B.mul (B.mul (B.mul (cringPow B f p.2) (cringPow B f q.2))
          (B.mul (cringPow B f p.2) (cringPow B f r.2)))
        (B.mul p.1 (B.mul (cringPow B f q.2) r.1)) =
      B.mul (B.mul (cringPow B f p.2) (B.mul (cringPow B f q.2) (cringPow B f r.2)))
        (B.mul (B.mul (cringPow B f p.2) (cringPow B f q.2)) (B.mul p.1 r.1)) := by
      have ha : ∀ (a b c d e : B.Carrier),
          B.mul (B.mul (B.mul a b) (B.mul a c)) (B.mul d (B.mul b e)) =
          B.mul (B.mul a (B.mul b c)) (B.mul (B.mul a b) (B.mul d e)) := by
        intro a b c d e
        rw [B.mul_comm (B.mul a b) (B.mul a c), B.mul_assoc (B.mul a c) (B.mul a b),
          B.mul_comm d (B.mul b e), ← B.mul_assoc (B.mul a b) (B.mul b e) d,
          B.mul_comm (B.mul a b) (B.mul b e), B.mul_assoc (B.mul b e) (B.mul a b) d,
          ← B.mul_assoc (B.mul a c) (B.mul b e), ← B.mul_assoc (B.mul a c) b e,
          B.mul_assoc a c b, B.mul_comm c b, B.mul_assoc (B.mul a (B.mul b c)) e,
          B.mul_comm e (B.mul (B.mul a b) d), B.mul_assoc (B.mul a b) d e]
      exact ha _ _ _ _ _
    rw [h1, h2]⟩

/-- Canonical localization map `B → B_f`. -/
def locRingHom (B : CRing) (f : B.Carrier) : CRingHom B (locRing B f) where
  toFun b := Quot.mk (locRel B f) (b, 0)
  map_one := rfl
  map_add a b := Quot.sound ⟨0, by dsimp only [cringPow]; rw [B.one_mul, B.one_mul, B.one_mul, B.one_mul, B.one_mul, B.one_mul]⟩
  map_mul _ _ := rfl

/-- Canonical map `B_f → B_{f·g}`. -/
def locRingMulHom (B : CRing) (f g : B.Carrier) : CRingHom (locRing B f) (locRing B (B.mul f g)) where
  toFun := Quot.lift
    (fun p => Quot.mk (locRel B (B.mul f g)) (B.mul (cringPow B g p.2) p.1, p.2))
    (fun p q ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hpow : ∀ n, cringPow B (B.mul f g) n = B.mul (cringPow B f n) (cringPow B g n) := by
        intro n; induction n with
        | zero => exact (B.one_mul B.one).symm
        | succ n ih =>
          show B.mul (cringPow B (B.mul f g) n) (B.mul f g) =
            B.mul (B.mul (cringPow B f n) f) (B.mul (cringPow B g n) g)
          rw [ih, B.mul_assoc (cringPow B f n), ← B.mul_assoc (cringPow B g n) f g,
            B.mul_comm (cringPow B g n) f, B.mul_assoc f (cringPow B g n) g,
            ← B.mul_assoc (cringPow B f n) f]
      dsimp only
      rw [hpow k, hpow q.2, hpow p.2]
      have hm : ∀ (a1 a2 b1 b2 c2 x : B.Carrier),
          B.mul (B.mul a1 a2) (B.mul (B.mul b1 b2) (B.mul c2 x)) =
          B.mul (B.mul a2 (B.mul b2 c2)) (B.mul a1 (B.mul b1 x)) := by
        intro a1 a2 b1 b2 c2 x
        rw [B.mul_comm a1 a2, B.mul_assoc a2 a1,
          ← B.mul_assoc (B.mul b1 b2) c2 x, B.mul_comm b1 b2, B.mul_assoc b2 b1 c2,
          B.mul_comm b1 c2, ← B.mul_assoc b2 c2 b1, B.mul_assoc (B.mul b2 c2) b1 x,
          ← B.mul_assoc a1 (B.mul b2 c2), B.mul_comm a1 (B.mul b2 c2),
          B.mul_assoc (B.mul b2 c2) a1, ← B.mul_assoc a2 (B.mul b2 c2)]
      rw [hm, hm, B.mul_comm (cringPow B g p.2) (cringPow B g q.2), hk]⟩)
  map_one := Quot.sound ⟨0, by dsimp only [cringPow]; rw [B.one_mul, B.one_mul, B.one_mul]⟩
  map_add x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.sound ⟨0, by
    have hpow : ∀ n, cringPow B (B.mul f g) n = B.mul (cringPow B f n) (cringPow B g n) := by
      intro n; induction n with
      | zero => exact (B.one_mul B.one).symm
      | succ n ih =>
        show B.mul (cringPow B (B.mul f g) n) (B.mul f g) =
          B.mul (B.mul (cringPow B f n) f) (B.mul (cringPow B g n) g)
        rw [ih, B.mul_assoc (cringPow B f n), ← B.mul_assoc (cringPow B g n) f g,
          B.mul_comm (cringPow B g n) f, B.mul_assoc f (cringPow B g n) g,
          ← B.mul_assoc (cringPow B f n) f]
    have hpow_add : ∀ m n, cringPow B g (m + n) = B.mul (cringPow B g m) (cringPow B g n) := by
      intro m n; induction n with
      | zero => show cringPow B g m = B.mul (cringPow B g m) B.one; rw [B.mul_comm, B.one_mul]
      | succ n ih => show B.mul (cringPow B g (m + n)) g = B.mul (cringPow B g m) (B.mul (cringPow B g n) g); rw [ih, B.mul_assoc]
    dsimp only [cringPow]
    rw [B.one_mul, B.one_mul, hpow_add p.2 q.2, hpow q.2, hpow p.2, B.mul_add]
    have h1 : B.mul (B.mul (cringPow B g p.2) (cringPow B g q.2)) (B.mul (cringPow B f q.2) p.1) =
        B.mul (B.mul (cringPow B f q.2) (cringPow B g q.2)) (B.mul (cringPow B g p.2) p.1) := by
      rw [B.mul_comm (cringPow B g p.2) (cringPow B g q.2), B.mul_assoc (cringPow B g q.2),
        ← B.mul_assoc (cringPow B g p.2) (cringPow B f q.2),
        B.mul_comm (cringPow B g p.2) (cringPow B f q.2),
        B.mul_assoc (cringPow B f q.2) (cringPow B g p.2),
        ← B.mul_assoc (cringPow B g q.2) (cringPow B f q.2),
        B.mul_comm (cringPow B g q.2) (cringPow B f q.2)]
    have h2 : B.mul (B.mul (cringPow B g p.2) (cringPow B g q.2)) (B.mul (cringPow B f p.2) q.1) =
        B.mul (B.mul (cringPow B f p.2) (cringPow B g p.2)) (B.mul (cringPow B g q.2) q.1) := by
      rw [B.mul_assoc (cringPow B g p.2),
        ← B.mul_assoc (cringPow B g q.2) (cringPow B f p.2),
        B.mul_comm (cringPow B g q.2) (cringPow B f p.2),
        B.mul_assoc (cringPow B f p.2) (cringPow B g q.2),
        ← B.mul_assoc (cringPow B g p.2) (cringPow B f p.2),
        B.mul_comm (cringPow B g p.2) (cringPow B f p.2)]
    rw [h1, h2]⟩
  map_mul x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.sound ⟨0, by
    have hpow_add : ∀ m n, cringPow B g (m + n) = B.mul (cringPow B g m) (cringPow B g n) := by
      intro m n; induction n with
      | zero => show cringPow B g m = B.mul (cringPow B g m) B.one; rw [B.mul_comm, B.one_mul]
      | succ n ih => show B.mul (cringPow B g (m + n)) g = B.mul (cringPow B g m) (B.mul (cringPow B g n) g); rw [ih, B.mul_assoc]
    dsimp only [cringPow]
    rw [B.one_mul, B.one_mul, hpow_add p.2 q.2, B.mul_assoc (cringPow B g p.2),
      ← B.mul_assoc (cringPow B g q.2) p.1, B.mul_comm (cringPow B g q.2) p.1,
      B.mul_assoc p.1 (cringPow B g q.2), ← B.mul_assoc (cringPow B g p.2) p.1]⟩

/-- Canonical commutativity isomorphism `B_{g·f} → B_{f·g}`. -/
def locRingCommHom (B : CRing) (f g : B.Carrier) :
    CRingHom (locRing B (B.mul g f)) (locRing B (B.mul f g)) where
  toFun := Quot.lift (fun p => Quot.mk (locRel B (B.mul f g)) p)
    (fun _ _ ⟨k, hk⟩ => Quot.sound ⟨k, by rw [B.mul_comm f g]; exact hk⟩)
  map_one := rfl
  map_add x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => Quot.sound ⟨0, by rw [B.mul_comm f g]⟩
  map_mul x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

/-- Localization relation on `A.Odd × Nat` for inverting an even element `f ∈ A₀`. -/
def locOddRel (A : SuperCRing) (f : A.even.Carrier) (p q : A.Odd × Nat) : Prop :=
  ∃ k : Nat, A.smul (cringPow A.even f k) (A.smul (cringPow A.even f q.2) p.1) =
    A.smul (cringPow A.even f k) (A.smul (cringPow A.even f p.2) q.1)

/-- Localization `A_f` of a supercommutative ring `A` at an even element `f ∈ A₀`. -/
def locSuperRing (A : SuperCRing) (f : A.even.Carrier) : SuperCRing where
  even := locRing A.even f
  Odd := Quot (locOddRel A f)
  oddZero := Quot.mk (locOddRel A f) (A.oddZero, 0)
  oddAdd := quotLift2
    (fun p q => Quot.mk (locOddRel A f)
      (A.oddAdd (A.smul (cringPow A.even f q.2) p.1) (A.smul (cringPow A.even f p.2) q.1), p.2 + q.2))
    (fun p q₁ q₂ ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hpow_add : ∀ m n, cringPow A.even f (m + n) = A.even.mul (cringPow A.even f m) (cringPow A.even f n) := by
        intro m n; induction n with
        | zero => show cringPow A.even f m = A.even.mul (cringPow A.even f m) A.even.one; rw [A.even.mul_comm, A.even.one_mul]
        | succ n ih => show A.even.mul (cringPow A.even f (m + n)) f = A.even.mul (cringPow A.even f m) (A.even.mul (cringPow A.even f n) f); rw [ih, A.even.mul_assoc]
      dsimp only
      rw [hpow_add, hpow_add, A.smul_add, A.smul_add, A.smul_add, A.smul_add]
      have h1 : A.smul (cringPow A.even f k)
          (A.smul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q₂.2))
            (A.smul (cringPow A.even f q₁.2) p.1)) =
        A.smul (cringPow A.even f k)
          (A.smul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q₁.2))
            (A.smul (cringPow A.even f q₂.2) p.1)) := by
        congr 1
        rw [← A.smul_mul, ← A.smul_mul, A.even.mul_assoc (cringPow A.even f p.2),
          A.even.mul_assoc (cringPow A.even f p.2),
          A.even.mul_comm (cringPow A.even f q₂.2) (cringPow A.even f q₁.2)]
      have h2 : A.smul (cringPow A.even f k)
          (A.smul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q₂.2))
            (A.smul (cringPow A.even f p.2) q₁.1)) =
        A.smul (cringPow A.even f k)
          (A.smul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q₁.2))
            (A.smul (cringPow A.even f p.2) q₂.1)) := by
        have hm : ∀ (a b : A.even.Carrier) (c : A.Odd),
            A.smul (cringPow A.even f k) (A.smul (A.even.mul a b) (A.smul a c)) =
            A.smul (A.even.mul a a) (A.smul (cringPow A.even f k) (A.smul b c)) := by
          intro a b c
          rw [← A.smul_mul, ← A.smul_mul, ← A.smul_mul, ← A.smul_mul]
          congr 1
          rw [A.even.mul_assoc (cringPow A.even f k), A.even.mul_comm (cringPow A.even f k),
            A.even.mul_assoc (A.even.mul a b), A.even.mul_assoc a b,
            A.even.mul_comm b (A.even.mul a (cringPow A.even f k)),
            ← A.even.mul_assoc a (A.even.mul a (cringPow A.even f k)) b,
            ← A.even.mul_assoc a a (cringPow A.even f k), A.even.mul_assoc (A.even.mul a a)]
        rw [hm, hm, hk]
      rw [h1, h2]⟩)
    (fun p₁ p₂ q ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hpow_add : ∀ m n, cringPow A.even f (m + n) = A.even.mul (cringPow A.even f m) (cringPow A.even f n) := by
        intro m n; induction n with
        | zero => show cringPow A.even f m = A.even.mul (cringPow A.even f m) A.even.one; rw [A.even.mul_comm, A.even.one_mul]
        | succ n ih => show A.even.mul (cringPow A.even f (m + n)) f = A.even.mul (cringPow A.even f m) (A.even.mul (cringPow A.even f n) f); rw [ih, A.even.mul_assoc]
      dsimp only
      rw [hpow_add, hpow_add, A.smul_add, A.smul_add, A.smul_add, A.smul_add]
      have h1 : A.smul (cringPow A.even f k)
          (A.smul (A.even.mul (cringPow A.even f p₂.2) (cringPow A.even f q.2))
            (A.smul (cringPow A.even f q.2) p₁.1)) =
        A.smul (cringPow A.even f k)
          (A.smul (A.even.mul (cringPow A.even f p₁.2) (cringPow A.even f q.2))
            (A.smul (cringPow A.even f q.2) p₂.1)) := by
        have hm : ∀ (a b : A.even.Carrier) (c : A.Odd),
            A.smul (cringPow A.even f k) (A.smul (A.even.mul a b) (A.smul b c)) =
            A.smul (A.even.mul b b) (A.smul (cringPow A.even f k) (A.smul a c)) := by
          intro a b c
          rw [← A.smul_mul, ← A.smul_mul, ← A.smul_mul, ← A.smul_mul]
          congr 1
          rw [A.even.mul_comm a b, A.even.mul_assoc (cringPow A.even f k),
            A.even.mul_comm (cringPow A.even f k), A.even.mul_assoc (A.even.mul b a),
            A.even.mul_assoc b a, A.even.mul_comm a (A.even.mul b (cringPow A.even f k)),
            ← A.even.mul_assoc b (A.even.mul b (cringPow A.even f k)) a,
            ← A.even.mul_assoc b b (cringPow A.even f k), A.even.mul_assoc (A.even.mul b b)]
        rw [hm, hm, hk]
      have h2 : A.smul (cringPow A.even f k)
          (A.smul (A.even.mul (cringPow A.even f p₂.2) (cringPow A.even f q.2))
            (A.smul (cringPow A.even f p₁.2) q.1)) =
        A.smul (cringPow A.even f k)
          (A.smul (A.even.mul (cringPow A.even f p₁.2) (cringPow A.even f q.2))
            (A.smul (cringPow A.even f p₂.2) q.1)) := by
        congr 1
        rw [← A.smul_mul, ← A.smul_mul, A.even.mul_comm (cringPow A.even f p₂.2) (cringPow A.even f q.2),
          A.even.mul_comm (cringPow A.even f p₁.2) (cringPow A.even f q.2),
          A.even.mul_assoc (cringPow A.even f q.2), A.even.mul_assoc (cringPow A.even f q.2),
          A.even.mul_comm (cringPow A.even f p₂.2) (cringPow A.even f p₁.2)]
      rw [h1, h2]⟩)
  oddNeg := Quot.lift
    (fun p => Quot.mk (locOddRel A f) (A.oddNeg p.1, p.2))
    (fun p q ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hsmul_oddZero : ∀ a, A.smul a A.oddZero = A.oddZero := by
        intro a; have h1 := A.smul_add a A.oddZero A.oddZero; rw [A.odd_zero_add] at h1
        have h2 := congrArg (A.oddAdd (A.oddNeg (A.smul a A.oddZero))) h1
        rw [A.odd_neg_add, ← A.odd_add_assoc, A.odd_neg_add, A.odd_zero_add] at h2; exact h2.symm
      have hsmul_oddNeg : ∀ a x, A.smul a (A.oddNeg x) = A.oddNeg (A.smul a x) := by
        intro a x
        have h1 : A.oddAdd (A.smul a (A.oddNeg x)) (A.smul a x) = A.oddZero := by
          rw [← A.smul_add, A.odd_neg_add, hsmul_oddZero]
        have h2 := congrArg (fun t => A.oddAdd t (A.oddNeg (A.smul a x))) h1
        rw [A.odd_add_assoc, A.odd_add_comm (A.smul a x), A.odd_neg_add,
          A.odd_add_comm _ A.oddZero, A.odd_zero_add, A.odd_zero_add] at h2
        exact h2
      dsimp only; rw [hsmul_oddNeg, hsmul_oddNeg, hsmul_oddNeg, hsmul_oddNeg, hk]⟩)
  odd_add_assoc x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r => Quot.sound ⟨0, by
    have hpow_add : ∀ m n, cringPow A.even f (m + n) = A.even.mul (cringPow A.even f m) (cringPow A.even f n) := by
      intro m n; induction n with
      | zero => show cringPow A.even f m = A.even.mul (cringPow A.even f m) A.even.one; rw [A.even.mul_comm, A.even.one_mul]
      | succ n ih => show A.even.mul (cringPow A.even f (m + n)) f = A.even.mul (cringPow A.even f m) (A.even.mul (cringPow A.even f n) f); rw [ih, A.even.mul_assoc]
    dsimp only [cringPow]
    rw [A.smul_one, A.smul_one, hpow_add, hpow_add, hpow_add, hpow_add, hpow_add,
      A.smul_add, A.smul_add, A.smul_add, A.smul_add, A.smul_add, A.smul_add, A.odd_add_assoc]
    have h1 : A.smul (A.even.mul (cringPow A.even f p.2) (A.even.mul (cringPow A.even f q.2) (cringPow A.even f r.2)))
        (A.smul (cringPow A.even f r.2) (A.smul (cringPow A.even f q.2) p.1)) =
      A.smul (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q.2)) (cringPow A.even f r.2))
        (A.smul (A.even.mul (cringPow A.even f q.2) (cringPow A.even f r.2)) p.1) := by
      rw [← A.smul_mul, ← A.smul_mul, ← A.smul_mul]; congr 1
      rw [A.even.mul_assoc (A.even.mul _ _), A.even.mul_comm (cringPow A.even f r.2) (cringPow A.even f q.2),
        ← A.even.mul_assoc (cringPow A.even f p.2) (cringPow A.even f q.2) (cringPow A.even f r.2)]
    have h2 : A.smul (A.even.mul (cringPow A.even f p.2) (A.even.mul (cringPow A.even f q.2) (cringPow A.even f r.2)))
        (A.smul (cringPow A.even f r.2) (A.smul (cringPow A.even f p.2) q.1)) =
      A.smul (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q.2)) (cringPow A.even f r.2))
        (A.smul (cringPow A.even f p.2) (A.smul (cringPow A.even f r.2) q.1)) := by
      rw [← A.smul_mul, ← A.smul_mul, ← A.smul_mul, ← A.smul_mul]; congr 1
      rw [A.even.mul_assoc (A.even.mul _ _), A.even.mul_comm (cringPow A.even f r.2) (cringPow A.even f p.2),
        ← A.even.mul_assoc (A.even.mul _ _), ← A.even.mul_assoc (cringPow A.even f p.2) (cringPow A.even f q.2) (cringPow A.even f r.2)]
    have h3 : A.smul (A.even.mul (cringPow A.even f p.2) (A.even.mul (cringPow A.even f q.2) (cringPow A.even f r.2)))
        (A.smul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q.2)) r.1) =
      A.smul (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q.2)) (cringPow A.even f r.2))
        (A.smul (cringPow A.even f p.2) (A.smul (cringPow A.even f q.2) r.1)) := by
      rw [← A.smul_mul, ← A.smul_mul, ← A.smul_mul]; congr 1
      rw [← A.even.mul_assoc (cringPow A.even f p.2) (cringPow A.even f q.2) (cringPow A.even f r.2),
        A.even.mul_assoc (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q.2)) (cringPow A.even f r.2))]
    rw [h1, h2, h3]⟩
  odd_zero_add x := Quot.inductionOn x fun p => Quot.sound ⟨0, by
    have hsmul_oddZero : ∀ a, A.smul a A.oddZero = A.oddZero := by
      intro a; have h1 := A.smul_add a A.oddZero A.oddZero; rw [A.odd_zero_add] at h1
      have h2 := congrArg (A.oddAdd (A.oddNeg (A.smul a A.oddZero))) h1
      rw [A.odd_neg_add, ← A.odd_add_assoc, A.odd_neg_add, A.odd_zero_add] at h2; exact h2.symm
    dsimp only [cringPow]
    rw [A.smul_one, A.smul_one, A.smul_one, hsmul_oddZero, A.odd_zero_add, Nat.zero_add]⟩
  odd_add_comm x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.sound ⟨0, by
    dsimp only [cringPow]
    rw [A.smul_one, A.smul_one, Nat.add_comm p.2 q.2, A.odd_add_comm]⟩
  odd_neg_add x := Quot.inductionOn x fun p => Quot.sound ⟨0, by
    have hsmul_oddZero : ∀ a, A.smul a A.oddZero = A.oddZero := by
      intro a; have h1 := A.smul_add a A.oddZero A.oddZero; rw [A.odd_zero_add] at h1
      have h2 := congrArg (A.oddAdd (A.oddNeg (A.smul a A.oddZero))) h1
      rw [A.odd_neg_add, ← A.odd_add_assoc, A.odd_neg_add, A.odd_zero_add] at h2; exact h2.symm
    have hsmul_oddNeg : ∀ a x, A.smul a (A.oddNeg x) = A.oddNeg (A.smul a x) := by
      intro a x
      have h1 : A.oddAdd (A.smul a (A.oddNeg x)) (A.smul a x) = A.oddZero := by
        rw [← A.smul_add, A.odd_neg_add, hsmul_oddZero]
      have h2 := congrArg (fun t => A.oddAdd t (A.oddNeg (A.smul a x))) h1
      rw [A.odd_add_assoc, A.odd_add_comm (A.smul a x), A.odd_neg_add,
        A.odd_add_comm _ A.oddZero, A.odd_zero_add, A.odd_zero_add] at h2
      exact h2
    dsimp only [cringPow]
    rw [A.smul_one, A.smul_one, A.smul_one, hsmul_oddNeg, A.odd_neg_add, hsmul_oddZero]⟩
  smul := quotLift2
    (fun p q => Quot.mk (locOddRel A f) (A.smul p.1 q.1, p.2 + q.2))
    (fun p q₁ q₂ ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hpow_add : ∀ m n, cringPow A.even f (m + n) = A.even.mul (cringPow A.even f m) (cringPow A.even f n) := by
        intro m n; induction n with
        | zero => show cringPow A.even f m = A.even.mul (cringPow A.even f m) A.even.one; rw [A.even.mul_comm, A.even.one_mul]
        | succ n ih => show A.even.mul (cringPow A.even f (m + n)) f = A.even.mul (cringPow A.even f m) (A.even.mul (cringPow A.even f n) f); rw [ih, A.even.mul_assoc]
      dsimp only
      rw [hpow_add, hpow_add]
      have hm : ∀ (a b c : A.even.Carrier) (w : A.Odd),
          A.smul (cringPow A.even f k) (A.smul (A.even.mul a b) (A.smul c w)) =
          A.smul (A.even.mul a c) (A.smul (cringPow A.even f k) (A.smul b w)) := by
        intro a b c w
        rw [← A.smul_mul, ← A.smul_mul, ← A.smul_mul, ← A.smul_mul]
        congr 1
        rw [A.even.mul_assoc (cringPow A.even f k), A.even.mul_comm (cringPow A.even f k),
          A.even.mul_assoc (A.even.mul a b), A.even.mul_assoc a b,
          A.even.mul_comm b (A.even.mul c (cringPow A.even f k)),
          ← A.even.mul_assoc a (A.even.mul c (cringPow A.even f k)) b,
          ← A.even.mul_assoc a c (cringPow A.even f k), A.even.mul_assoc (A.even.mul a c)]
      rw [hm, hm, hk]⟩)
    (fun p₁ p₂ q ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hpow_add : ∀ m n, cringPow A.even f (m + n) = A.even.mul (cringPow A.even f m) (cringPow A.even f n) := by
        intro m n; induction n with
        | zero => show cringPow A.even f m = A.even.mul (cringPow A.even f m) A.even.one; rw [A.even.mul_comm, A.even.one_mul]
        | succ n ih => show A.even.mul (cringPow A.even f (m + n)) f = A.even.mul (cringPow A.even f m) (A.even.mul (cringPow A.even f n) f); rw [ih, A.even.mul_assoc]
      dsimp only
      rw [hpow_add, hpow_add]
      have hm : ∀ (a b c : A.even.Carrier) (w : A.Odd),
          A.smul (cringPow A.even f k) (A.smul (A.even.mul a b) (A.smul c w)) =
          A.smul (A.even.mul (cringPow A.even f k) (A.even.mul a c)) (A.smul b w) := by
        intro a b c w
        rw [← A.smul_mul, ← A.smul_mul, ← A.smul_mul]
        congr 1
        rw [A.even.mul_assoc (cringPow A.even f k), A.even.mul_assoc (cringPow A.even f k),
          A.even.mul_assoc a b c, A.even.mul_comm b c, ← A.even.mul_assoc a c b]
      rw [hm, hm, hk]⟩)
  smul_one x := Quot.inductionOn x fun p => Quot.sound ⟨0, by
    dsimp only [cringPow]
    rw [A.smul_one, A.smul_one, A.smul_one, Nat.zero_add]⟩
  smul_mul x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r => Quot.sound ⟨0, by
    dsimp only [cringPow]
    rw [A.smul_one, A.smul_one, Nat.add_assoc, A.smul_mul]⟩
  smul_add x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r => Quot.sound ⟨0, by
    have hpow_add : ∀ m n, cringPow A.even f (m + n) = A.even.mul (cringPow A.even f m) (cringPow A.even f n) := by
      intro m n; induction n with
      | zero => show cringPow A.even f m = A.even.mul (cringPow A.even f m) A.even.one; rw [A.even.mul_comm, A.even.one_mul]
      | succ n ih => show A.even.mul (cringPow A.even f (m + n)) f = A.even.mul (cringPow A.even f m) (A.even.mul (cringPow A.even f n) f); rw [ih, A.even.mul_assoc]
    dsimp only [cringPow]
    rw [A.smul_one, A.smul_one, hpow_add, hpow_add, hpow_add, hpow_add, hpow_add,
      A.smul_add, A.smul_add, A.smul_add]
    have h1 : A.smul (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q.2))
          (A.even.mul (cringPow A.even f p.2) (cringPow A.even f r.2)))
        (A.smul p.1 (A.smul (cringPow A.even f r.2) q.1)) =
      A.smul (A.even.mul (cringPow A.even f p.2) (A.even.mul (cringPow A.even f q.2) (cringPow A.even f r.2)))
        (A.smul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f r.2)) (A.smul p.1 q.1)) := by
      rw [← A.smul_mul, ← A.smul_mul, ← A.smul_mul, ← A.smul_mul]
      congr 1
      have ha : ∀ (a b c d : A.even.Carrier),
          A.even.mul (A.even.mul (A.even.mul a b) (A.even.mul a c)) (A.even.mul d c) =
          A.even.mul (A.even.mul a (A.even.mul b c)) (A.even.mul (A.even.mul a c) d) := by
        intro a b c d
        rw [A.even.mul_assoc (A.even.mul a b) (A.even.mul a c),
          A.even.mul_comm d c, ← A.even.mul_assoc (A.even.mul a c) c d,
          A.even.mul_comm (A.even.mul a c) c, A.even.mul_assoc c (A.even.mul a c) d,
          ← A.even.mul_assoc (A.even.mul a b) c, A.even.mul_assoc a b c]
      exact (A.even.mul_assoc _ _ _).trans ((ha _ _ _ _).trans (A.even.mul_assoc _ _ _).symm)
    have h2 : A.smul (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q.2))
          (A.even.mul (cringPow A.even f p.2) (cringPow A.even f r.2)))
        (A.smul p.1 (A.smul (cringPow A.even f q.2) r.1)) =
      A.smul (A.even.mul (cringPow A.even f p.2) (A.even.mul (cringPow A.even f q.2) (cringPow A.even f r.2)))
        (A.smul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q.2)) (A.smul p.1 r.1)) := by
      rw [← A.smul_mul, ← A.smul_mul, ← A.smul_mul, ← A.smul_mul]
      congr 1
      have ha : ∀ (a b c d : A.even.Carrier),
          A.even.mul (A.even.mul (A.even.mul a b) (A.even.mul a c)) (A.even.mul d b) =
          A.even.mul (A.even.mul a (A.even.mul b c)) (A.even.mul (A.even.mul a b) d) := by
        intro a b c d
        rw [A.even.mul_comm (A.even.mul a b) (A.even.mul a c),
          A.even.mul_assoc (A.even.mul a c) (A.even.mul a b),
          A.even.mul_comm d b, ← A.even.mul_assoc (A.even.mul a b) b d,
          A.even.mul_comm (A.even.mul a b) b, A.even.mul_assoc b (A.even.mul a b) d,
          ← A.even.mul_assoc (A.even.mul a c) b, A.even.mul_assoc a c b, A.even.mul_comm c b]
      exact (A.even.mul_assoc _ _ _).trans ((ha _ _ _ _).trans (A.even.mul_assoc _ _ _).symm)
    rw [h1, h2]⟩
  add_smul x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r => Quot.sound ⟨0, by
    have hpow_add : ∀ m n, cringPow A.even f (m + n) = A.even.mul (cringPow A.even f m) (cringPow A.even f n) := by
      intro m n; induction n with
      | zero => show cringPow A.even f m = A.even.mul (cringPow A.even f m) A.even.one; rw [A.even.mul_comm, A.even.one_mul]
      | succ n ih => show A.even.mul (cringPow A.even f (m + n)) f = A.even.mul (cringPow A.even f m) (A.even.mul (cringPow A.even f n) f); rw [ih, A.even.mul_assoc]
    dsimp only [cringPow]
    rw [A.smul_one, A.smul_one, hpow_add, hpow_add, hpow_add, hpow_add, hpow_add,
      A.add_smul, A.smul_add, A.smul_add]
    have h1 : A.smul (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f r.2))
          (A.even.mul (cringPow A.even f q.2) (cringPow A.even f r.2)))
        (A.smul (A.even.mul (cringPow A.even f q.2) p.1) r.1) =
      A.smul (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q.2)) (cringPow A.even f r.2))
        (A.smul (A.even.mul (cringPow A.even f q.2) (cringPow A.even f r.2)) (A.smul p.1 r.1)) := by
      rw [← A.smul_mul, ← A.smul_mul, ← A.smul_mul]
      congr 1
      have ha : ∀ (a b c d : A.even.Carrier),
          A.even.mul (A.even.mul (A.even.mul a c) (A.even.mul b c)) (A.even.mul b d) =
          A.even.mul (A.even.mul (A.even.mul a b) c) (A.even.mul (A.even.mul b c) d) := by
        intro a b c d
        rw [A.even.mul_assoc (A.even.mul a c) (A.even.mul b c),
          A.even.mul_comm (A.even.mul b c) (A.even.mul b d),
          ← A.even.mul_assoc (A.even.mul a c) (A.even.mul b d),
          ← A.even.mul_assoc (A.even.mul a c) b d,
          A.even.mul_assoc a c b, A.even.mul_comm c b, ← A.even.mul_assoc a b c,
          A.even.mul_assoc (A.even.mul (A.even.mul a b) c) d,
          A.even.mul_comm d (A.even.mul b c)]
      exact (ha _ _ _ _).trans (A.even.mul_assoc _ _ _).symm
    have h2 : A.smul (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f r.2))
          (A.even.mul (cringPow A.even f q.2) (cringPow A.even f r.2)))
        (A.smul (A.even.mul (cringPow A.even f p.2) q.1) r.1) =
      A.smul (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q.2)) (cringPow A.even f r.2))
        (A.smul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f r.2)) (A.smul q.1 r.1)) := by
      rw [← A.smul_mul, ← A.smul_mul, ← A.smul_mul]
      congr 1
      have ha : ∀ (a b c d : A.even.Carrier),
          A.even.mul (A.even.mul (A.even.mul a c) (A.even.mul b c)) (A.even.mul a d) =
          A.even.mul (A.even.mul (A.even.mul a b) c) (A.even.mul (A.even.mul a c) d) := by
        intro a b c d
        rw [A.even.mul_comm (A.even.mul a c) (A.even.mul b c),
          A.even.mul_assoc (A.even.mul b c) (A.even.mul a c),
          A.even.mul_comm (A.even.mul a c) (A.even.mul a d),
          ← A.even.mul_assoc (A.even.mul b c) (A.even.mul a d),
          ← A.even.mul_assoc (A.even.mul b c) a d,
          A.even.mul_assoc b c a, A.even.mul_comm c a, ← A.even.mul_assoc b a c,
          A.even.mul_comm b a,
          A.even.mul_assoc (A.even.mul (A.even.mul a b) c) d,
          A.even.mul_comm d (A.even.mul a c)]
      exact (ha _ _ _ _).trans (A.even.mul_assoc _ _ _).symm
    rw [h1, h2]⟩
  mulOO := quotLift2
    (fun p q => Quot.mk (locRel A.even f) (A.mulOO p.1 q.1, p.2 + q.2))
    (fun p q₁ q₂ ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hpow_add : ∀ m n, cringPow A.even f (m + n) = A.even.mul (cringPow A.even f m) (cringPow A.even f n) := by
        intro m n; induction n with
        | zero => show cringPow A.even f m = A.even.mul (cringPow A.even f m) A.even.one; rw [A.even.mul_comm, A.even.one_mul]
        | succ n ih => show A.even.mul (cringPow A.even f (m + n)) f = A.even.mul (cringPow A.even f m) (A.even.mul (cringPow A.even f n) f); rw [ih, A.even.mul_assoc]
      have hmul_zero : ∀ a : A.even.Carrier, A.even.mul a A.even.zero = A.even.zero := by
        intro a; have h1 := A.even.mul_add a A.even.zero A.even.zero; rw [A.even.zero_add] at h1
        have h2 := congrArg (A.even.add (A.even.neg (A.even.mul a A.even.zero))) h1
        rw [A.even.neg_add, ← A.even.add_assoc, A.even.neg_add, A.even.zero_add] at h2; exact h2.symm
      have hmul_neg : ∀ a b : A.even.Carrier, A.even.mul a (A.even.neg b) = A.even.neg (A.even.mul a b) := by
        intro a b
        have h1 : A.even.add (A.even.mul a (A.even.neg b)) (A.even.mul a b) = A.even.zero := by rw [← A.even.mul_add, A.even.neg_add, hmul_zero]
        have h2 := congrArg (fun t => A.even.add t (A.even.neg (A.even.mul a b))) h1
        rw [A.even.add_assoc, A.even.add_comm (A.even.mul a b), A.even.neg_add, A.even.add_comm _ A.even.zero, A.even.zero_add, A.even.zero_add] at h2
        exact h2
      dsimp only
      rw [hpow_add, hpow_add]
      have hmr : ∀ (a : A.even.Carrier) (u v : A.Odd), A.mulOO u (A.smul a v) = A.even.mul a (A.mulOO u v) := by
        intro a u v
        rw [A.mulOO_antisymm u (A.smul a v), A.mulOO_smul_left, A.mulOO_antisymm u v, hmul_neg]
      have hm : ∀ (a b : A.even.Carrier) (u v : A.Odd),
          A.even.mul (cringPow A.even f k) (A.even.mul (A.even.mul a b) (A.mulOO u v)) =
          A.even.mul a (A.mulOO u (A.smul (cringPow A.even f k) (A.smul b v))) := by
        intro a b u v
        rw [hmr, hmr, ← A.even.mul_assoc (cringPow A.even f k), ← A.even.mul_assoc (cringPow A.even f k) a b,
          A.even.mul_comm (cringPow A.even f k) a, A.even.mul_assoc a (cringPow A.even f k) b,
          A.even.mul_assoc a, A.even.mul_assoc (cringPow A.even f k)]
      rw [hm, hm, hk]⟩)
    (fun p₁ p₂ q ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hpow_add : ∀ m n, cringPow A.even f (m + n) = A.even.mul (cringPow A.even f m) (cringPow A.even f n) := by
        intro m n; induction n with
        | zero => show cringPow A.even f m = A.even.mul (cringPow A.even f m) A.even.one; rw [A.even.mul_comm, A.even.one_mul]
        | succ n ih => show A.even.mul (cringPow A.even f (m + n)) f = A.even.mul (cringPow A.even f m) (A.even.mul (cringPow A.even f n) f); rw [ih, A.even.mul_assoc]
      dsimp only
      rw [hpow_add, hpow_add]
      have hm : ∀ (a b : A.even.Carrier) (u v : A.Odd),
          A.even.mul (cringPow A.even f k) (A.even.mul (A.even.mul a b) (A.mulOO u v)) =
          A.even.mul b (A.mulOO (A.smul (cringPow A.even f k) (A.smul a u)) v) := by
        intro a b u v
        rw [A.mulOO_smul_left, A.mulOO_smul_left, A.even.mul_comm a b,
          ← A.even.mul_assoc (cringPow A.even f k), ← A.even.mul_assoc (cringPow A.even f k) b a, A.even.mul_comm (cringPow A.even f k) b,
          A.even.mul_assoc b (cringPow A.even f k) a, A.even.mul_assoc b,
          A.even.mul_assoc (cringPow A.even f k)]
      rw [hm, hm, hk]⟩)
  mulOO_self x := Quot.inductionOn x fun p => Quot.sound ⟨0, by
    have hmul_zero : ∀ a : A.even.Carrier, A.even.mul a A.even.zero = A.even.zero := by
      intro a; have h1 := A.even.mul_add a A.even.zero A.even.zero; rw [A.even.zero_add] at h1
      have h2 := congrArg (A.even.add (A.even.neg (A.even.mul a A.even.zero))) h1
      rw [A.even.neg_add, ← A.even.add_assoc, A.even.neg_add, A.even.zero_add] at h2; exact h2.symm
    dsimp only [cringPow]
    rw [A.even.one_mul, A.even.one_mul, A.even.one_mul, A.mulOO_self, hmul_zero]⟩
  mulOO_antisymm x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.sound ⟨0, by
    dsimp only [cringPow]
    rw [A.even.one_mul, A.even.one_mul, Nat.add_comm p.2 q.2, A.mulOO_antisymm]⟩
  mulOO_add_left x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r => Quot.sound ⟨0, by
    have hpow_add : ∀ m n, cringPow A.even f (m + n) = A.even.mul (cringPow A.even f m) (cringPow A.even f n) := by
      intro m n; induction n with
      | zero => show cringPow A.even f m = A.even.mul (cringPow A.even f m) A.even.one; rw [A.even.mul_comm, A.even.one_mul]
      | succ n ih => show A.even.mul (cringPow A.even f (m + n)) f = A.even.mul (cringPow A.even f m) (A.even.mul (cringPow A.even f n) f); rw [ih, A.even.mul_assoc]
    dsimp only [cringPow]
    rw [A.even.one_mul, A.even.one_mul, hpow_add, hpow_add, hpow_add, hpow_add, hpow_add,
      A.mulOO_add_left, A.mulOO_smul_left, A.mulOO_smul_left, A.even.mul_add, A.even.mul_add]
    have h1 : A.even.mul (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f r.2))
          (A.even.mul (cringPow A.even f q.2) (cringPow A.even f r.2)))
        (A.even.mul (cringPow A.even f q.2) (A.mulOO p.1 r.1)) =
      A.even.mul (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q.2)) (cringPow A.even f r.2))
        (A.even.mul (A.even.mul (cringPow A.even f q.2) (cringPow A.even f r.2)) (A.mulOO p.1 r.1)) := by
      have ha : ∀ (a b c d : A.even.Carrier),
          A.even.mul (A.even.mul (A.even.mul a c) (A.even.mul b c)) (A.even.mul b d) =
          A.even.mul (A.even.mul (A.even.mul a b) c) (A.even.mul (A.even.mul b c) d) := by
        intro a b c d
        rw [A.even.mul_assoc (A.even.mul a c) (A.even.mul b c),
          A.even.mul_comm (A.even.mul b c) (A.even.mul b d),
          ← A.even.mul_assoc (A.even.mul a c) (A.even.mul b d),
          ← A.even.mul_assoc (A.even.mul a c) b d,
          A.even.mul_assoc a c b, A.even.mul_comm c b, ← A.even.mul_assoc a b c,
          A.even.mul_assoc (A.even.mul (A.even.mul a b) c) d,
          A.even.mul_comm d (A.even.mul b c)]
      exact ha _ _ _ _
    have h2 : A.even.mul (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f r.2))
          (A.even.mul (cringPow A.even f q.2) (cringPow A.even f r.2)))
        (A.even.mul (cringPow A.even f p.2) (A.mulOO q.1 r.1)) =
      A.even.mul (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f q.2)) (cringPow A.even f r.2))
        (A.even.mul (A.even.mul (cringPow A.even f p.2) (cringPow A.even f r.2)) (A.mulOO q.1 r.1)) := by
      have ha : ∀ (a b c d : A.even.Carrier),
          A.even.mul (A.even.mul (A.even.mul a c) (A.even.mul b c)) (A.even.mul a d) =
          A.even.mul (A.even.mul (A.even.mul a b) c) (A.even.mul (A.even.mul a c) d) := by
        intro a b c d
        rw [A.even.mul_comm (A.even.mul a c) (A.even.mul b c),
          A.even.mul_assoc (A.even.mul b c) (A.even.mul a c),
          A.even.mul_comm (A.even.mul a c) (A.even.mul a d),
          ← A.even.mul_assoc (A.even.mul b c) (A.even.mul a d),
          ← A.even.mul_assoc (A.even.mul b c) a d,
          A.even.mul_assoc b c a, A.even.mul_comm c a, ← A.even.mul_assoc b a c,
          A.even.mul_comm b a,
          A.even.mul_assoc (A.even.mul (A.even.mul a b) c) d,
          A.even.mul_comm d (A.even.mul a c)]
      exact ha _ _ _ _
    rw [h1, h2]⟩
  mulOO_smul_left x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r => Quot.sound ⟨0, by
    dsimp only [cringPow]
    rw [A.even.one_mul, A.even.one_mul, Nat.add_assoc, A.mulOO_smul_left]⟩
  mulOO_assoc x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r => Quot.sound ⟨0, by
    dsimp only [cringPow]
    have hnat : p.2 + q.2 + r.2 = q.2 + r.2 + p.2 := by omega
    rw [A.smul_one, A.smul_one, hnat, A.mulOO_assoc]⟩

/-- Canonical localization map `A → A_f` of superrings. -/
def locSuperRingHom (A : SuperCRing) (f : A.even.Carrier) : SuperCRingHom A (locSuperRing A f) where
  evenHom := locRingHom A.even f
  oddFun x := Quot.mk (locOddRel A f) (x, 0)
  map_oddAdd x y := Quot.sound ⟨0, by dsimp only [cringPow]; rw [A.smul_one, A.smul_one, A.smul_one, A.smul_one, A.smul_one, A.smul_one]⟩
  map_smul _ _ := rfl
  map_mulOO _ _ := rfl

/-- Canonical map `A_f → A_{f·g}` of localized superrings. -/
def locSuperRingMulHom (A : SuperCRing) (f g : A.even.Carrier) :
    SuperCRingHom (locSuperRing A f) (locSuperRing A (A.even.mul f g)) where
  evenHom := locRingMulHom A.even f g
  oddFun := Quot.lift
    (fun p => Quot.mk (locOddRel A (A.even.mul f g)) (A.smul (cringPow A.even g p.2) p.1, p.2))
    (fun p q ⟨k, hk⟩ => Quot.sound ⟨k, by
      have hpow : ∀ n, cringPow A.even (A.even.mul f g) n = A.even.mul (cringPow A.even f n) (cringPow A.even g n) := by
        intro n; induction n with
        | zero => exact (A.even.one_mul A.even.one).symm
        | succ n ih =>
          show A.even.mul (cringPow A.even (A.even.mul f g) n) (A.even.mul f g) =
            A.even.mul (A.even.mul (cringPow A.even f n) f) (A.even.mul (cringPow A.even g n) g)
          rw [ih, A.even.mul_assoc (cringPow A.even f n), ← A.even.mul_assoc (cringPow A.even g n) f g,
            A.even.mul_comm (cringPow A.even g n) f, A.even.mul_assoc f (cringPow A.even g n) g,
            ← A.even.mul_assoc (cringPow A.even f n) f]
      dsimp only
      rw [hpow k, hpow q.2, hpow p.2]
      have hm : ∀ (a1 a2 b1 b2 c2 : A.even.Carrier) (x : A.Odd),
          A.smul (A.even.mul a1 a2) (A.smul (A.even.mul b1 b2) (A.smul c2 x)) =
          A.smul (A.even.mul a2 (A.even.mul b2 c2)) (A.smul a1 (A.smul b1 x)) := by
        intro a1 a2 b1 b2 c2 x
        rw [← A.smul_mul, ← A.smul_mul, ← A.smul_mul, ← A.smul_mul]
        congr 1
        rw [A.even.mul_assoc (A.even.mul a1 a2), A.even.mul_assoc b1 b2 c2,
          A.even.mul_comm b1 (A.even.mul b2 c2), ← A.even.mul_assoc (A.even.mul a1 a2),
          A.even.mul_assoc a1 a2 (A.even.mul b2 c2), A.even.mul_comm a1 (A.even.mul a2 (A.even.mul b2 c2)),
          A.even.mul_assoc (A.even.mul a2 (A.even.mul b2 c2))]
      rw [hm, hm, A.even.mul_comm (cringPow A.even g p.2) (cringPow A.even g q.2), hk]⟩)
  map_oddAdd x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.sound ⟨0, by
    have hpow : ∀ n, cringPow A.even (A.even.mul f g) n = A.even.mul (cringPow A.even f n) (cringPow A.even g n) := by
      intro n; induction n with
      | zero => exact (A.even.one_mul A.even.one).symm
      | succ n ih =>
        show A.even.mul (cringPow A.even (A.even.mul f g) n) (A.even.mul f g) =
          A.even.mul (A.even.mul (cringPow A.even f n) f) (A.even.mul (cringPow A.even g n) g)
        rw [ih, A.even.mul_assoc (cringPow A.even f n), ← A.even.mul_assoc (cringPow A.even g n) f g,
          A.even.mul_comm (cringPow A.even g n) f, A.even.mul_assoc f (cringPow A.even g n) g,
          ← A.even.mul_assoc (cringPow A.even f n) f]
    have hpow_add : ∀ m n, cringPow A.even g (m + n) = A.even.mul (cringPow A.even g m) (cringPow A.even g n) := by
      intro m n; induction n with
      | zero => show cringPow A.even g m = A.even.mul (cringPow A.even g m) A.even.one; rw [A.even.mul_comm, A.even.one_mul]
      | succ n ih => show A.even.mul (cringPow A.even g (m + n)) g = A.even.mul (cringPow A.even g m) (A.even.mul (cringPow A.even g n) g); rw [ih, A.even.mul_assoc]
    dsimp only [cringPow]
    rw [A.smul_one, A.smul_one, hpow_add p.2 q.2, hpow q.2, hpow p.2, A.smul_add]
    have h1 : A.smul (A.even.mul (cringPow A.even g p.2) (cringPow A.even g q.2)) (A.smul (cringPow A.even f q.2) p.1) =
        A.smul (A.even.mul (cringPow A.even f q.2) (cringPow A.even g q.2)) (A.smul (cringPow A.even g p.2) p.1) := by
      rw [← A.smul_mul, ← A.smul_mul]
      congr 1
      rw [A.even.mul_comm (cringPow A.even g p.2) (cringPow A.even g q.2),
        A.even.mul_assoc (cringPow A.even g q.2), A.even.mul_comm (cringPow A.even g p.2) (cringPow A.even f q.2),
        ← A.even.mul_assoc (cringPow A.even g q.2), A.even.mul_comm (cringPow A.even g q.2) (cringPow A.even f q.2)]
    have h2 : A.smul (A.even.mul (cringPow A.even g p.2) (cringPow A.even g q.2)) (A.smul (cringPow A.even f p.2) q.1) =
        A.smul (A.even.mul (cringPow A.even f p.2) (cringPow A.even g p.2)) (A.smul (cringPow A.even g q.2) q.1) := by
      rw [← A.smul_mul, ← A.smul_mul]
      congr 1
      rw [A.even.mul_assoc (cringPow A.even g p.2), A.even.mul_comm (cringPow A.even g q.2) (cringPow A.even f p.2),
        ← A.even.mul_assoc (cringPow A.even g p.2), A.even.mul_comm (cringPow A.even g p.2) (cringPow A.even f p.2)]
    rw [h1, h2]⟩
  map_smul x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.sound ⟨0, by
    have hpow_add : ∀ m n, cringPow A.even g (m + n) = A.even.mul (cringPow A.even g m) (cringPow A.even g n) := by
      intro m n; induction n with
      | zero => show cringPow A.even g m = A.even.mul (cringPow A.even g m) A.even.one; rw [A.even.mul_comm, A.even.one_mul]
      | succ n ih => show A.even.mul (cringPow A.even g (m + n)) g = A.even.mul (cringPow A.even g m) (A.even.mul (cringPow A.even g n) g); rw [ih, A.even.mul_assoc]
    dsimp only [cringPow]
    rw [A.smul_one, A.smul_one, hpow_add p.2 q.2, ← A.smul_mul, ← A.smul_mul, ← A.smul_mul, ← A.smul_mul]
    congr 1
    rw [A.even.mul_assoc (cringPow A.even (A.even.mul f g) (p.2 + q.2)),
      A.even.mul_assoc (cringPow A.even (A.even.mul f g) (p.2 + q.2)),
      A.even.mul_assoc (cringPow A.even g p.2),
      A.even.mul_comm (cringPow A.even g q.2) p.1,
      ← A.even.mul_assoc (cringPow A.even g p.2)]⟩
  map_mulOO x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.sound ⟨0, by
    have hpow_add : ∀ m n, cringPow A.even g (m + n) = A.even.mul (cringPow A.even g m) (cringPow A.even g n) := by
      intro m n; induction n with
      | zero => show cringPow A.even g m = A.even.mul (cringPow A.even g m) A.even.one; rw [A.even.mul_comm, A.even.one_mul]
      | succ n ih => show A.even.mul (cringPow A.even g (m + n)) g = A.even.mul (cringPow A.even g m) (A.even.mul (cringPow A.even g n) g); rw [ih, A.even.mul_assoc]
    have hmul_zero : ∀ a : A.even.Carrier, A.even.mul a A.even.zero = A.even.zero := by
      intro a; have h1 := A.even.mul_add a A.even.zero A.even.zero; rw [A.even.zero_add] at h1
      have h2 := congrArg (A.even.add (A.even.neg (A.even.mul a A.even.zero))) h1
      rw [A.even.neg_add, ← A.even.add_assoc, A.even.neg_add, A.even.zero_add] at h2; exact h2.symm
    have hmul_neg : ∀ a b : A.even.Carrier, A.even.mul a (A.even.neg b) = A.even.neg (A.even.mul a b) := by
      intro a b
      have h1 : A.even.add (A.even.mul a (A.even.neg b)) (A.even.mul a b) = A.even.zero := by rw [← A.even.mul_add, A.even.neg_add, hmul_zero]
      have h2 := congrArg (fun t => A.even.add t (A.even.neg (A.even.mul a b))) h1
      rw [A.even.add_assoc, A.even.add_comm (A.even.mul a b), A.even.neg_add, A.even.add_comm _ A.even.zero, A.even.zero_add, A.even.zero_add] at h2
      exact h2
    have hmr : ∀ (a : A.even.Carrier) (u v : A.Odd), A.mulOO u (A.smul a v) = A.even.mul a (A.mulOO u v) := by
      intro a u v
      rw [A.mulOO_antisymm u (A.smul a v), A.mulOO_smul_left, A.mulOO_antisymm u v, hmul_neg]
    dsimp only [cringPow]
    rw [A.even.one_mul, A.even.one_mul, hpow_add p.2 q.2, A.mulOO_smul_left, hmr, A.even.mul_assoc]⟩

/-- Canonical commutativity isomorphism `A_{g·f} → A_{f·g}`. -/
def locSuperRingCommHom (A : SuperCRing) (f g : A.even.Carrier) :
    SuperCRingHom (locSuperRing A (A.even.mul g f)) (locSuperRing A (A.even.mul f g)) where
  evenHom := locRingCommHom A.even f g
  oddFun := Quot.lift (fun p => Quot.mk (locOddRel A (A.even.mul f g)) p)
    (fun _ _ ⟨k, hk⟩ => Quot.sound ⟨k, by rw [A.even.mul_comm f g]; exact hk⟩)
  map_oddAdd x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => Quot.sound ⟨0, by rw [A.even.mul_comm f g]⟩
  map_smul x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
  map_mulOO x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => by dsimp only [locRingCommHom, locSuperRing, quotLift2]

/-- Finite sum over `Fin n` in a commutative ring. -/
def cringFinSum (B : CRing) : {n : Nat} → (Fin n → B.Carrier) → B.Carrier
  | 0, _ => B.zero
  | _ + 1, f => B.add (cringFinSum B (fun i => f i.castSucc)) (f (Fin.last _))

/-- A Zariski cover of a commutative ring `B`: finitely many elements generating the unit ideal. -/
structure ZarCover (B : CRing) where
  n : Nat
  elems : Fin n → B.Carrier
  coeffs : Fin n → B.Carrier
  gen_one : cringFinSum B (fun i => B.mul (coeffs i) (elems i)) = B.one

/-- `G : AffPSh` is a Zariski sheaf if it satisfies descent along all finite Zariski covers. -/
def IsZarSheaf (G : AffPSh) : Prop :=
  ∀ (B : CRing) (cov : ZarCover B),
    (∀ x y : G.obj B,
      (∀ i : Fin cov.n, G.map (locRingHom B (cov.elems i)) x = G.map (locRingHom B (cov.elems i)) y) →
      x = y) ∧
    (∀ (s : ∀ i : Fin cov.n, G.obj (locRing B (cov.elems i))),
      (∀ i j : Fin cov.n,
        G.map (locRingMulHom B (cov.elems i) (cov.elems j)) (s i) =
        G.map (locRingCommHom B (cov.elems i) (cov.elems j))
          (G.map (locRingMulHom B (cov.elems j) (cov.elems i)) (s j))) →
      ∃ x : G.obj B, ∀ i : Fin cov.n, G.map (locRingHom B (cov.elems i)) x = s i)

/-- `F : SAffPSh` is a Super-Zariski sheaf if it satisfies descent along all finite even Zariski covers. -/
def IsSZarSheaf (F : SAffPSh) : Prop :=
  ∀ (A : SuperCRing) (cov : ZarCover A.even),
    (∀ x y : F.obj A,
      (∀ i : Fin cov.n, F.map (locSuperRingHom A (cov.elems i)) x = F.map (locSuperRingHom A (cov.elems i)) y) →
      x = y) ∧
    (∀ (s : ∀ i : Fin cov.n, F.obj (locSuperRing A (cov.elems i))),
      (∀ i j : Fin cov.n,
        F.map (locSuperRingMulHom A (cov.elems i) (cov.elems j)) (s i) =
        F.map (locSuperRingCommHom A (cov.elems i) (cov.elems j))
          (F.map (locSuperRingMulHom A (cov.elems j) (cov.elems i)) (s j))) →
      ∃ x : F.obj A, ∀ i : Fin cov.n, F.map (locSuperRingHom A (cov.elems i)) x = s i)

/-- A Zariski-open subfunctor `U ↪ F` in `PSh(SAff)`. -/
def IsSZarOpenSub {U F : SAffPSh} (incl : SAffNat U F) : Prop :=
  (∀ A (x y : U.obj A), incl.app A x = incl.app A y → x = y) ∧
  ∀ (A : SuperCRing) (x : F.obj A),
    ∃ (I : A.even.Carrier → Prop),
      ∀ (B : SuperCRing) (φ : SuperCRingHom A B),
        (∃ u : U.obj B, incl.app B u = F.map φ x) ↔
        ∃ (n : Nat) (a : Fin n → A.even.Carrier) (c : Fin n → B.even.Carrier),
          (∀ i, I (a i)) ∧
          cringFinSum B.even (fun i => B.even.mul (c i) (φ.evenHom.toFun (a i))) = B.even.one

/-- `F : SAffPSh` is a superscheme if it is a Super-Zariski sheaf covered on all fields by
Zariski-open affine subfunctors `Spec(S_α) ↪ F`. -/
def IsSuperScheme (F : SAffPSh) : Prop :=
  IsSZarSheaf F ∧
  ∀ (k : CRing), IsFieldRing k → ∀ (x : F.obj (iOp k)),
    ∃ (S : SuperCRing) (incl : SAffNat (specSAff S) F),
      IsSZarOpenSub incl ∧ ∃ u : (specSAff S).obj (iOp k), incl.app (iOp k) u = x

/-- Polynomial ring `k[x]` represented as functions `Nat → k` with finite support. -/
structure PolyElem (k : CRing) where
  coeff : Nat → k.Carrier
  bound : Nat
  vanish : ∀ n, bound ≤ n → coeff n = k.zero

/-- Polynomial equivalence relation (pointwise equality of coefficients). -/
def polyRel (k : CRing) (p q : PolyElem k) : Prop :=
  ∀ n, p.coeff n = q.coeff n

/-- Cauchy product coefficient `∑_{i=0}^n p_i q_{n-i}`. -/
def polyMulCoeff (k : CRing) (p q : Nat → k.Carrier) (n : Nat) : k.Carrier :=
  cringFinSum k (fun i : Fin (n + 1) => k.mul (p i.1) (q (n - i.1)))

/-- Polynomial ring `k[x]` over a commutative ring `k`. -/
def polyRing (k : CRing) : CRing where
  Carrier := Quot (polyRel k)
  zero := Quot.mk (polyRel k) ⟨fun _ => k.zero, 0, fun _ _ => rfl⟩
  one := Quot.mk (polyRel k) ⟨fun n => match n with | 0 => k.one | _ + 1 => k.zero, 1, fun n hn => by
    cases n with | zero => omega | succ _ => rfl⟩
  add := quotLift2
    (fun p q => Quot.mk (polyRel k) ⟨fun n => k.add (p.coeff n) (q.coeff n), max p.bound q.bound, fun n hn => by
      rw [p.vanish n (Nat.le_trans (Nat.le_max_left _ _) hn),
        q.vanish n (Nat.le_trans (Nat.le_max_right _ _) hn), k.zero_add]⟩)
    (fun _ _ _ hq => Quot.sound fun n => by dsimp only; rw [hq n])
    (fun _ _ _ hp => Quot.sound fun n => by dsimp only; rw [hp n])
  neg := Quot.lift
    (fun p => Quot.mk (polyRel k) ⟨fun n => k.neg (p.coeff n), p.bound, fun n hn => by
      rw [p.vanish n hn]
      have h0 := k.neg_add k.zero
      rw [k.add_comm, k.zero_add] at h0
      exact h0⟩)
    (fun _ _ hp => Quot.sound fun n => by dsimp only; rw [hp n])
  mul := quotLift2
    (fun p q => Quot.mk (polyRel k) ⟨polyMulCoeff k p.coeff q.coeff, p.bound + q.bound, fun n hn => by
      have hmul_zero : ∀ a : k.Carrier, k.mul a k.zero = k.zero := by
        intro a; have h1 := k.mul_add a k.zero k.zero; rw [k.zero_add] at h1
        have h2 := congrArg (k.add (k.neg (k.mul a k.zero))) h1
        rw [k.neg_add, ← k.add_assoc, k.neg_add, k.zero_add] at h2; exact h2.symm
      have hsum_zero : ∀ {m : Nat} (f : Fin m → k.Carrier), (∀ i, f i = k.zero) → cringFinSum k f = k.zero := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m ih =>
          intro f hf
          show k.add (cringFinSum k (fun i => f i.castSucc)) (f (Fin.last m)) = k.zero
          rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m), k.zero_add]
      refine hsum_zero _ fun i => ?_
      cases Nat.decLe p.bound i.1 with
      | isTrue hi => rw [p.vanish i.1 hi, k.mul_comm, hmul_zero]
      | isFalse hi => rw [q.vanish (n - i.1) (by omega), hmul_zero]⟩)
    (fun _ _ _ hq => Quot.sound fun n => by
      dsimp only [polyMulCoeff]
      exact congrArg (cringFinSum k) (funext fun i => by rw [hq (n - i.1)]))
    (fun _ _ _ hp => Quot.sound fun n => by
      dsimp only [polyMulCoeff]
      exact congrArg (cringFinSum k) (funext fun i => by rw [hp i.1]))
  add_assoc x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r =>
    Quot.sound fun n => k.add_assoc (p.coeff n) (q.coeff n) (r.coeff n)
  zero_add x := Quot.inductionOn x fun p => Quot.sound fun n => k.zero_add (p.coeff n)
  add_comm x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q =>
    Quot.sound fun n => k.add_comm (p.coeff n) (q.coeff n)
  neg_add x := Quot.inductionOn x fun p => Quot.sound fun n => k.neg_add (p.coeff n)
  mul_assoc x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r =>
    Quot.sound fun n => by
      have hmul_zero : ∀ a : k.Carrier, k.mul a k.zero = k.zero := by
        intro a; have h1 := k.mul_add a k.zero k.zero; rw [k.zero_add] at h1
        have h2 := congrArg (k.add (k.neg (k.mul a k.zero))) h1
        rw [k.neg_add, ← k.add_assoc, k.neg_add, k.zero_add] at h2; exact h2.symm
      have hsum_congr : ∀ {m : Nat} (f g : Fin m → k.Carrier), (∀ i, f i = g i) →
          cringFinSum k f = cringFinSum k g := fun f g h => congrArg (cringFinSum k) (funext h)
      have hsum_add : ∀ {m : Nat} (f g : Fin m → k.Carrier),
          cringFinSum k (fun i => k.add (f i) (g i)) = k.add (cringFinSum k f) (cringFinSum k g) := by
        intro m; induction m with
        | zero => intro _ _; exact (k.zero_add k.zero).symm
        | succ m ih =>
          intro f g
          show k.add (cringFinSum k (fun i => k.add (f i.castSucc) (g i.castSucc))) (k.add (f (Fin.last m)) (g (Fin.last m))) =
            k.add (k.add (cringFinSum k (fun i => f i.castSucc)) (f (Fin.last m)))
              (k.add (cringFinSum k (fun i => g i.castSucc)) (g (Fin.last m)))
          rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc),
            k.add_assoc, k.add_assoc, ← k.add_assoc (cringFinSum k (fun i => g i.castSucc)),
            k.add_comm (cringFinSum k (fun i => g i.castSucc)) (f (Fin.last m)),
            k.add_assoc (f (Fin.last m))]
      have hsum_mul_left : ∀ {m : Nat} (c : k.Carrier) (f : Fin m → k.Carrier),
          k.mul c (cringFinSum k f) = cringFinSum k (fun i => k.mul c (f i)) := by
        intro m; induction m with
        | zero => intro c _; exact hmul_zero c
        | succ m ih =>
          intro c f
          show k.mul c (k.add (cringFinSum k (fun i => f i.castSucc)) (f (Fin.last m))) =
            k.add (cringFinSum k (fun i => k.mul c (f i.castSucc))) (k.mul c (f (Fin.last m)))
          rw [k.mul_add, ih c (fun i => f i.castSucc)]
      have htri_swap : ∀ (m : Nat) (f : Nat → Nat → k.Carrier),
          cringFinSum k (fun i : Fin (m + 1) => cringFinSum k (fun j : Fin (i.1 + 1) => f j.1 (i.1 - j.1))) =
          cringFinSum k (fun j : Fin (m + 1) => cringFinSum k (fun t : Fin (m - j.1 + 1) => f j.1 t.1)) := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro f
          show k.add (cringFinSum k (fun i : Fin (m + 1) => cringFinSum k (fun j : Fin (i.1 + 1) => f j.1 (i.1 - j.1))))
              (cringFinSum k (fun j : Fin (m + 2) => f j.1 (m + 1 - j.1))) =
            k.add (cringFinSum k (fun j : Fin (m + 1) => cringFinSum k (fun t : Fin (m + 1 - j.1 + 1) => f j.1 t.1)))
              (cringFinSum k (fun t : Fin (m + 1 - (m + 1) + 1) => f (m + 1) t.1))
          rw [ih f]
          have hsplit : cringFinSum k (fun j : Fin (m + 1) => cringFinSum k (fun t : Fin (m + 1 - j.1 + 1) => f j.1 t.1)) =
              k.add (cringFinSum k (fun j : Fin (m + 1) => cringFinSum k (fun t : Fin (m - j.1 + 1) => f j.1 t.1)))
                (cringFinSum k (fun j : Fin (m + 1) => f j.1 (m + 1 - j.1))) := by
            rw [← hsum_add]
            refine hsum_congr _ _ fun j => ?_
            have hstep : ∀ (d : Nat) (g : Nat → k.Carrier),
                cringFinSum k (fun t : Fin (d + 1 + 1) => g t.1) =
                k.add (cringFinSum k (fun t : Fin (d + 1) => g t.1)) (g (d + 1)) := fun _ _ => rfl
            have heq : m + 1 - j.1 = m - j.1 + 1 := by omega
            rw [heq, hstep (m - j.1) (f j.1)]
          have htail : cringFinSum k (fun j : Fin (m + 2) => f j.1 (m + 1 - j.1)) =
              k.add (cringFinSum k (fun j : Fin (m + 1) => f j.1 (m + 1 - j.1))) (f (m + 1) 0) := by
            show k.add (cringFinSum k (fun j : Fin (m + 1) => f j.1 (m + 1 - j.1))) (f (m + 1) (m + 1 - (m + 1))) = _
            have hsub : m + 1 - (m + 1) = 0 := by omega
            rw [hsub]
          have hlast : cringFinSum k (fun t : Fin (m + 1 - (m + 1) + 1) => f (m + 1) t.1) = f (m + 1) 0 := by
            have hsub : m + 1 - (m + 1) = 0 := by omega
            rw [hsub]; exact k.zero_add _
          rw [hsplit, htail, hlast, k.add_assoc]
      show polyMulCoeff k (polyMulCoeff k p.coeff q.coeff) r.coeff n =
        polyMulCoeff k p.coeff (polyMulCoeff k q.coeff r.coeff) n
      dsimp only [polyMulCoeff]
      have hL : cringFinSum k (fun i : Fin (n + 1) =>
          k.mul (cringFinSum k (fun j : Fin (i.1 + 1) => k.mul (p.coeff j.1) (q.coeff (i.1 - j.1)))) (r.coeff (n - i.1))) =
        cringFinSum k (fun i : Fin (n + 1) =>
          cringFinSum k (fun j : Fin (i.1 + 1) =>
            k.mul (p.coeff j.1) (k.mul (q.coeff (i.1 - j.1)) (r.coeff (n - (j.1 + (i.1 - j.1))))))) := by
        refine hsum_congr _ _ fun i => ?_
        rw [k.mul_comm, hsum_mul_left]
        refine hsum_congr _ _ fun j => ?_
        have heq : j.1 + (i.1 - j.1) = i.1 := by omega
        rw [heq, k.mul_comm, k.mul_assoc]
      have hR : cringFinSum k (fun j : Fin (n + 1) =>
          k.mul (p.coeff j.1) (cringFinSum k (fun t : Fin (n - j.1 + 1) => k.mul (q.coeff t.1) (r.coeff (n - j.1 - t.1))))) =
        cringFinSum k (fun j : Fin (n + 1) =>
          cringFinSum k (fun t : Fin (n - j.1 + 1) =>
            k.mul (p.coeff j.1) (k.mul (q.coeff t.1) (r.coeff (n - (j.1 + t.1)))))) := by
        refine hsum_congr _ _ fun j => ?_
        rw [hsum_mul_left]
        refine hsum_congr _ _ fun t => ?_
        have heq : n - (j.1 + t.1) = n - j.1 - t.1 := by omega
        rw [heq]
      rw [hL, hR]
      exact htri_swap n (fun a b => k.mul (p.coeff a) (k.mul (q.coeff b) (r.coeff (n - (a + b)))))
  one_mul x := Quot.inductionOn x fun p => Quot.sound fun n => by
    have hmul_zero : ∀ a : k.Carrier, k.mul a k.zero = k.zero := by
      intro a; have h1 := k.mul_add a k.zero k.zero; rw [k.zero_add] at h1
      have h2 := congrArg (k.add (k.neg (k.mul a k.zero))) h1
      rw [k.neg_add, ← k.add_assoc, k.neg_add, k.zero_add] at h2; exact h2.symm
    have hsum_zero : ∀ {m : Nat} (f : Fin m → k.Carrier), (∀ i, f i = k.zero) → cringFinSum k f = k.zero := by
      intro m; induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro f hf
        show k.add (cringFinSum k (fun i => f i.castSucc)) (f (Fin.last m)) = k.zero
        rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m), k.zero_add]
    have hsum_succ_first : ∀ {m : Nat} (f : Fin (m + 1) → k.Carrier),
        cringFinSum k f = k.add (f 0) (cringFinSum k (fun i : Fin m => f i.succ)) := by
      intro m; induction m with
      | zero => intro f; show k.add k.zero (f 0) = k.add (f 0) k.zero; rw [k.add_comm]
      | succ m ih =>
        intro f
        show k.add (cringFinSum k (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1))) =
          k.add (f 0) (k.add (cringFinSum k (fun i : Fin m => f i.castSucc.succ)) (f (Fin.last (m + 1))))
        rw [ih (fun i => f i.castSucc), k.add_assoc]; rfl
    show cringFinSum k (fun i : Fin (n + 1) =>
      k.mul (match i.1 with | 0 => k.one | _ + 1 => k.zero) (p.coeff (n - i.1))) = p.coeff n
    rw [hsum_succ_first]
    show k.add (k.mul k.one (p.coeff (n - 0)))
      (cringFinSum k (fun i : Fin n => k.mul k.zero (p.coeff (n - (i.1 + 1))))) = p.coeff n
    rw [hsum_zero _ (fun _ => by rw [k.mul_comm, hmul_zero]), k.one_mul, Nat.sub_zero, k.add_comm, k.zero_add]
  mul_comm x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.sound fun n => by
    have hsum_succ_first : ∀ {m : Nat} (f : Fin (m + 1) → k.Carrier),
        cringFinSum k f = k.add (f 0) (cringFinSum k (fun i : Fin m => f i.succ)) := by
      intro m; induction m with
      | zero => intro f; show k.add k.zero (f 0) = k.add (f 0) k.zero; rw [k.add_comm]
      | succ m ih =>
        intro f
        show k.add (cringFinSum k (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1))) =
          k.add (f 0) (k.add (cringFinSum k (fun i : Fin m => f i.castSucc.succ)) (f (Fin.last (m + 1))))
        rw [ih (fun i => f i.castSucc), k.add_assoc]; rfl
    have hsum_rev : ∀ {m : Nat} (f : Fin m → k.Carrier),
        cringFinSum k (fun i : Fin m => f ⟨m - 1 - i.1, by omega⟩) = cringFinSum k f := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro f
        rw [hsum_succ_first]
        have h0 : (⟨m + 1 - 1 - (0 : Fin (m + 1)).1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (by change m + 1 - 1 - 0 = m; omega)
        have hrest : (fun i : Fin m => f ⟨m + 1 - 1 - i.succ.1, by omega⟩) =
            (fun i : Fin m => (fun j : Fin m => f j.castSucc) ⟨m - 1 - i.1, by omega⟩) :=
          funext fun i => congrArg f (Fin.ext (by change m + 1 - 1 - (i.1 + 1) = m - 1 - i.1; omega))
        show k.add (f ⟨m + 1 - 1 - (0 : Fin (m + 1)).1, by omega⟩)
            (cringFinSum k (fun i : Fin m => f ⟨m + 1 - 1 - i.succ.1, by omega⟩)) =
          k.add (cringFinSum k (fun i : Fin m => f i.castSucc)) (f (Fin.last m))
        rw [h0, hrest, ih (fun i => f i.castSucc), k.add_comm]
    show cringFinSum k (fun i : Fin (n + 1) => k.mul (p.coeff i.1) (q.coeff (n - i.1))) =
      cringFinSum k (fun i : Fin (n + 1) => k.mul (q.coeff i.1) (p.coeff (n - i.1)))
    rw [← hsum_rev (fun i : Fin (n + 1) => k.mul (q.coeff i.1) (p.coeff (n - i.1)))]
    refine congrArg (cringFinSum k) (funext fun i => ?_)
    have h1 : n + 1 - 1 - i.1 = n - i.1 := by omega
    have h2 : n - (n - i.1) = i.1 := by omega
    dsimp only; rw [h1, h2, k.mul_comm]
  mul_add x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r =>
    Quot.sound fun n => by
      have hsum_add : ∀ {m : Nat} (f g : Fin m → k.Carrier),
          cringFinSum k (fun i => k.add (f i) (g i)) = k.add (cringFinSum k f) (cringFinSum k g) := by
        intro m; induction m with
        | zero => intro _ _; exact (k.zero_add k.zero).symm
        | succ m ih =>
          intro f g
          show k.add (cringFinSum k (fun i => k.add (f i.castSucc) (g i.castSucc))) (k.add (f (Fin.last m)) (g (Fin.last m))) =
            k.add (k.add (cringFinSum k (fun i => f i.castSucc)) (f (Fin.last m)))
              (k.add (cringFinSum k (fun i => g i.castSucc)) (g (Fin.last m)))
          rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc),
            k.add_assoc, k.add_assoc, ← k.add_assoc (cringFinSum k (fun i => g i.castSucc)),
            k.add_comm (cringFinSum k (fun i => g i.castSucc)) (f (Fin.last m)),
            k.add_assoc (f (Fin.last m))]
      show cringFinSum k (fun i : Fin (n + 1) => k.mul (p.coeff i.1) (k.add (q.coeff (n - i.1)) (r.coeff (n - i.1)))) =
        k.add (cringFinSum k (fun i : Fin (n + 1) => k.mul (p.coeff i.1) (q.coeff (n - i.1))))
          (cringFinSum k (fun i : Fin (n + 1) => k.mul (p.coeff i.1) (r.coeff (n - i.1))))
      rw [← hsum_add]
      exact congrArg (cringFinSum k) (funext fun i => k.mul_add _ _ _)

/-- The ring of integers `ℤ` as a `CRing`. -/
def intCRing : CRing where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  neg_add := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  mul_add := Int.mul_add

/-- The field `𝔽₂ = Bool` as a `CRing`. -/
def f2CRing : CRing where
  Carrier := Bool
  zero := false
  one := true
  add := Bool.xor
  neg x := x
  mul := Bool.and
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  neg_add a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  mul_add a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- The ring of dual numbers `k[x]/(x²)` over a commutative ring `k`. -/
def dualNumCRing (k : CRing) : CRing where
  Carrier := k.Carrier × k.Carrier
  zero := (k.zero, k.zero)
  one := (k.one, k.zero)
  add p q := (k.add p.1 q.1, k.add p.2 q.2)
  neg p := (k.neg p.1, k.neg p.2)
  mul p q := (k.mul p.1 q.1, k.add (k.mul p.1 q.2) (k.mul p.2 q.1))
  add_assoc p q r := Prod.ext (k.add_assoc _ _ _) (k.add_assoc _ _ _)
  zero_add p := Prod.ext (k.zero_add _) (k.zero_add _)
  add_comm p q := Prod.ext (k.add_comm _ _) (k.add_comm _ _)
  neg_add p := Prod.ext (k.neg_add _) (k.neg_add _)
  mul_assoc p q r := Prod.ext (k.mul_assoc _ _ _) (by
    dsimp only
    rw [k.mul_add, k.mul_comm (k.add _ _) r.1, k.mul_add,
      k.mul_comm r.1, k.mul_comm r.1, k.mul_assoc, k.mul_assoc, k.mul_assoc, k.add_assoc])
  one_mul p := Prod.ext (k.one_mul _) (by
    have hzero_mul : ∀ a : k.Carrier, k.mul k.zero a = k.zero := by
      intro a; rw [k.mul_comm]
      have h1 := k.mul_add a k.zero k.zero; rw [k.zero_add] at h1
      have h2 := congrArg (k.add (k.neg (k.mul a k.zero))) h1
      rw [k.neg_add, ← k.add_assoc, k.neg_add, k.zero_add] at h2; exact h2.symm
    dsimp only; rw [k.one_mul, hzero_mul, k.add_comm, k.zero_add])
  mul_comm p q := Prod.ext (k.mul_comm _ _) (by
    dsimp only; rw [k.mul_comm p.1 q.2, k.mul_comm p.2 q.1, k.add_comm])
  mul_add p q r := Prod.ext (k.mul_add _ _ _) (by
    dsimp only
    rw [k.mul_add, k.mul_add, k.add_assoc, k.add_assoc,
      ← k.add_assoc (k.mul p.1 r.2), k.add_comm (k.mul p.1 r.2), k.add_assoc (k.mul p.2 q.1)])

/-- The even affine line `𝔸^{1|0}` in `PSh(SAff)`: `A ↦ A₀`. -/
def affineLineEven : SAffPSh where
  obj A := ULift A.even.Carrier
  map f x := ULift.up (f.evenHom.toFun x.down)
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The odd affine line `𝔸^{0|1}` in `PSh(SAff)`: `A ↦ A₁`. -/
def affineLineOdd : SAffPSh where
  obj A := ULift A.Odd
  map f x := ULift.up (f.oddFun x.down)
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Modulo-`2` equivalence relation on the even part `A₀` of a superring. -/
def mod2Rel (A : SuperCRing) (a b : A.even.Carrier) : Prop :=
  ∃ c : A.even.Carrier,
    A.even.add a (A.even.neg b) = A.even.mul (A.even.add A.even.one A.even.one) c

/-- The mod-`2` even affine line `A ↦ A₀ / 2A₀` in `PSh(SAff)` (agreeing with `𝔸^{1|0}` on `𝔽₂`-superalgebras). -/
def affineLineEvenMod2 : SAffPSh where
  obj A := ULift (Quot (mod2Rel A))
  map {A B} f x := ULift.up (Quot.lift
    (fun a => Quot.mk (mod2Rel B) (f.evenHom.toFun a))
    (fun a₁ a₂ ⟨c, hc⟩ => Quot.sound ⟨f.evenHom.toFun c, by
      have hzero : f.evenHom.toFun A.even.zero = B.even.zero := by
        have h1 := f.evenHom.map_add A.even.zero A.even.zero
        rw [A.even.zero_add] at h1
        have h2 := congrArg (B.even.add (B.even.neg (f.evenHom.toFun A.even.zero))) h1
        rw [B.even.neg_add, ← B.even.add_assoc, B.even.neg_add, B.even.zero_add] at h2
        exact h2.symm
      have hneg : f.evenHom.toFun (A.even.neg a₂) = B.even.neg (f.evenHom.toFun a₂) := by
        have h1 : B.even.add (f.evenHom.toFun (A.even.neg a₂)) (f.evenHom.toFun a₂) = B.even.zero := by
          rw [← f.evenHom.map_add, A.even.neg_add, hzero]
        have h2 := congrArg (fun t => B.even.add t (B.even.neg (f.evenHom.toFun a₂))) h1
        rw [B.even.add_assoc, B.even.add_comm (f.evenHom.toFun a₂), B.even.neg_add,
          B.even.add_comm _ B.even.zero, B.even.zero_add, B.even.zero_add] at h2
        exact h2
      rw [← hneg, ← f.evenHom.map_add, hc, f.evenHom.map_mul, f.evenHom.map_add, f.evenHom.map_one]⟩) x.down)
  map_id A x := congrArg ULift.up (Quot.inductionOn x.down fun _ => rfl)
  map_comp _ _ x := congrArg ULift.up (Quot.inductionOn x.down fun _ => rfl)

/-- Main theorem for MathOverflow 390095 (*Constructions with Superschemes via Kan extensions*):
1. Base adjoint triple `L ⊣ i ⊣ R` between `Aff` and `SAff` (`i^op ⊣ L^op` and `R^op ⊣ i^op`, `i^op` fully faithful).
2. Induced adjoint quintuple `L_! ⊣ L^* ⊣ i^* ⊣ R^* ⊣ R_*` on presheaf categories (`L^*` and `R^*` fully faithful).
3. Top three functors restrict to affine (super)schemes (bosonic quotient, purely even inclusion, bosonic reduction).
4. Bottom two functors `R^*` and `R_*` preserve Zariski / Super-Zariski sheaves (descending to the topoi).
5. Main answer: `R^*` does NOT restrict to `Sch → SSch` — for every field `k`, `R^*(𝔸¹_k)` is a
   Super-Zariski sheaf that is not a superscheme.
6. Concrete descriptions of `R_*`:
   - `R_*(𝔸^{0|1})` is terminal on all rings in which `2` is invertible;
   - every section of `R_*(𝔸^{1|0})` on `ℤ[x]` evaluates to a constant polynomial in `ℤ` on `i^op(ℤ[x])`;
   - over `𝔽₂`, `R_*(𝔸^{1|0})(𝔽₂[x]/(x²))` admits a nontrivial section whose purely even evaluation on `𝔽₂[x]/(x²)` is `0`. -/
theorem main :
    -- (1) Base adjoint triple: i^op ⊣ L^op, R^op ⊣ i^op, and i^op fully faithful
    (∀ (B : CRing) (A : SuperCRing),
      Nonempty (Bijection (SuperCRingHom (iOp B) A) (CRingHom B (LOp A)))) ∧
    (∀ (A : SuperCRing) (B : CRing),
      Nonempty (Bijection (SuperCRingHom A (iOp B)) (CRingHom (ROp A) B))) ∧
    (∀ (B C : CRing),
      Nonempty (Bijection (CRingHom B C) (SuperCRingHom (iOp B) (iOp C)))) ∧
    -- (2) Adjoint quintuple L_! ⊣ L^* ⊣ i^* ⊣ R^* ⊣ R_* on presheaf categories + full faithfulness
    (∀ (F : SAffPSh) (G : AffPSh), Nonempty (Bijection (AffNat (LShriek F) G) (SAffNat F (LPull G)))) ∧
    (∀ (G : AffPSh) (F : SAffPSh), Nonempty (Bijection (SAffNat (LPull G) F) (AffNat G (IPull F)))) ∧
    (∀ (F : SAffPSh) (G : AffPSh), Nonempty (Bijection (AffNat (IPull F) G) (SAffNat F (RPull G)))) ∧
    (∀ (G : AffPSh) (F : SAffPSh), Nonempty (Bijection (SAffNat (RPull G) F) (AffNat G (RStar F)))) ∧
    (∀ (G : AffPSh), Nonempty (AffIso (IPull (LPull G)) G)) ∧
    (∀ (G : AffPSh), Nonempty (AffIso (IPull (RPull G)) G)) ∧
    -- (3) Top three functors restrict on affine (super)schemes
    (∀ (A : SuperCRing), Nonempty (AffIso (LShriek (specSAff A)) (specAff (LOp A)))) ∧
    (∀ (B : CRing), Nonempty (SAffIso (LPull (specAff B)) (specSAff (iOp B)))) ∧
    (∀ (A : SuperCRing), Nonempty (AffIso (IPull (specSAff A)) (specAff (ROp A)))) ∧
    -- (4) Bottom two functors preserve Zariski / Super-Zariski sheaves
    (∀ (G : AffPSh), IsZarSheaf G → IsSZarSheaf (RPull G)) ∧
    (∀ (F : SAffPSh), IsSZarSheaf F → IsZarSheaf (RStar F)) ∧
    -- (5) Main negative answer: R^* does NOT restrict to Sch → SSch (counterexample: 𝔸¹_k)
    (∀ (k : CRing), IsFieldRing k →
      IsZarSheaf (specAff (polyRing k)) ∧
      IsSZarSheaf (RPull (specAff (polyRing k))) ∧
      ¬ IsSuperScheme (RPull (specAff (polyRing k)))) ∧
    -- (6) Concrete characterization of R_* on 𝔸^{0|1} and 𝔸^{1|0}
    (∀ (B : CRing), (∃ inv2 : B.Carrier, B.mul (B.add B.one B.one) inv2 = B.one) →
      ∃ η₀ : (RStar affineLineOdd).obj B, ∀ η : (RStar affineLineOdd).obj B, η = η₀) ∧
    (∀ η : (RStar affineLineEven).obj (polyRing intCRing),
      ∃ c : Int,
        (η.app (iOp (polyRing intCRing)) (ULift.up (ROpQuot (iOp (polyRing intCRing))))).down =
          Quot.mk (polyRel intCRing) ⟨fun n => match n with | 0 => c | _ + 1 => intCRing.zero, 1, fun n hn => by
            cases n with | zero => omega | succ _ => rfl⟩) ∧
    (∃ η₀ η₁ : (RStar affineLineEvenMod2).obj (dualNumCRing f2CRing),
      η₀ ≠ η₁ ∧
      (η₀.app (iOp (dualNumCRing f2CRing)) (ULift.up (ROpQuot (iOp (dualNumCRing f2CRing))))).down =
        Quot.mk (mod2Rel (iOp (dualNumCRing f2CRing))) (dualNumCRing f2CRing).zero ∧
      (η₁.app (iOp (dualNumCRing f2CRing)) (ULift.up (ROpQuot (iOp (dualNumCRing f2CRing))))).down =
        Quot.mk (mod2Rel (iOp (dualNumCRing f2CRing))) (dualNumCRing f2CRing).zero) := by
  sorry

end OMA.S_mo_390095
