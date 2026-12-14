import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_403355

/-- An abelian group presented directly with its operations and axioms. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_zero : ∀ a : Carrier, add a zero = a
  neg_add_cancel : ∀ a : Carrier, add (neg a) a = zero
  add_comm : ∀ a b : Carrier, add a b = add b a

/-- An additive homomorphism between abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- A `ℤ`-graded associative unital ring. -/
structure ZGradedRing where
  part : Int → AbGroup
  one : (part 0).Carrier
  mul : ∀ {k l : Int}, (part k).Carrier → (part l).Carrier → (part (k + l)).Carrier
  mul_add : ∀ {k l : Int} (a : (part k).Carrier) (b c : (part l).Carrier),
    mul a ((part l).add b c) = (part (k + l)).add (mul a b) (mul a c)
  add_mul : ∀ {k l : Int} (a b : (part k).Carrier) (c : (part l).Carrier),
    mul ((part k).add a b) c = (part (k + l)).add (mul a c) (mul b c)
  mul_assoc : ∀ {k l m : Int} (a : (part k).Carrier) (b : (part l).Carrier) (c : (part m).Carrier),
    Eq.ndrec (motive := fun n => (part n).Carrier) (mul (mul a b) c) (Int.add_assoc k l m) =
      mul a (mul b c)
  one_mul : ∀ {k : Int} (a : (part k).Carrier),
    Eq.ndrec (motive := fun n => (part n).Carrier) (mul one a) (Int.zero_add k) = a
  mul_one : ∀ {k : Int} (a : (part k).Carrier),
    Eq.ndrec (motive := fun n => (part n).Carrier) (mul a one) (Int.add_zero k) = a

/-- Transport an element along an equality of grading degrees. -/
def castPart (R : ZGradedRing) {m n : Int} (h : m = n) (x : (R.part m).Carrier) :
    (R.part n).Carrier :=
  Eq.ndrec (motive := fun d => (R.part d).Carrier) x h

/-- Parity of the product of two integer degrees: `true` iff both `k` and `l` are odd. -/
def oddProd (k l : Int) : Bool :=
  (k % 2 != 0) && (l % 2 != 0)

/-- A `τ_{≤1}𝕊`-graded commutative ring, i.e., a lax symmetric monoidal functor
    `(τ_{≤1}𝕊, +, 0, β) → (Ab, ⊗_ℤ, ℤ)` where `τ_{≤1}𝕊` is the symmetric monoidal
    groupoid with objects `ℤ`, `Aut(k) ≅ ℤ/2 = {1, η_k}`, tensor `η_k ⊗ id_l = η_{k+l} = id_k ⊗ η_l`,
    and symmetry `β_{k,l} = η_{k+l}^{kl}`. -/
structure Tau1SLaxSymMonFunctor where
  toRing : ZGradedRing
  sigma : ∀ k : Int, AbHom (toRing.part k) (toRing.part k)
  sigma_invol : ∀ (k : Int) (a : (toRing.part k).Carrier),
    (sigma k).toFun ((sigma k).toFun a) = a
  sigma_mul_left : ∀ {k l : Int} (a : (toRing.part k).Carrier) (b : (toRing.part l).Carrier),
    (sigma (k + l)).toFun (toRing.mul a b) = toRing.mul ((sigma k).toFun a) b
  sigma_mul_right : ∀ {k l : Int} (a : (toRing.part k).Carrier) (b : (toRing.part l).Carrier),
    (sigma (k + l)).toFun (toRing.mul a b) = toRing.mul a ((sigma l).toFun b)
  symm_comm : ∀ {k l : Int} (a : (toRing.part k).Carrier) (b : (toRing.part l).Carrier),
    castPart toRing (Int.add_comm l k) (toRing.mul b a) =
      if oddProd k l then (sigma (k + l)).toFun (toRing.mul a b) else toRing.mul a b

/-- Ordinary `ℤ`-graded commutativity (`ba = ab`). -/
def IsGradedComm (R : ZGradedRing) : Prop :=
  ∀ {k l : Int} (a : (R.part k).Carrier) (b : (R.part l).Carrier),
    castPart R (Int.add_comm l k) (R.mul b a) = R.mul a b

/-- `ℤ`-graded supercommutativity (`ba = (-1)^{kl} ab`). -/
def IsSuperComm (R : ZGradedRing) : Prop :=
  ∀ {k l : Int} (a : (R.part k).Carrier) (b : (R.part l).Carrier),
    castPart R (Int.add_comm l k) (R.mul b a) =
      if oddProd k l then (R.part (k + l)).neg (R.mul a b) else R.mul a b

/-- Direct product of two `ℤ`-graded rings. -/
def gradedRingProd (A B : ZGradedRing) : ZGradedRing where
  part k :=
    { Carrier := (A.part k).Carrier × (B.part k).Carrier
      zero := ((A.part k).zero, (B.part k).zero)
      add := fun x y => ((A.part k).add x.1 y.1, (B.part k).add x.2 y.2)
      neg := fun x => ((A.part k).neg x.1, (B.part k).neg x.2)
      add_assoc := fun x y z =>
        Prod.ext ((A.part k).add_assoc x.1 y.1 z.1) ((B.part k).add_assoc x.2 y.2 z.2)
      zero_add := fun x =>
        Prod.ext ((A.part k).zero_add x.1) ((B.part k).zero_add x.2)
      add_zero := fun x =>
        Prod.ext ((A.part k).add_zero x.1) ((B.part k).add_zero x.2)
      neg_add_cancel := fun x =>
        Prod.ext ((A.part k).neg_add_cancel x.1) ((B.part k).neg_add_cancel x.2)
      add_comm := fun x y =>
        Prod.ext ((A.part k).add_comm x.1 y.1) ((B.part k).add_comm x.2 y.2) }
  one := (A.one, B.one)
  mul := fun x y => (A.mul x.1 y.1, B.mul x.2 y.2)
  mul_add := fun x y z =>
    Prod.ext (A.mul_add x.1 y.1 z.1) (B.mul_add x.2 y.2 z.2)
  add_mul := fun x y z =>
    Prod.ext (A.add_mul x.1 y.1 z.1) (B.add_mul x.2 y.2 z.2)
  mul_assoc := fun {k l m} x y z => by
    have hA := A.mul_assoc x.1 y.1 z.1
    have hB := B.mul_assoc x.2 y.2 z.2
    have hcast : ∀ {n₁ n₂ : Int} (h : n₁ = n₂) (p : (A.part n₁).Carrier × (B.part n₁).Carrier),
        Eq.ndrec (motive := fun n => (A.part n).Carrier × (B.part n).Carrier) p h =
          (Eq.ndrec (motive := fun n => (A.part n).Carrier) p.1 h,
           Eq.ndrec (motive := fun n => (B.part n).Carrier) p.2 h) := by
      intro n₁ n₂ h p; cases h; rfl
    rw [hcast, hA, hB]
  one_mul := fun {k} x => by
    have hA := A.one_mul x.1
    have hB := B.one_mul x.2
    have hcast : ∀ {n₁ n₂ : Int} (h : n₁ = n₂) (p : (A.part n₁).Carrier × (B.part n₁).Carrier),
        Eq.ndrec (motive := fun n => (A.part n).Carrier × (B.part n).Carrier) p h =
          (Eq.ndrec (motive := fun n => (A.part n).Carrier) p.1 h,
           Eq.ndrec (motive := fun n => (B.part n).Carrier) p.2 h) := by
      intro n₁ n₂ h p; cases h; rfl
    rw [hcast, hA, hB]
  mul_one := fun {k} x => by
    have hA := A.mul_one x.1
    have hB := B.mul_one x.2
    have hcast : ∀ {n₁ n₂ : Int} (h : n₁ = n₂) (p : (A.part n₁).Carrier × (B.part n₁).Carrier),
        Eq.ndrec (motive := fun n => (A.part n).Carrier × (B.part n).Carrier) p h =
          (Eq.ndrec (motive := fun n => (A.part n).Carrier) p.1 h,
           Eq.ndrec (motive := fun n => (B.part n).Carrier) p.2 h) := by
      intro n₁ n₂ h p; cases h; rfl
    rw [hcast, hA, hB]

/-- Isomorphism of `ℤ`-graded rings. -/
structure GradedRingIso (R S : ZGradedRing) where
  equiv : ∀ k : Int, (R.part k).Carrier ≃ (S.part k).Carrier
  map_add : ∀ {k : Int} (x y : (R.part k).Carrier),
    equiv k ((R.part k).add x y) = (S.part k).add (equiv k x) (equiv k y)
  map_one : equiv 0 R.one = S.one
  map_mul : ∀ {k l : Int} (x : (R.part k).Carrier) (y : (R.part l).Carrier),
    equiv (k + l) (R.mul x y) = S.mul (equiv k x) (equiv l y)

/-- Invertibility of `2` in degree `0` of a `ℤ`-graded ring. -/
def HasHalf (R : ZGradedRing) : Prop :=
  ∃ h : (R.part 0).Carrier, (R.part 0).add h h = R.one

/-- Main theorem for MO-403355 (Generalising supercommutativity as a grading by the
    1-truncated sphere spectrum `τ_{≤1}𝕊`):
    1. Every `τ_{≤1}𝕊`-graded commutative ring `R` is determined by a central involution
       `ε = σ_0(1) ∈ R_0` (`ε² = 1`), with `σ_k(a) = ε · a` and `b · a = ε^{kl} · a · b`.
    2. Whenever `2` is invertible in `R_0`, `R` splits canonically as a direct product
       `R⁺ × R⁻` of an ordinary `ℤ`-graded commutative ring and a `ℤ`-graded
       supercommutative ring.
    3. Over `ℤ`, there exists a `τ_{≤1}𝕊`-graded commutative ring that is neither ordinary
       graded-commutative, nor supercommutative, nor isomorphic as a `ℤ`-graded ring to any
       direct product of an ordinary graded-commutative ring and a supercommutative ring. -/
theorem main :
    (∀ (R : Tau1SLaxSymMonFunctor),
      let ε := (R.sigma 0).toFun R.toRing.one
      castPart R.toRing (Int.add_zero 0) (R.toRing.mul ε ε) = R.toRing.one ∧
      (∀ (k : Int) (a : (R.toRing.part k).Carrier),
        (R.sigma k).toFun a = castPart R.toRing (Int.zero_add k) (R.toRing.mul ε a) ∧
        castPart R.toRing (Int.zero_add k) (R.toRing.mul ε a) =
          castPart R.toRing (Int.add_zero k) (R.toRing.mul a ε)) ∧
      (∀ {k l : Int} (a : (R.toRing.part k).Carrier) (b : (R.toRing.part l).Carrier),
        castPart R.toRing (Int.add_comm l k) (R.toRing.mul b a) =
          if oddProd k l then
            castPart R.toRing (Int.zero_add (k + l)) (R.toRing.mul ε (R.toRing.mul a b))
          else R.toRing.mul a b)) ∧
    (∀ (R : Tau1SLaxSymMonFunctor), HasHalf R.toRing →
      ∃ (Rplus Rminus : ZGradedRing),
        IsGradedComm Rplus ∧ IsSuperComm Rminus ∧
        Nonempty (GradedRingIso R.toRing (gradedRingProd Rplus Rminus))) ∧
    (∃ (R : Tau1SLaxSymMonFunctor),
      ¬ IsGradedComm R.toRing ∧
      ¬ IsSuperComm R.toRing ∧
      ∀ (A B : ZGradedRing), IsGradedComm A → IsSuperComm B →
        IsEmpty (GradedRingIso R.toRing (gradedRingProd A B))) := by
  sorry

end OMA.S_mo_403355
