import Mathlib.Data.Nat.Basic

/-!
# mo-461939: Smooth Infinitesimal Analysis in Constructive Set Theory

Formalizes the mathematical core of smooth infinitesimal analysis (SIA) and its
constructive consistency:
1. Commutative rings, nilsquare infinitesimals `D R = { d ∈ R | d^2 = 0 }`, and the
   Kock–Lawvere microaffineness axiom.
2. Constructive obstructions in any nontrivial Kock–Lawvere ring: microcancellation,
   non-degeneracy of `D R`, undecidability of equality to `0` on `D R`, and the
   non-existence of an even piecewise absolute value function `abs : R → R` when `2`
   is cancellable.
3. First-principles smooth infinitesimal calculus: existence and uniqueness of algebraic
   derivatives for all functions `f : R → R`, with the sum, Leibniz product, and chain rules.
4. Constructive consistency (Kock's theorem in the Zariski/Weil presheaf topos): the
   generic commutative ring object `R` over `CRing` is nontrivial (at stage `ℤ`, `0 ≠ 1`),
   satisfies the internal Kock–Lawvere axiom at every stage `A`, and makes every internal
   endomorphism `R → R` uniquely internally differentiable.
-/

namespace OMA.S_mo_461939

/-- A commutative ring with `0`, `1`, addition, multiplication, and negation. -/
structure CRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A unital ring homomorphism between commutative rings. -/
structure RingHom (A B : CRing) where
  toFun : A.carrier → B.carrier
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- Identity ring homomorphism. -/
def RingHom.id (A : CRing) : RingHom A A where
  toFun x := x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Composition of ring homomorphisms. -/
def RingHom.comp {A B C : CRing} (g : RingHom B C) (f : RingHom A B) : RingHom A C where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add x y := by rw [f.map_add, g.map_add]
  map_mul x y := by rw [f.map_mul, g.map_mul]

/-- The nilsquare infinitesimals `D(R) = { d ∈ R | d * d = 0 }`. -/
def D (R : CRing) : Type :=
  { d : R.carrier // R.mul d d = R.zero }

/-- Zero as a nilsquare infinitesimal in `D(R)`. -/
def zeroD (R : CRing) : D R :=
  ⟨R.zero, by
    have hzz : R.mul R.zero R.zero = R.add (R.mul R.zero R.zero) (R.mul R.zero R.zero) := by
      calc R.mul R.zero R.zero
          = R.mul R.zero (R.add R.zero R.zero) := by rw [R.zero_add]
        _ = R.add (R.mul R.zero R.zero) (R.mul R.zero R.zero) := R.left_distrib _ _ _
    calc R.mul R.zero R.zero
        = R.add R.zero (R.mul R.zero R.zero) := (R.zero_add _).symm
      _ = R.add (R.add (R.neg (R.mul R.zero R.zero)) (R.mul R.zero R.zero))
            (R.mul R.zero R.zero) := by rw [R.add_left_neg]
      _ = R.add (R.neg (R.mul R.zero R.zero))
            (R.add (R.mul R.zero R.zero) (R.mul R.zero R.zero)) := R.add_assoc _ _ _
      _ = R.add (R.neg (R.mul R.zero R.zero)) (R.mul R.zero R.zero) := by rw [← hzz]
      _ = R.zero := R.add_left_neg _⟩

/-- Functorial action of a ring homomorphism on nilsquare infinitesimals. -/
def mapD {A B : CRing} (φ : RingHom A B) (d : D A) : D B :=
  ⟨φ.toFun d.val, by rw [← φ.map_mul, d.property, φ.map_zero]⟩

/-- The Kock–Lawvere microaffineness axiom for a commutative ring `R`. -/
def KockLawvere (R : CRing) : Prop :=
  ∀ f : D R → R.carrier,
    ∃ b : R.carrier,
      (∀ d : D R, f d = R.add (f (zeroD R)) (R.mul b d.val)) ∧
      (∀ b' : R.carrier,
        (∀ d : D R, f d = R.add (f (zeroD R)) (R.mul b' d.val)) → b' = b)

/-- Algebraic derivative `f'(x) = y` in smooth infinitesimal analysis. -/
def HasDeriv (R : CRing) (f : R.carrier → R.carrier) (x y : R.carrier) : Prop :=
  ∀ d : D R, f (R.add x d.val) = R.add (f x) (R.mul y d.val)

/-- An internal morphism `D → R` at stage `A` in the presheaf topos `Set^CRing`. -/
structure InternalDFun (A : CRing) where
  app : ∀ (B : CRing), RingHom A B → D B → B.carrier
  natural : ∀ {B C : CRing} (ψ : RingHom B C) (φ : RingHom A B) (d : D B),
    ψ.toFun (app B φ d) = app C (RingHom.comp ψ φ) (mapD ψ d)

/-- An internal endomorphism `R → R` at stage `A` in the presheaf topos `Set^CRing`. -/
structure InternalRFun (A : CRing) where
  app : ∀ (B : CRing), RingHom A B → B.carrier → B.carrier
  natural : ∀ {B C : CRing} (ψ : RingHom B C) (φ : RingHom A B) (x : B.carrier),
    ψ.toFun (app B φ x) = app C (RingHom.comp ψ φ) (ψ.toFun x)

/--
Main theorem for `mo-461939`:
1. In any `KockLawvere` ring `R`, microcancellation holds and nontriviality (`0 ≠ 1`)
   forces `D(R)` to be non-degenerate (`¬ ∀ d : D R, d.val = 0`).
2. In any nontrivial `KockLawvere` ring `R`, equality to `0` on `D(R)` is undecidable
   (no `eqZero : D R → Bool` decides `d.val = 0`).
3. In any nontrivial `KockLawvere` ring `R` where `2` is cancellable, there is no even
   piecewise absolute value function `abs : R → R` with `abs 0 = 0`, `abs (-x) = abs x`,
   and `abs x = x ∨ abs x = -x`.
4. In any `KockLawvere` ring `R`, every function `f : R → R` has a unique derivative at
   every point, obeying the sum, Leibniz product, and chain rules.
5. Constructive consistency (Kock's theorem in `Set^CRing`): the generic ring object is
   nontrivial (there exists a stage `A` with `A.zero ≠ A.one`), satisfies the internal
   Kock–Lawvere axiom at every stage `A`, and every internal endomorphism `R → R` at
   stage `A` has a unique internal derivative at every point `x : A`.
-/
theorem main :
    (∀ R : CRing, KockLawvere R →
      (∀ a b : R.carrier, (∀ d : D R, R.mul a d.val = R.mul b d.val) → a = b) ∧
      (R.zero ≠ R.one → ¬ ∀ d : D R, d.val = R.zero)) ∧
    (∀ R : CRing, KockLawvere R → R.zero ≠ R.one →
      ¬ ∃ eqZero : D R → Bool, ∀ d : D R, eqZero d = true ↔ d.val = R.zero) ∧
    (∀ R : CRing, KockLawvere R → R.zero ≠ R.one →
      (∀ x : R.carrier, R.add x x = R.zero → x = R.zero) →
      ¬ ∃ abs : R.carrier → R.carrier,
        abs R.zero = R.zero ∧
        (∀ x : R.carrier, abs (R.neg x) = abs x) ∧
        (∀ x : R.carrier, abs x = x ∨ abs x = R.neg x)) ∧
    (∀ R : CRing, KockLawvere R →
      (∀ (f : R.carrier → R.carrier) (x : R.carrier),
        ∃ y : R.carrier, HasDeriv R f x y ∧ ∀ y' : R.carrier, HasDeriv R f x y' → y' = y) ∧
      (∀ (f g : R.carrier → R.carrier) (x y₁ y₂ : R.carrier),
        HasDeriv R f x y₁ → HasDeriv R g x y₂ →
        HasDeriv R (fun t => R.add (f t) (g t)) x (R.add y₁ y₂)) ∧
      (∀ (f g : R.carrier → R.carrier) (x y₁ y₂ : R.carrier),
        HasDeriv R f x y₁ → HasDeriv R g x y₂ →
        HasDeriv R (fun t => R.mul (f t) (g t)) x (R.add (R.mul y₁ (g x)) (R.mul (f x) y₂))) ∧
      (∀ (f g : R.carrier → R.carrier) (x y₁ y₂ : R.carrier),
        HasDeriv R f x y₁ → HasDeriv R g (f x) y₂ →
        HasDeriv R (fun t => g (f t)) x (R.mul y₂ y₁))) ∧
    ((∃ A : CRing, A.zero ≠ A.one) ∧
      (∀ (A : CRing) (f : InternalDFun A),
        ∃ b : A.carrier,
          (∀ (B : CRing) (φ : RingHom A B) (d : D B),
            f.app B φ d = B.add (φ.toFun (f.app A (RingHom.id A) (zeroD A))) (B.mul (φ.toFun b) d.val)) ∧
          (∀ b' : A.carrier,
            (∀ (B : CRing) (φ : RingHom A B) (d : D B),
              f.app B φ d = B.add (φ.toFun (f.app A (RingHom.id A) (zeroD A))) (B.mul (φ.toFun b') d.val)) →
            b' = b)) ∧
      (∀ (A : CRing) (f : InternalRFun A) (x : A.carrier),
        ∃ y : A.carrier,
          (∀ (B : CRing) (φ : RingHom A B) (d : D B),
            f.app B φ (B.add (φ.toFun x) d.val) =
              B.add (f.app B φ (φ.toFun x)) (B.mul (φ.toFun y) d.val)) ∧
          (∀ y' : A.carrier,
            (∀ (B : CRing) (φ : RingHom A B) (d : D B),
              f.app B φ (B.add (φ.toFun x) d.val) =
                B.add (f.app B φ (φ.toFun x)) (B.mul (φ.toFun y') d.val)) →
            y' = y))) := by
  sorry

end OMA.S_mo_461939
