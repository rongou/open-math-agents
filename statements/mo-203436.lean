import Mathlib.Tactic.Ring

namespace OMA.S_mo_203436

/-!
# Relative vs. Absolute Formulations of Grothendieck–Riemann–Roch (MO-203436)

For a morphism `f : X → Y`, Grothendieck–Riemann–Roch admits two formulations:
- **Absolute (GRR-1)**: `ch(f_! α) · Td(Y) = f_*(ch(α) · Td(X))`,
- **Relative (GRR-2)**: `ch(f_! α) = f_*(ch(α) · td(T_f))`.

This file formalizes the exact algebraic relationship between GRR-1 and GRR-2:
1. **Invertibility of Todd Series**: In the formal power series ring `Fps R`
   (modeling graded rational Chow rings `A^•(Y)_ℚ`), every series `u` with
   degree-0 term `u 0 = 1` admits a unique multiplicative inverse `v`, so
   `Td(Y)` is a unit whenever `Y` is smooth.
2. **Equivalence Criterion**: Under a ring pullback `f^* : A_Y → A_X` and an
   additive pushforward `f_* : A_X → A_Y` satisfying the projection formula
   `f_*(x · f^*(y)) = f_*(x) · y` and multiplicativity `td_f · f^*(Td_Y) = Td_X`,
   GRR-2 always implies GRR-1; the converse holds for all `(a, b)` if and only
   if `Td_Y` is a non-zero-divisor in `A_Y`, and in particular whenever `Td_Y`
   is a unit (such as any Todd class with constant term `1`).
3. **Functoriality of Relative GRR-2**: Under composition `g ∘ f : X → Y → Z`
   with `td_{g∘f} = td_f · f^*(td_g)`, GRR-2 is directly composable using only
   the projection formula, without requiring ambient classes `Td_X, Td_Y, Td_Z`
   (which need not exist on singular schemes); moreover the identity morphism
   satisfies GRR-2 with `td_{id} = 1` on any base ring.
4. **Failure of Equivalence without Cancellability**: An explicit commutative
   ring example where `td_f · f^*(Td_Y) = Td_X` and GRR-1 holds while GRR-2
   fails because `Td_Y` is a zero-divisor.
-/

/-- Formal power series `∑_{n ≥ 0} f(n) t^n` over a commutative ring `R`. -/
abbrev Fps (R : Type*) := Nat → R

/-- Finite sum `∑_{i=0}^{n-1} g(i)` in an additive commutative monoid. -/
def finSum {R : Type*} [AddCommMonoid R] (g : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => finSum g n + g n

/-- Cauchy product of formal power series. -/
def fpsMul {R : Type*} [CommRing R] (f g : Fps R) : Fps R :=
  fun n => finSum (fun i => f i * g (n - i)) (n + 1)

/-- Multiplicative identity `1` in `Fps R`. -/
def fpsOne {R : Type*} [CommRing R] : Fps R
  | 0 => 1
  | _ + 1 => 0

/-- Abstract Chow-ring pullback/pushforward data `(f^*, f_*)` for a morphism
`f : X → Y`, satisfying ring homomorphism axioms for `f^*` and the projection
formula `f_*(x · f^*(y)) = f_*(x) · y`. -/
structure PushPullData (AX AY : Type*) [CommRing AX] [CommRing AY] where
  pull : AY → AX
  push : AX → AY
  pull_one : pull 1 = 1
  pull_mul : ∀ y₁ y₂ : AY, pull (y₁ * y₂) = pull y₁ * pull y₂
  proj_formula : ∀ (x : AX) (y : AY), push (x * pull y) = push x * y

/-- Composition of pullback/pushforward data along `X → Y → Z`. -/
def PushPullData.comp {AX AY AZ : Type*} [CommRing AX] [CommRing AY] [CommRing AZ]
    (D₁ : PushPullData AX AY) (D₂ : PushPullData AY AZ) : PushPullData AX AZ where
  pull := fun z => D₁.pull (D₂.pull z)
  push := fun x => D₂.push (D₁.push x)
  pull_one := by rw [D₂.pull_one, D₁.pull_one]
  pull_mul := fun z₁ z₂ => by rw [D₂.pull_mul, D₁.pull_mul]
  proj_formula := fun x z => by
    rw [D₁.proj_formula x (D₂.pull z), D₂.proj_formula (D₁.push x) z]

/-- Identity pullback/pushforward data on any commutative ring `A`. -/
def PushPullData.id (A : Type*) [CommRing A] : PushPullData A A where
  pull := fun a => a
  push := fun a => a
  pull_one := rfl
  pull_mul := fun _ _ => rfl
  proj_formula := fun _ _ => rfl

/-- Absolute GRR equation (GRR-1): `b · Td_Y = f_*(a · Td_X)`. -/
def GRR1 {AX AY : Type*} [CommRing AX] [CommRing AY]
    (D : PushPullData AX AY) (TdX : AX) (TdY : AY) (a : AX) (b : AY) : Prop :=
  b * TdY = D.push (a * TdX)

/-- Relative GRR equation (GRR-2): `b = f_*(a · td_f)`. -/
def GRR2 {AX AY : Type*} [CommRing AX] [CommRing AY]
    (D : PushPullData AX AY) (tdf : AX) (a : AX) (b : AY) : Prop :=
  b = D.push (a * tdf)

/-- Part 1: Every formal power series `u : Fps R` with `u 0 = 1` has a unique
two-sided multiplicative inverse `v : Fps R` (with `v 0 = 1`). -/
def Part1 : Prop :=
  ∀ {R : Type*} [CommRing R] (u : Fps R),
    u 0 = 1 →
    ∃ v : Fps R,
      v 0 = 1 ∧
      fpsMul u v = fpsOne ∧
      fpsMul v u = fpsOne ∧
      (∀ w : Fps R, fpsMul u w = fpsOne → w = v)

/-- Part 2: Exact equivalence between GRR-1 and GRR-2.
Under `td_f · f^*(Td_Y) = Td_X`:
- GRR-2 always implies GRR-1;
- if `Td_Y` is a unit, GRR-1 ↔ GRR-2 for every `(a, b)`;
- globally across all `(a, b)`, `(GRR-1 → GRR-2)` holds if and only if `Td_Y`
  is a non-zero-divisor in `A_Y`. -/
def Part2 : Prop :=
  ∀ {AX AY : Type*} [CommRing AX] [CommRing AY]
    (D : PushPullData AX AY) (TdX tdf : AX) (TdY : AY),
    tdf * D.pull TdY = TdX →
    (∀ (a : AX) (b : AY), GRR2 D tdf a b → GRR1 D TdX TdY a b) ∧
    ((∃ TdY_inv : AY, TdY * TdY_inv = 1) →
      ∀ (a : AX) (b : AY), GRR1 D TdX TdY a b ↔ GRR2 D tdf a b) ∧
    ((∀ (a : AX) (b : AY), GRR1 D TdX TdY a b → GRR2 D tdf a b) ↔
      (∀ z : AY, z * TdY = 0 → z = 0))

/-- Part 3: Functorial composability of relative GRR-2 without ambient Todd
classes, plus the tautological identity case `td_{id} = 1` on any base ring. -/
def Part3 : Prop :=
  (∀ {AX AY AZ : Type*} [CommRing AX] [CommRing AY] [CommRing AZ]
    (D₁ : PushPullData AX AY) (D₂ : PushPullData AY AZ)
    (tdf : AX) (tdg : AY) (a : AX) (bY : AY) (bZ : AZ),
    GRR2 D₁ tdf a bY →
    GRR2 D₂ tdg bY bZ →
    GRR2 (D₁.comp D₂) (tdf * D₁.pull tdg) a bZ) ∧
  (∀ {A : Type*} [CommRing A] (a : A),
    GRR2 (PushPullData.id A) 1 a a)

/-- Part 4: Explicit counterexample showing GRR-1 does not imply GRR-2 when
`Td_Y` is a zero-divisor. -/
def Part4 : Prop :=
  ∃ (A : Type) (_ : CommRing A) (D : PushPullData A A)
    (TdX tdf a b TdY : A),
    TdY ≠ 0 ∧
    tdf * D.pull TdY = TdX ∧
    GRR1 D TdX TdY a b ∧
    ¬ GRR2 D tdf a b

/-- Main theorem combining all four parts of the relative vs. absolute GRR
comparison. -/
theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_203436
