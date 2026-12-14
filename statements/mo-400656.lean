import Mathlib.Logic.Equiv.Defs

/-!
# MO-400656: A finiteness condition for Grothendieck categories

Formalization of Condition (C) on categories of left R-modules (prototypical locally
finitely generated Grothendieck categories): every object that is both finitely
generated and finitely cogenerated has finite length.

- Part 1 establishes the general module-theoretic structure for arbitrary rings R:
  finite length implies both finitely generated and finitely cogenerated (and forbids
  infinite strictly descending chains of submodules); every essential extension of a
  simple module is finitely cogenerated; Condition (C) implies every essential
  extension of a simple module (in particular every injective hull of a simple module)
  is locally finite; conversely, any finitely generated module admitting a linear
  injection into a finite direct product of locally finite modules has finite length.
- Part 2 provides positive and separation witnesses: F_2 satisfies Condition (C),
  while Z as a Z-module is finitely generated yet not finitely cogenerated.
- Part 3 constructs an explicit commutative F_2-algebra expRing (realized on Nat x Nat
  via carryless multiplication and bit-shifted pairing, modeling the truncated monoid
  algebra of [(0,0), (1,0)] in Z x Z_lex over F_2) whose regular module is cyclic
  (finitely generated) and has an essential simple ideal (hence finitely cogenerated)
  yet admits an infinite strictly descending chain of ideals (hence is not of finite
  length), showing that Condition (C) fails in general even for commutative rings.
-/

namespace OMA.S_mo_400656

structure RawRing where
  car : Type
  zero : car
  one : car
  add : car → car → car
  neg : car → car
  mul : car → car → car

structure IsRing (R : RawRing) : Prop where
  add_assoc : ∀ a b c : R.car, R.add (R.add a b) c = R.add a (R.add b c)
  zero_add : ∀ a : R.car, R.add R.zero a = a
  add_neg : ∀ a : R.car, R.add a (R.neg a) = R.zero
  add_comm : ∀ a b : R.car, R.add a b = R.add b a
  mul_assoc : ∀ a b c : R.car, R.mul (R.mul a b) c = R.mul a (R.mul b c)
  one_mul : ∀ a : R.car, R.mul R.one a = a
  mul_one : ∀ a : R.car, R.mul a R.one = a
  left_distrib : ∀ a b c : R.car, R.mul a (R.add b c) = R.add (R.mul a b) (R.mul a c)
  right_distrib : ∀ a b c : R.car, R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)

structure RawMod (R : RawRing) where
  car : Type
  zero : car
  add : car → car → car
  neg : car → car
  smul : R.car → car → car

structure IsMod {R : RawRing} (M : RawMod R) : Prop where
  add_assoc : ∀ x y z : M.car, M.add (M.add x y) z = M.add x (M.add y z)
  zero_add : ∀ x : M.car, M.add M.zero x = x
  add_neg : ∀ x : M.car, M.add x (M.neg x) = M.zero
  add_comm : ∀ x y : M.car, M.add x y = M.add y x
  smul_add : ∀ (r : R.car) (x y : M.car), M.smul r (M.add x y) = M.add (M.smul r x) (M.smul r y)
  add_smul : ∀ (r s : R.car) (x : M.car), M.smul (R.add r s) x = M.add (M.smul r x) (M.smul s x)
  mul_smul : ∀ (r s : R.car) (x : M.car), M.smul (R.mul r s) x = M.smul r (M.smul s x)
  one_smul : ∀ x : M.car, M.smul R.one x = x

structure IsLinMap {R : RawRing} (M N : RawMod R) (f : M.car → N.car) : Prop where
  map_add : ∀ x y : M.car, f (M.add x y) = N.add (f x) (f y)
  map_smul : ∀ (r : R.car) (x : M.car), f (M.smul r x) = N.smul r (f x)

structure IsSubmod {R : RawRing} (M : RawMod R) (A : M.car → Prop) : Prop where
  zero_mem : A M.zero
  add_mem : ∀ {x y : M.car}, A x → A y → A (M.add x y)
  neg_mem : ∀ {x : M.car}, A x → A (M.neg x)
  smul_mem : ∀ (r : R.car) {x : M.car}, A x → A (M.smul r x)

def subLe {R : RawRing} {M : RawMod R} (A B : M.car → Prop) : Prop :=
  ∀ x : M.car, A x → B x

def subLt {R : RawRing} {M : RawMod R} (A B : M.car → Prop) : Prop :=
  subLe A B ∧ ∃ x : M.car, B x ∧ ¬ A x

def subEq {R : RawRing} {M : RawMod R} (A B : M.car → Prop) : Prop :=
  subLe A B ∧ subLe B A

abbrev botSub {R : RawRing} (M : RawMod R) : M.car → Prop :=
  fun x => x = M.zero

abbrev topSub {R : RawRing} (M : RawMod R) : M.car → Prop :=
  fun _ => True

def IsCover {R : RawRing} (M : RawMod R) (A B : M.car → Prop) : Prop :=
  IsSubmod M A ∧ IsSubmod M B ∧ subLt A B ∧
  ∀ C : M.car → Prop, IsSubmod M C → subLe A C → subLe C B → subEq C A ∨ subEq C B

def IsSimpleSub {R : RawRing} (M : RawMod R) (S : M.car → Prop) : Prop :=
  IsCover M (botSub M) S

def IsEssential {R : RawRing} (M : RawMod R) (S : M.car → Prop) : Prop :=
  IsSubmod M S ∧
  ∀ T : M.car → Prop, IsSubmod M T →
    (∀ x : M.car, S x → T x → x = M.zero) → ∀ x : M.car, T x → x = M.zero

inductive InSpan {R : RawRing} {M : RawMod R} : List M.car → M.car → Prop where
  | zero (L : List M.car) : InSpan L M.zero
  | cons {g : M.car} {L : List M.car} {x : M.car} (r : R.car) :
      InSpan L x → InSpan (g :: L) (M.add (M.smul r g) x)

def FinGenSub {R : RawRing} (M : RawMod R) (A : M.car → Prop) : Prop :=
  IsSubmod M A ∧ ∃ L : List M.car, (∀ g ∈ L, A g) ∧ ∀ x : M.car, A x → InSpan L x

def FinGen {R : RawRing} (M : RawMod R) : Prop :=
  ∃ L : List M.car, ∀ x : M.car, InSpan L x

def FinCogen {R : RawRing} (M : RawMod R) : Prop :=
  ∀ {ι : Type} (F : ι → (M.car → Prop)),
    (∀ i : ι, IsSubmod M (F i)) →
    (∀ x : M.car, (∀ i : ι, F i x) → x = M.zero) →
    ∃ L : List ι, ∀ x : M.car, (∀ i ∈ L, F i x) → x = M.zero

inductive HasFiniteLengthSub {R : RawRing} (M : RawMod R) : (M.car → Prop) → Prop where
  | bot : HasFiniteLengthSub M (botSub M)
  | step {A B : M.car → Prop} :
      HasFiniteLengthSub M A → IsCover M A B → HasFiniteLengthSub M B

def HasFiniteLength {R : RawRing} (M : RawMod R) : Prop :=
  HasFiniteLengthSub M (topSub M)

def IsLocallyFinite {R : RawRing} (M : RawMod R) : Prop :=
  ∀ A : M.car → Prop, FinGenSub M A → HasFiniteLengthSub M A

def SatisfiesConditionC (R : RawRing) : Prop :=
  ∀ M : RawMod R, IsMod M → FinGen M → FinCogen M → HasFiniteLength M

abbrev selfMod (R : RawRing) : RawMod R where
  car := R.car
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul

abbrev unitModZero (R : RawRing) : RawMod R where
  car := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  smul _ _ := PUnit.unit

abbrev prodMod {R : RawRing} (M N : RawMod R) : RawMod R where
  car := M.car × N.car
  zero := (M.zero, N.zero)
  add x y := (M.add x.1 y.1, N.add x.2 y.2)
  neg x := (M.neg x.1, N.neg x.2)
  smul r x := (M.smul r x.1, N.smul r x.2)

def prodListMod {R : RawRing} : List (RawMod R) → RawMod R
  | [] => unitModZero R
  | M :: Ms => prodMod M (prodListMod Ms)

/-! ## Concrete rings for positive and negative witnesses -/

abbrev f2Ring : RawRing where
  car := Bool
  zero := false
  one := true
  add := xor
  neg x := x
  mul := and

abbrev intRing : RawRing where
  car := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul

/-!
## Counterexample ring: truncated monoid F_2-algebra on Nat x Nat

An element (a, b) : Nat x Nat represents the F_2-linear combination
  sum_{i : testBit a i} x^{lo i} + sum_{j : testBit b j} x^{hi j}
with truncated multiplication lo i + lo j = lo (i + j), lo i + hi j = hi (j - i)
for i <= j (and 0 otherwise), hi i + hi j = 0.
-/

def clmul : Nat → Nat → Nat
  | 0, _ => 0
  | a + 1, c =>
    let rest := clmul ((a + 1) / 2) (c * 2)
    if (a + 1) % 2 = 1 then rest ^^^ c else rest

def loHiMul : Nat → Nat → Nat
  | 0, _ => 0
  | a + 1, d =>
    let rest := loHiMul ((a + 1) / 2) (d / 2)
    if (a + 1) % 2 = 1 then rest ^^^ d else rest

abbrev expRing : RawRing where
  car := Nat × Nat
  zero := (0, 0)
  one := (1, 0)
  add x y := (x.1 ^^^ y.1, x.2 ^^^ y.2)
  neg x := x
  mul x y := (clmul x.1 y.1, loHiMul x.1 y.2 ^^^ loHiMul y.1 x.2)

/-! ## Main Theorem Statement -/

def part1_general_theory : Prop :=
  ∀ (R : RawRing), IsRing R →
    (∀ (M : RawMod R), IsMod M → HasFiniteLength M →
      FinGen M ∧ FinCogen M ∧
      ¬ ∃ f : Nat → (M.car → Prop),
          (∀ k : Nat, IsSubmod M (f k)) ∧ ∀ k : Nat, subLt (f (k + 1)) (f k)) ∧
    (∀ (M : RawMod R) (S : M.car → Prop),
      IsMod M → IsSimpleSub M S → IsEssential M S → FinCogen M) ∧
    (SatisfiesConditionC R →
      ∀ (E : RawMod R) (S : E.car → Prop),
        IsMod E → IsSimpleSub E S → IsEssential E S → IsLocallyFinite E) ∧
    (∀ (Es : List (RawMod R)),
      (∀ E ∈ Es, IsMod E ∧ IsLocallyFinite E) →
      ∀ (M : RawMod R) (f : M.car → (prodListMod Es).car),
        IsMod M →
        IsLinMap M (prodListMod Es) f →
        (∀ x : M.car, f x = (prodListMod Es).zero → x = M.zero) →
        FinGen M → HasFiniteLength M)

def part2_positive_witnesses : Prop :=
  (IsRing f2Ring ∧ SatisfiesConditionC f2Ring) ∧
  (IsRing intRing ∧ FinGen (selfMod intRing) ∧ ¬ FinCogen (selfMod intRing))

def part3_counterexample : Prop :=
  IsRing expRing ∧
  (∀ a b : expRing.car, expRing.mul a b = expRing.mul b a) ∧
  FinGen (selfMod expRing) ∧
  FinCogen (selfMod expRing) ∧
  ¬ HasFiniteLength (selfMod expRing) ∧
  ¬ SatisfiesConditionC expRing

theorem main :
    part1_general_theory ∧ part2_positive_witnesses ∧ part3_counterexample := by
  sorry

end OMA.S_mo_400656
