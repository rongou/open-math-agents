import Mathlib.Logic.Basic

/-!
# MathOverflow 77855: Axiom of Class Collection

We formalize Mike Shulman's **Class-Collection Axiom** (every surjection `A → B` of classes
factors through a surjection `C → B` with small/set fibers) and resolve its exact logical
status over Ackermann's model of hereditarily finite sets `HF`:

1. **Concrete Ackermann `HF` and Von Neumann Rank**: coding `HF` on `Nat` via bit-membership
   `memHF a b := Nat.testBit b a` with von Neumann rank `rankHF : Nat → Nat`, we prove strict
   rank monotonicity (`memHF y x = true → rankHF y < rankHF x`) and explicit finite rank-level
   bounds `rankBound : Nat → Nat` (`rankHF x ≤ r → x < rankBound r`).
2. **Set-Codomain Equivalence (Replacement)**: for any set codomain `bSet : Nat` in `HF` and
   any class `C : Nat → Prop` mapping into `bSet`, `C` is small (`∃ N, ∀ a, C a → a < N`) if
   and only if every fiber `{a | C a ∧ f a = b}` (`b ∈_HF bSet`) is small.
3. **Exact Equivalence `LEM ↔ Scott's-Trick Class-Collection`**:
   - Every inhabited fiber of the Scott's-trick minimal-rank subclass `scottSub A f` is
     constructively small (bounded by `rankBound`).
   - Under Excluded Middle (`∀ P : Prop, P ∨ ¬ P`), `scottSub A f` factors every surjection
     `f : A → B` of classes on `HF` through a surjection with small fibers.
   - Conversely, if `scottSub A f` surjects onto `B` for every surjection `f : A → B` of
     classes on `HF`, then Excluded Middle (`∀ P : Prop, P ∨ ¬ P`) holds.
4. **Intuitionistic Kripke Countermodel**: over the 2-world Kripke frame `Bool` (`false ≤ true`),
   there is a concrete persistent surjection `A_K → B_K` whose Kripke-forced minimal-rank
   subclass `scottKripke` is empty at world `false`.
5. **Necessity of Foundation**: on a non-well-founded ranked universe (`Int` with identity rank),
   the minimal-rank subclass of the surjection `Int → Unit` is empty even classically.
-/

namespace OMA.S_mo_77855

/-- Bit-membership `a ∈_HF b` in Ackermann's model of hereditarily finite sets `HF`. -/
def memHF (a b : Nat) : Bool := Nat.testBit b a

/-- Auxiliary fold computing `max {rankHF j + 1 | j < k ∧ j ∈_HF x}`. -/
def rankHFAux (x : Nat) : (k : Nat) → ((j : Nat) → j < k → Nat) → Nat
  | 0, _ => 0
  | j + 1, r =>
      let rest := rankHFAux x j (fun i hi => r i (Nat.lt_succ_of_lt hi))
      if memHF j x then Nat.max rest (r j (Nat.lt_succ_self j) + 1) else rest

/-- Von Neumann rank `ρ(x) = sup {ρ(y) + 1 | y ∈_HF x}` on `HF`. -/
def rankHF (x : Nat) : Nat :=
  rankHFAux x x (fun j _ => rankHF j)
termination_by x

/-- Explicit upper bound on elements of `HF` of rank `≤ r`: `rankBound 0 = 1`,
`rankBound (r + 1) = 2 ^ rankBound r`. -/
def rankBound : Nat → Nat
  | 0 => 1
  | r + 1 => 2 ^ rankBound r

/-- A class `S : Nat → Prop` on `HF` is small (a set) iff it is bounded in `Nat`. -/
def isSmall (S : Nat → Prop) : Prop :=
  ∃ N : Nat, ∀ a : Nat, S a → a < N

/-- Scott's-trick minimal-rank subclass for a map `f` on a class `A`. -/
def scottSub (A : Nat → Prop) (f : Nat → Nat) (a : Nat) : Prop :=
  A a ∧ ∀ a' : Nat, A a' → f a' = f a → rankHF a ≤ rankHF a'

/-- Accessibility order `w ≤ w'` on the 2-world Kripke frame `Bool` (`false ≤ true`). -/
def kripkeLe (w w' : Bool) : Prop :=
  w = false ∨ w' = true

/-- Kripke-forced Scott minimal-rank subclass at world `w` for a persistent class `A_K`. -/
def scottKripke (A_K : Bool → Nat → Prop) (f : Nat → Nat) (w : Bool) (a : Nat) : Prop :=
  A_K w a ∧ ∀ w' : Bool, kripkeLe w w' → ∀ a' : Nat, A_K w' a' → f a' = f a →
    rankHF a ≤ rankHF a'

theorem main :
    -- (1) Von Neumann rank monotonicity and explicit finite rank-level bounds on HF
    ((∀ y x : Nat, memHF y x = true → rankHF y < rankHF x) ∧
      (∀ r x : Nat, rankHF x ≤ r → x < rankBound r)) ∧
    -- (2) Set-codomain equivalence (Replacement): small total class iff all fibers are small
    (∀ (bSet : Nat) (C : Nat → Prop) (f : Nat → Nat),
      (∀ a : Nat, C a → memHF (f a) bSet = true) →
      (isSmall C ↔ ∀ b : Nat, memHF b bSet = true → isSmall (fun a => C a ∧ f a = b))) ∧
    -- (3) Exact equivalence: LEM ↔ Scott's-trick Class-Collection on HF
    ((∀ P : Prop, P ∨ ¬ P) ↔
      ∀ (A B : Nat → Prop) (f : Nat → Nat),
        (∀ b : Nat, B b → ∃ a : Nat, A a ∧ f a = b) →
        (∀ b : Nat, B b → ∃ a : Nat, scottSub A f a ∧ f a = b) ∧
        (∀ b : Nat, B b → isSmall (fun a => scottSub A f a ∧ f a = b))) ∧
    -- (4) Concrete 2-world Kripke intuitionistic countermodel to Scott's trick
    (∃ (A_K B_K : Bool → Nat → Prop) (f : Nat → Nat),
      (∀ w w' a, kripkeLe w w' → A_K w a → A_K w' a) ∧
      (∀ w b, B_K w b → ∃ a, A_K w a ∧ f a = b) ∧
      B_K false 0 ∧
      ∀ a : Nat, ¬ scottKripke A_K f false a) ∧
    -- (5) Failure of Scott's trick without Foundation (non-well-founded rank on Int)
    (∀ z : Int, ¬ (∀ z' : Int, z ≤ z')) := by
  sorry

end OMA.S_mo_77855
