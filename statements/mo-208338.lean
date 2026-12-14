import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_208338

/-- A Hájek BL-algebra: a bounded commutative integral residuated lattice
    satisfying divisibility (`meet x y = mul x (imp x y)`) and
    prelinearity (`join (imp x y) (imp y x) = top`). -/
structure BLAlgebra where
  carrier : Type
  le : carrier → carrier → Prop
  meet : carrier → carrier → carrier
  join : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  imp : carrier → carrier → carrier
  bot : carrier
  top : carrier
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  bot_le : ∀ x, le bot x
  le_top : ∀ x, le x top
  meet_le_left : ∀ x y, le (meet x y) x
  meet_le_right : ∀ x y, le (meet x y) y
  le_meet : ∀ {x y z}, le z x → le z y → le z (meet x y)
  le_join_left : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_le : ∀ {x y z}, le x z → le y z → le (join x y) z
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  mul_top : ∀ x, mul x top = x
  residuation : ∀ x y z, le (mul x y) z ↔ le x (imp y z)
  divisibility : ∀ x y, meet x y = mul x (imp x y)
  prelinearity : ∀ x y, join (imp x y) (imp y x) = top

/-- Derived negation in a BL-algebra: `¬x := x → 0`. -/
def BLAlgebra.neg (L : BLAlgebra) (x : L.carrier) : L.carrier :=
  L.imp x L.bot

/-- Derived strong disjunction (Łukasiewicz sum) in a BL-algebra: `x ⊕ y := ¬(¬x * ¬y)`. -/
def BLAlgebra.oplus (L : BLAlgebra) (x y : L.carrier) : L.carrier :=
  L.neg (L.mul (L.neg x) (L.neg y))

/-- Iterated strong conjunction `x^n` in a BL-algebra. -/
def BLAlgebra.iterMul (L : BLAlgebra) : Nat → L.carrier → L.carrier
  | 0, _ => L.top
  | n + 1, x => L.mul x (L.iterMul n x)

/-- Iterated strong disjunction `n · x` in a BL-algebra. -/
def BLAlgebra.iterOplus (L : BLAlgebra) : Nat → L.carrier → L.carrier
  | 0, _ => L.bot
  | n + 1, x => L.oplus x (L.iterOplus n x)

/-- Propositional formulas of Basic Logic (BL) over countably many variables `Nat`. -/
inductive BLForm : Type
  | var : Nat → BLForm
  | bot : BLForm
  | mul : BLForm → BLForm → BLForm
  | imp : BLForm → BLForm → BLForm

/-- Evaluation of a BL-formula in a BL-algebra `L` under a valuation `v : Nat → L.carrier`. -/
def evalBL (L : BLAlgebra) (v : Nat → L.carrier) : BLForm → L.carrier
  | BLForm.var k => v k
  | BLForm.bot => L.bot
  | BLForm.mul φ ψ => L.mul (evalBL L v φ) (evalBL L v ψ)
  | BLForm.imp φ ψ => L.imp (evalBL L v φ) (evalBL L v ψ)

/-- Semantic consequence `Γ ⊨_L φ` in a BL-algebra `L`: every valuation making all
    formulas in `Γ` take value `top` also makes `φ` take value `top`. -/
def EntailsBL (L : BLAlgebra) (Γ : BLForm → Prop) (φ : BLForm) : Prop :=
  ∀ v : Nat → L.carrier, (∀ ψ, Γ ψ → evalBL L v ψ = L.top) → evalBL L v φ = L.top

/-- Classical compactness (finitarity of semantic consequence) for a BL-algebra `L`:
    every entailment `Γ ⊨_L φ` is witnessed by a finite list of premises from `Γ`. -/
def IsCompactBL (L : BLAlgebra) : Prop :=
  ∀ (Γ : BLForm → Prop) (φ : BLForm),
    EntailsBL L Γ φ →
    ∃ Δ : List BLForm, (∀ ψ, ψ ∈ Δ → Γ ψ) ∧ EntailsBL L (fun ψ => ψ ∈ Δ) φ

/-- A BL-algebra is Boolean iff every element satisfies `x ∨ ¬x = 1`. -/
def IsBooleanBL (L : BLAlgebra) : Prop :=
  ∀ x : L.carrier, L.join x (L.neg x) = L.top

/-- A BL-algebra is a Gödel algebra iff strong conjunction is idempotent (`x * x = x`). -/
def IsGodelBL (L : BLAlgebra) : Prop :=
  ∀ x : L.carrier, L.mul x x = x

/-- A BL-algebra is a BL-chain (linearly ordered). -/
def IsLinearBL (L : BLAlgebra) : Prop :=
  ∀ x y : L.carrier, L.le x y ∨ L.le y x

/-- A BL-algebra is involutive (an MV-algebra) iff `¬¬x = x` for all `x`. -/
def IsInvolutiveBL (L : BLAlgebra) : Prop :=
  ∀ x : L.carrier, L.neg (L.neg x) = x

/-- Well-foundedness below `top`: no infinite strictly descending chain below `top`. -/
def NoInfDescBelowTop (L : BLAlgebra) : Prop :=
  ∀ f : Nat → L.carrier,
    f 0 ≠ L.top →
    (∀ n, L.le (f (n + 1)) (f n) ∧ f (n + 1) ≠ f n) →
    False

/-- Arbitrarily long finite strictly descending chains below `top`. -/
def HasArbLongDescBelowTop (L : BLAlgebra) : Prop :=
  ∀ N : Nat, ∃ f : Nat → L.carrier,
    f 0 ≠ L.top ∧
    (∀ n, L.le (f (n + 1)) (f n)) ∧
    (∀ n, n < N → f (n + 1) ≠ f n)

/-- Archimedean MV condition: every nonzero element reaches `top` under `iterOplus`. -/
def IsArchimedeanMV (L : BLAlgebra) : Prop :=
  ∀ x : L.carrier, x ≠ L.bot → ∃ n : Nat, L.iterOplus n x = L.top

/-- Arbitrarily small positive elements for MV-algebras: for every `n`, some `x ≠ 0`
    satisfies `x ≤ ¬(n · x)`. -/
def HasArbSmallMV (L : BLAlgebra) : Prop :=
  ∀ n : Nat, ∃ x : L.carrier, x ≠ L.bot ∧ L.le x (L.neg (L.iterOplus n x))

/-- Archimedean multiplicative condition: if `x ≠ top` and `y ≤ x^n` for all `n`, then `y = bot`. -/
def IsArchimedeanProd (L : BLAlgebra) : Prop :=
  ∀ x y : L.carrier, x ≠ L.top → (∀ n : Nat, L.le y (L.iterMul n x)) → y = L.bot

/-- Non-nilpotent sub-top elements: for every `n`, there exist `x ≠ top` and `y` with
    `¬y = bot` and `y ≤ x^n`. -/
def HasNonNilpSubTop (L : BLAlgebra) : Prop :=
  ∀ n : Nat, ∃ x y : L.carrier, x ≠ L.top ∧ L.neg y = L.bot ∧ L.le y (L.iterMul n x)

/-- The canonical 2-element Boolean BL-algebra on `Bool`. -/
def boolBL : BLAlgebra where
  carrier := Bool
  le := fun a b => a = false ∨ b = true
  meet := and
  join := or
  mul := and
  imp := fun a b => !a || b
  bot := false
  top := true
  le_refl := fun a => by cases a <;> simp
  le_trans := fun {a b c} h1 h2 => by cases a <;> cases b <;> cases c <;> simp at h1 h2 ⊢
  le_antisymm := fun {a b} h1 h2 => by cases a <;> cases b <;> simp at h1 h2 ⊢
  bot_le := fun _ => Or.inl rfl
  le_top := fun _ => Or.inr rfl
  meet_le_left := fun a b => by cases a <;> cases b <;> simp
  meet_le_right := fun a b => by cases a <;> cases b <;> simp
  le_meet := fun {a b c} h1 h2 => by cases a <;> cases b <;> cases c <;> simp at h1 h2 ⊢
  le_join_left := fun a b => by cases a <;> cases b <;> simp
  le_join_right := fun a b => by cases a <;> cases b <;> simp
  join_le := fun {a b c} h1 h2 => by cases a <;> cases b <;> cases c <;> simp at h1 h2 ⊢
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  mul_top := fun a => by cases a <;> rfl
  residuation := fun a b c => by cases a <;> cases b <;> cases c <;> simp
  divisibility := fun a b => by cases a <;> cases b <;> rfl
  prelinearity := fun a b => by cases a <;> cases b <;> rfl

/-- Classification and obstruction theorems for compactness in BL-algebras (mo-208338):
    1. Every finite BL-algebra is compact for countable-variable propositional BL-logic.
    2. Every nontrivial Boolean BL-algebra (finite or infinite) has the exact same
       semantic consequence relation as `boolBL` and is therefore compact.
    3. Every well-founded Gödel BL-chain with arbitrarily long finite descending chains
       below `top` fails compactness, and such an infinite Gödel BL-chain exists.
    4. Every Archimedean MV-algebra with arbitrarily small positive elements fails
       compactness, and every Archimedean product-type BL-algebra with non-nilpotent
       sub-top elements fails compactness; both families are non-empty.
    5. Non-degenerate separating witnesses: there exists an infinite compact Boolean
       BL-algebra (so finiteness is not necessary) and a finite non-Boolean compact
       BL-algebra (so the Boolean law is not necessary). -/
theorem main :
    -- Part 1: Every finite BL-algebra is compact
    (∀ (L : BLAlgebra) (n : Nat), 1 ≤ n → (Fin n ≃ L.carrier) → IsCompactBL L) ∧
    -- Part 2: Every nontrivial Boolean BL-algebra agrees with boolBL and is compact
    (∀ (L : BLAlgebra),
      L.bot ≠ L.top →
      IsBooleanBL L →
      (∀ Γ φ, EntailsBL L Γ φ ↔ EntailsBL boolBL Γ φ) ∧ IsCompactBL L) ∧
    -- Part 3: Well-founded infinite Gödel BL-chains fail compactness (+ existence witness)
    ((∀ (L : BLAlgebra),
        IsGodelBL L → IsLinearBL L → NoInfDescBelowTop L → HasArbLongDescBelowTop L →
        ¬ IsCompactBL L) ∧
     (∃ L : BLAlgebra,
        IsGodelBL L ∧ IsLinearBL L ∧ NoInfDescBelowTop L ∧ HasArbLongDescBelowTop L ∧
        ¬ IsCompactBL L)) ∧
    -- Part 4: Archimedean MV & Product BL-algebras fail compactness (+ existence witnesses)
    ((∀ (L : BLAlgebra),
        IsInvolutiveBL L → IsArchimedeanMV L → HasArbSmallMV L → ¬ IsCompactBL L) ∧
     (∃ L : BLAlgebra,
        IsInvolutiveBL L ∧ IsArchimedeanMV L ∧ HasArbSmallMV L ∧ ¬ IsCompactBL L) ∧
     (∀ (L : BLAlgebra),
        IsArchimedeanProd L → HasNonNilpSubTop L → ¬ IsCompactBL L) ∧
     (∃ L : BLAlgebra,
        IsArchimedeanProd L ∧ HasNonNilpSubTop L ∧ ¬ IsCompactBL L)) ∧
    -- Part 5: Non-degenerate separating witnesses (infinite compact Boolean; finite non-Boolean compact)
    ((∃ (L : BLAlgebra) (inj : Nat → L.carrier),
        Function.Injective inj ∧ L.bot ≠ L.top ∧ IsBooleanBL L ∧ IsCompactBL L) ∧
     (∃ (L : BLAlgebra) (n : Nat) (_ : 1 ≤ n) (_ : Fin n ≃ L.carrier),
        ¬ IsBooleanBL L ∧ IsCompactBL L)) := by
  sorry

end OMA.S_mo_208338
