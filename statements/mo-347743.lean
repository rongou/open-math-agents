import Mathlib.Order.Basic

/-!
# MathOverflow 347743: Equivalence of ω²-transfinite induction and Π₁-induction

Formalizes Fedor Pakhomov's resolution (Comment [2]) of the apparent contradiction in
MathOverflow question 347743 between `|PRA| = ω^ω` and Beckmann's `ω^2` bound for
`Δ_0`-transfinite induction: over any discrete linear order with bottom `0` and successor `succ`
(representing a possibly nonstandard model `M` of weak arithmetic) and any class `C` of binary
predicates on `M` (representing `Δ_0`-definable relations, closed under bounded prefix
quantification and coordinate-independent predicates):

1. `C`-transfinite induction along `ω²` (the lexicographic order on `M × M`) is equivalent to
   the conjunction of `C`-strong induction on `M` and `Π₁(C)`-induction on `M` (ordinary
   induction for predicates of the form `a ↦ ∀ b, R a b` with `R ∈ C`).
2. The equivalence is non-vacuous: there exists a discrete linear order with bottom and
   successor (namely `ℕ ⊕ ℤ`) on which both `TI(ω²)` and `Π₁`-induction fail.

Credit: @yhay81
-/

namespace OMA.S_mo_347743

/-- A discrete linear order with least element `zero` and successor `succ`
(abstraction of a possibly nonstandard model of weak arithmetic). -/
structure DiscreteOrder : Type 1 where
  carrier : Type
  instLinearOrder : LinearOrder carrier
  zero : carrier
  succ : carrier → carrier
  zero_le : ∀ x, instLinearOrder.le zero x
  lt_succ : ∀ x, instLinearOrder.lt x (succ x)
  lt_succ_iff : ∀ x y, instLinearOrder.lt x (succ y) ↔ instLinearOrder.le x y
  zero_or_succ : ∀ x, x = zero ∨ ∃ y, x = succ y

/-- Lexicographic strict order on `M × M` (order type `ω²` when `M = ℕ`). -/
def LexLT (M : DiscreteOrder) (p q : M.carrier × M.carrier) : Prop :=
  M.instLinearOrder.lt p.1 q.1 ∨ (p.1 = q.1 ∧ M.instLinearOrder.lt p.2 q.2)

/-- Transfinite induction on `(M × M, LexLT)` for a binary predicate `R`. -/
def TI_omega2 (M : DiscreteOrder) (R : M.carrier → M.carrier → Prop) : Prop :=
  (∀ a b, (∀ a' b', LexLT M (a', b') (a, b) → R a' b') → R a b) → ∀ a b, R a b

/-- Strong induction on `M` for a unary predicate `P`. -/
def StrongInd (M : DiscreteOrder) (P : M.carrier → Prop) : Prop :=
  (∀ x, (∀ y, M.instLinearOrder.lt y x → P y) → P x) → ∀ x, P x

/-- Ordinary (zero / successor) induction on `M` for a unary predicate `P`. -/
def OrdInd (M : DiscreteOrder) (P : M.carrier → Prop) : Prop :=
  P M.zero → (∀ x, P x → P (M.succ x)) → ∀ x, P x

/-- Closure conditions on a class `C` of binary predicates (satisfied by `Δ₀`-definable
relations with parameters): closure under bounded prefix quantification in the first
coordinate and under fixing the first coordinate to a parameter. -/
def IsDelta0Closed (M : DiscreteOrder) (C : Set (M.carrier → M.carrier → Prop)) : Prop :=
  (∀ R ∈ C, (fun a b => ∀ a', M.instLinearOrder.le a' a → R a' b) ∈ C) ∧
  (∀ R ∈ C, ∀ a, (fun _ b => R a b) ∈ C)

theorem main :
    (∀ (M : DiscreteOrder) (C : Set (M.carrier → M.carrier → Prop)),
      IsDelta0Closed M C →
      ((∀ R ∈ C, TI_omega2 M R) ↔
        (∀ R ∈ C, ∀ a, StrongInd M (fun b => R a b)) ∧
        (∀ R ∈ C, OrdInd M (fun a => ∀ b, R a b)))) ∧
    (∃ (M : DiscreteOrder) (R : M.carrier → M.carrier → Prop),
      ¬ TI_omega2 M R ∧ ¬ OrdInd M (fun a => ∀ b, R a b)) := by
  sorry

end OMA.S_mo_347743
