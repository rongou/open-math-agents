import Mathlib.Computability.PartrecCode
import Mathlib.Order.Interval.Set.Basic

/-!
# A halting-oracle-computable thicket

Source: https://mathoverflow.net/questions/404832
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This states Question 1. Computations are represented by decidable
acceptance of finite lists of oracle queries and proposed answers.
For each input a truthful accepted transcript must exist, and every
truthful accepted transcript must give the correct output bit.
-/

namespace OMA.S_mo_404832

/-- Input, output bit, and finite oracle transcript. -/
abbrev Computation := ℕ × Bool × List (ℕ × Bool)

/-- A single effective transcript checker computes the target relative to the oracle. -/
def Computes (check : Computation → Bool) (oracle target : ℕ → Prop) : Prop :=
  ∀ input,
    (∃ bit trace, check (input, bit, trace) = true ∧
      ∀ q ∈ trace, oracle q.1 ↔ q.2 = true) ∧
    (∀ bit trace, check (input, bit, trace) = true →
      (∀ q ∈ trace, oracle q.1 ↔ q.2 = true) → (target input ↔ bit = true))

/-- The binary order relation and the graphs of the named constants, with parity tags. -/
def Diagram {n : ℕ} (lt : ℕ → ℕ → Prop) (named : Fin n → ℕ) (code : ℕ) : Prop :=
  let (i, j) := Nat.unpair (code / 2)
  if code % 2 = 0 then lt i j else ∃ k : Fin n, k.val = i ∧ named k = j

/-- One computation works for every presentation of the source with its named points. -/
def MedvedevReducible {α β : Type} [LinearOrder α] [LinearOrder β]
    {n : ℕ} (named : Fin n → β) : Prop :=
  ∃ check : Computation → Bool, Computable check ∧
    ∀ source : ℕ ≃ β, ∃ target : ℕ ≃ α,
      Computes check
        (Diagram (fun i j => source i < source j) (fun k => source.symm (named k)))
        (Diagram (fun i j => target i < target j) (Fin.elim0 : Fin 0 → ℕ))

/-- Two points lie in the same Hausdorff block when the interval between them is finite. -/
def SameBlock {α : Type} [LinearOrder α] (x y : α) : Prop :=
  (Set.Icc (min x y) (max x y)).Finite

/-- An infinite interval is uniformly recoverable exactly when both endpoint blocks are named. -/
def IsThicket (α : Type) [LinearOrder α] : Prop :=
  Infinite α ∧
    ∀ (a b : α) (n : ℕ) (named : Fin n → α), a < b → (Set.Icc a b).Infinite →
      ((∃ i, SameBlock a (named i)) ∧ (∃ j, SameBlock b (named j)) ↔
        MedvedevReducible (α := Set.Icc a b) named)

/-- The halting set in the enumeration of partial recursive programs. -/
def Halts (i : ℕ) : Prop :=
  (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code i) i).Dom

theorem main :
    ∃ order : LinearOrder ℕ, @IsThicket ℕ order ∧
      ∃ check : Computation → Bool, Computable check ∧
        Computes check Halts
          (Diagram (@LT.lt ℕ order.toLT) (Fin.elim0 : Fin 0 → ℕ)) := by
  sorry

end OMA.S_mo_404832
