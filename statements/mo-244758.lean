import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Persistent correlation in a hierarchical random walk

Source: https://mathoverflow.net/questions/244758

A child is a two-step integer random walk started at zero. Its two increments
have independent fair magnitudes in {1,2}, with the sign of the parent
position. The first top-layer position is a fair sign. The sign is inherited
at every descendant slot, so two distinct final increments in the first
branch retain correlation 9/10 at arbitrary separation. The independent
fair-sign model is also admitted and has zero cross covariance.
-/

open Finset
open scoped BigOperators

namespace OMA.S_mo_244758

def sign (s : Bool) : ℤ := if s then 1 else -1

def increment (s freshCoin : Bool) : ℤ :=
  sign s * if freshCoin then 2 else 1

/-- Start a child walk from zero and sample its two fresh increments.
The parameter is the sign of the parent position. -/
def childPosition (x : ℤ) (slot firstCoin secondCoin : Bool) : ℤ :=
  let s := decide (0 < x)
  let first := increment s firstCoin
  if slot then first + increment s secondCoin else first

/-- Along a path, each triple specifies the slot visited and the two
independent coins of that prefix's child walk. -/
def descendant : ℤ → List (Bool × Bool × Bool) → ℤ
  | x, [] => x
  | x, (slot, firstCoin, secondCoin) :: more =>
      descendant (childPosition x slot firstCoin secondCoin) more

/-- Lexicographic slot paths for a block of the concatenated final layer. -/
def slotPaths : ℕ → List (List Bool)
  | 0 => [[]]
  | depth + 1 =>
      (slotPaths depth).map (List.cons false) ++ (slotPaths depth).map (List.cons true)

/-- For a global table of two coins per prefix, extract the input along one path. -/
def pathInputs (coins : List Bool → Bool × Bool) (prefixPath : List Bool) :
    List Bool → List (Bool × Bool × Bool)
  | [] => []
  | slot :: rest =>
      (slot, (coins prefixPath).1, (coins prefixPath).2) ::
        pathInputs coins (prefixPath ++ [slot]) rest

/-- Two distinct descendant increments in the same top-level block use
independent fresh coins and have a common fair ancestral sign. -/
def incr (s b : Bool) : ℚ := increment s b

def pairMean (f : Bool → Bool → Bool → ℚ) : ℚ :=
  (∑ s : Bool, ∑ b : Bool, ∑ c : Bool, f s b c) / 8

theorem main :
    (∀ (path : List (Bool × Bool × Bool)) (x : ℤ), x ≠ 0 →
      descendant x path ≠ 0 ∧ decide (0 < descendant x path) = decide (0 < x)) ∧
    (∀ depth : ℕ, (slotPaths depth).length = 2 ^ depth) ∧
    (∀ left right : List (Bool × Bool × Bool), pairMean (fun s b c =>
      incr (decide (0 < descendant (sign s) left)) b *
      incr (decide (0 < descendant (sign s) right)) c) = 9 / 4) ∧
    ((pairMean (fun s b c => incr s b * incr s c) -
        pairMean (fun s b _ => incr s b) * pairMean (fun s _ c => incr s c)) /
      (pairMean (fun s b _ => incr s b ^ 2) -
        pairMean (fun s b _ => incr s b) ^ 2) = 9 / 10) ∧
    (pairMean (fun _ b _ => (sign b : ℚ)) = 0 ∧
      pairMean (fun _ _ c => (sign c : ℚ)) = 0 ∧
      pairMean (fun _ b c => (sign b : ℚ) * (sign c : ℚ)) = 0) := by
  sorry


end OMA.S_mo_244758
