import Mathlib

/-!
# Littelmann path model and RSK e and f operators

Source: https://mathoverflow.net/questions/393003

All the special paths in the question have the same root operators as their
corresponding words. In addition, a defined operator on the column reading word of a
semistandard tableau stays in the column reading words of that shape.

Lists of letters are recorded in path order, which is opposite to word order. The
letters specify the segments of the question's path and the coroot height of the
segment is its signed increment. The height changes by at most one per segment.
In consequence the Littelmann reflection replaces just the segment entering the
first negative minimum or leaving the last minimum below the endpoint. Its linear
part swaps labels i and i+1. The independent signature construction uses bracket
cancellation in path order. The tableau convention uses columns from right to left
and top to bottom in path order. This compatibility and closure are known in
type A crystal theory. See Littelmann, A plactic algebra for semisimple Lie
algebras, Advances in Mathematics (1996), linked in the comments.
-/

namespace OMA.S_mo_393003

def increment (i a : ℕ) : ℤ := if a = i then 1 else if a = i + 1 then -1 else 0

def height (i : ℕ) (w : List ℕ) (p : ℕ) : ℤ := ((w.take p).map (increment i)).sum

def stepInFirstMinimum (i : ℕ) (w : List ℕ) (p : ℕ) : Prop :=
  p < w.length ∧ height i w (p+1) < 0 ∧
    (∀ q ≤ w.length, height i w (p+1) ≤ height i w q) ∧
    (∀ q ≤ p, height i w (p+1) < height i w q)

def stepOutOfLastMinimum (i : ℕ) (w : List ℕ) (p : ℕ) : Prop :=
  p < w.length ∧
    (∀ q ≤ w.length, height i w p ≤ height i w q) ∧
    (∀ q, p < q → q ≤ w.length → height i w p < height i w q)

def signature (i : ℕ) : List (ℕ × ℕ) → List ℕ → List ℕ → List ℕ × List ℕ
  | [], positive, negative => (positive, negative)
  | (p, a) :: rest, positive, negative =>
    if a = i then signature i rest (p :: positive) negative
    else if a = i + 1 then
      match positive with
      | [] => signature i rest [] (p :: negative)
      | _ :: tail => signature i rest tail negative
    else signature i rest positive negative

def openPositions (i : ℕ) (w : List ℕ) : List ℕ × List ℕ :=
  signature i (w.zipIdx.map Prod.swap) [] []

def pathWord {μ : YoungDiagram} (T : SemistandardYoungTableau μ) : List ℕ :=
  (List.range (μ.rowLen 0)).reverse.flatMap
    (fun j => (List.range (μ.colLen j)).map (fun r => T r j))

theorem main :
    (∀ (i : ℕ) (w : List ℕ) (p : ℕ),
      (stepInFirstMinimum i w p ↔ (openPositions i w).2.head? = some p) ∧
      (stepOutOfLastMinimum i w p ↔ (openPositions i w).1.getLast? = some p)) ∧
    ∀ (μ : YoungDiagram) (T : SemistandardYoungTableau μ) (i p : ℕ),
      (stepInFirstMinimum i (pathWord T) p →
        ∃ T' : SemistandardYoungTableau μ, pathWord T' = (pathWord T).set p i) ∧
      (stepOutOfLastMinimum i (pathWord T) p →
        ∃ T' : SemistandardYoungTableau μ, pathWord T' = (pathWord T).set p (i+1)) := by
  sorry

end OMA.S_mo_393003
