import Mathlib

/-!
# Exact query complexity of the economy SVD

MathOverflow question by AspiringMat, CC BY-SA 4.0.
Source: https://mathoverflow.net/questions/420754
License: https://creativecommons.org/licenses/by-sa/4.0/
Credit: @thomasharvey94

Lean formalization of the deterministic result recorded by davidNbreslauer on
the project desk, adapting Halikias–Townsend, Lemma 2.4 (arXiv:2212.09841).
The desk note by nickpon cites Musco–Ramesh for a randomized lower bound
(DOI:10.4230/LIPIcs.ESA.2026.85).

The two column-index blocks have sizes n and p, so the matrix has n rows
and m=n+p columns. Either kind of matrix-vector product costs one query.
All other computation is free in this exact real oracle model. A strategy
can use the complete earlier answers to decide which query to ask next.
Early termination can be padded with zero queries.
-/

namespace OMA.S_mo_420754
open Matrix

abbrev Col (n p : ℕ) := Fin n ⊕ Fin p
abbrev Wide (n p : ℕ) := Matrix (Fin n) (Col n p) ℝ
abbrev Request (n p : ℕ) := (Col n p → ℝ) ⊕ (Fin n → ℝ)
abbrev Answer (n p : ℕ) := (Fin n → ℝ) ⊕ (Col n p → ℝ)
abbrev Strategy (n p : ℕ) := (t : ℕ) → (Fin t → Answer n p) → Request n p

def reply {n p : ℕ} (A : Wide n p) : Request n p → Answer n p
  | .inl x => .inl (A.mulVec x)
  | .inr y => .inr (A.transpose.mulVec y)

def transcript {n p : ℕ} (A : Wide n p) (s : Strategy n p) :
    (t : ℕ) → Fin t → Answer n p
  | 0 => Fin.elim0
  | t+1 => Fin.snoc (transcript A s t) (reply A (s t (transcript A s t)))

structure Factors (n p : ℕ) where
  left : Matrix (Fin n) (Fin n) ℝ
  values : Fin n → ℝ
  rightT : Wide n p

def Factors.valid {n p : ℕ} (f : Factors n p) (A : Wide n p) : Prop :=
  f.left.transpose * f.left = 1 ∧ f.rightT * f.rightT.transpose = 1 ∧
  (∀ i, 0 < f.values i) ∧ f.left * diagonal f.values * f.rightT = A

def solves (n p k : ℕ) : Prop :=
  ∃ (s : Strategy n p) (out : (Fin k → Answer n p) → Factors n p),
    ∀ A : Wide n p, A.rank = n → (out (transcript A s k)).valid A

theorem main : ∀ n p : ℕ, solves n p n ∧ ∀ k < n, ¬solves n p k := by
  sorry

end OMA.S_mo_420754
