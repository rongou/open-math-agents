import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Combinatorial characterizations of complex weight supports

Alex Ravsky, MathOverflow 428504. https://mathoverflow.net/questions/428504 (CC BY-SA).
The candidate family consists of nonempty even vertex sets of a complete graph. An edge
weight is complex and the sum over perfect matchings of the full vertex set must be nonzero.
A trade is a rational linear identity between integer multiplicity lists of edge multisets.
It uses no complex weights. The right side may shift matchings of any excluded vertex set.
The second assertion gives one common test order for all candidate supports on n vertices.
-/

namespace OMA.S_mo_428504
open Finset MvPolynomial
noncomputable section

abbrev Edge (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
abbrev VertexSet (n : ℕ) := Finset (Fin n)
abbrev Exponent (n : ℕ) := Edge n →₀ ℕ

def admissible (n : ℕ) : Finset (VertexSet n) :=
  univ.filter fun U => U.Nonempty ∧ Even U.card

def matchings {n : ℕ} (U : VertexSet n) : Finset (Finset (Edge n)) :=
  univ.filter fun M => ∀ i : Fin n,
    (M.filter fun e => e.val.1 = i ∨ e.val.2 = i).card = if i ∈ U then 1 else 0

def weight {n : ℕ} (w : Edge n → ℂ) (U : VertexSet n) : ℂ :=
  ∑ M ∈ matchings U, ∏ e ∈ M, w e

def realizes {n : ℕ} (S : Finset (VertexSet n)) : Prop :=
  ∃ w : Edge n → ℂ, weight w univ ≠ 0 ∧ S = (admissible n).filter (fun U => weight w U ≠ 0)

def matchingExponent {n : ℕ} (M : Finset (Edge n)) : Exponent n := ∑ e ∈ M, Finsupp.single e 1

def matchingRows {n : ℕ} (U : VertexSet n) : List (Exponent n) :=
  (matchings U).toList.map matchingExponent

/-- All ways to choose one edge multiset from each list, with repetitions retained. -/
def combine {α : Type*} [AddMonoid α] (l r : List α) : List α :=
  l.flatMap fun u => r.map (u + ·)

def productRows {α : Type*} [AddMonoid α] : List (List α) → List α
  | [] => [0]
  | l :: ls => combine l (productRows ls)

def positiveRows {n : ℕ} (S : Finset (VertexSet n)) (k : ℕ) : List (Exponent n) :=
  productRows (List.replicate k (productRows ((insert Finset.univ S).toList.map matchingRows)))

abbrev Bad {n : ℕ} (S : Finset (VertexSet n)) := ↥(admissible n \ S)

/-- A finite signed combination of shifted lists of matchings, indexed by forbidden vertex
sets and arbitrary edge multisets. Rational coefficients can all be cleared at once. -/
def trade {n : ℕ} (S : Finset (VertexSet n)) (k : ℕ) : Prop :=
  ∃ c : Bad S → (Exponent n →₀ ℚ), ∀ z : Exponent n,
    ((positiveRows S k).count z : ℚ) =
      ∑ U : Bad S, (c U).sum fun a q => q * (((matchingRows U.val).map (a + ·)).count z : ℚ)

end
end OMA.S_mo_428504

namespace OMA.S_mo_428504

theorem main :
    (∀ (n : ℕ) (S : Finset (VertexSet n)),
      realizes S ↔ S ⊆ admissible n ∧ ∀ k : ℕ, ¬trade S k) ∧
    (∀ n : ℕ, ∃ B : ℕ, ∀ S : Finset (VertexSet n),
      realizes S ↔ S ⊆ admissible n ∧ ¬trade S B) := by
  sorry

end OMA.S_mo_428504
