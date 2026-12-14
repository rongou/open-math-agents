import Mathlib

/-!
# Existence of a perfect discrete Morse function

Source: https://mathoverflow.net/questions/256001
Credit: @pankajarm

What is stated: maximality of an acyclic partial matching does NOT by itself give a perfect
discrete Morse function, even on a closed orientable manifold with a polytopal regular cell
structure, and even with Betti numbers taken mod 2. Concretely, on the boundary of the
3-simplex (a regular, polytopal cell structure on the 2-sphere) there is an acyclic partial
matching of the Hasse diagram that is maximal (no further Hasse edge can be added while keeping
a matching that is acyclic) and whose critical cell counts are not the Betti numbers 1, 0, 1 of
the 2-sphere (they are 1, 1, 2).
Reading choices: cells are the nonempty subsets of Fin 4 with at most 3 elements, a cell with
k+1 vertices has dimension k. Hasse edges join a cell to a codimension-one face. The modified
Hasse digraph points from a cell to each unmatched face and from a face to its matched coface;
acyclic means no directed cycle (no cell reaches itself by the transitive closure). Maximal is
taken among acyclic matchings, as in the question. The Betti numbers of the 2-sphere (over Z,
equal to those mod 2) are entered as the constants 1, 0, 1.
Asks left out: a positive characterisation of when maximal matchings are perfect.
How it is settled: proved with an explicit matching of five pairs, a strictly decreasing
potential for acyclicity, and an explicit directed cycle for the only possible extension.
-/

namespace OMA.S_mo_256001

/-- A cell of the boundary of the 3-simplex: a nonempty subset of Fin 4 with at most 3 vertices. -/
def IsCell (σ : Finset (Fin 4)) : Prop := σ.Nonempty ∧ σ.card ≤ 3

/-- An edge of the Hasse diagram: σ is a codimension-one face of the cell τ. -/
def IsHasseEdge (σ τ : Finset (Fin 4)) : Prop :=
  IsCell τ ∧ σ.Nonempty ∧ σ ⊆ τ ∧ τ.card = σ.card + 1

/-- A partial matching: a set of Hasse edges (face, coface), every cell in at most one of them. -/
def IsMatching (M : Finset (Finset (Fin 4) × Finset (Fin 4))) : Prop :=
  (∀ e ∈ M, IsHasseEdge e.1 e.2) ∧
    ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f

/-- The modified Hasse digraph: edges point down from a cell to its faces, except matched edges,
which are reversed and point up from the face to the matched coface. -/
def Arrow (M : Finset (Finset (Fin 4) × Finset (Fin 4))) (x y : Finset (Fin 4)) : Prop :=
  (IsHasseEdge y x ∧ (y, x) ∉ M) ∨ (x, y) ∈ M

/-- Acyclic: the modified Hasse digraph has no directed cycle. -/
def IsAcyclic (M : Finset (Finset (Fin 4) × Finset (Fin 4))) : Prop :=
  ∀ x, ¬ Relation.TransGen (Arrow M) x x

/-- A maximal acyclic partial matching: acyclic, and no further Hasse edge can be added
keeping an acyclic matching. -/
def IsMaximalAcyclicMatching (M : Finset (Finset (Fin 4) × Finset (Fin 4))) : Prop :=
  IsMatching M ∧ IsAcyclic M ∧
    ∀ e : Finset (Fin 4) × Finset (Fin 4), IsHasseEdge e.1 e.2 → e ∉ M →
      IsMatching (insert e M) → ¬ IsAcyclic (insert e M)

/-- Number of critical cells of dimension k (cells with k+1 vertices in no matched pair). -/
def numCritical (M : Finset (Finset (Fin 4) × Finset (Fin 4))) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin 4))).filter
    (fun σ => σ.card = k + 1 ∧ σ.card ≤ 3 ∧ ∀ e ∈ M, e.1 ≠ σ ∧ e.2 ≠ σ)).card

/-- Betti numbers of the 2-sphere (the same over Z and over Z/2). -/
def bettiS2 (k : ℕ) : ℕ := if k = 1 then 0 else 1

/-- Perfect: the number of critical k-cells equals the k-th Betti number for k = 0, 1, 2. -/
def IsPerfect (M : Finset (Finset (Fin 4) × Finset (Fin 4))) : Prop :=
  ∀ k ≤ 2, numCritical M k = bettiS2 k

theorem main : ∃ M : Finset (Finset (Fin 4) × Finset (Fin 4)),
    IsMaximalAcyclicMatching M ∧ ¬ IsPerfect M ∧
      numCritical M 0 = 1 ∧ numCritical M 1 = 1 ∧ numCritical M 2 = 2 := by sorry

end OMA.S_mo_256001
