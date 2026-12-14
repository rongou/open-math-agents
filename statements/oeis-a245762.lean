import Mathlib

/-!
# A245762: Maximum number of edges in a C_4 free subgraph of the n-cube.

Source: https://oeis.org/A245762
Credit: @jagraj28

Source comment (OEIS A245762, Jernej Azarija, Jul 31 2014):
  This is related to the famous conjecture of Erdős (see Erdős link).

The Erdős link is Erdős Problem 86 (https://www.erdosproblems.com/86): with Q_n the
n-dimensional hypercube graph (2^n vertices, n 2^(n-1) edges), is it true that every subgraph
of Q_n with at least (1/2 + o(1)) n 2^(n-1) edges contains a C_4? Equivalently, in terms of
this sequence, a(n) <= (1/2 + o(1)) n 2^(n-1). We state the conjectured (affirmative) answer.

Interpretation choices:
- Q_n is the graph on the bit vectors `Fin n → Bool`, two vectors adjacent iff their Hamming
  distance is 1.
- A subgraph of Q_n is a simple graph `H` on the same vertex set with `H ≤ Q_n` (isolated
  vertices do not affect edge counts or cycles, so spanning subgraphs suffice).
- H contains a C_4 iff it has a closed walk of length 4 that is a cycle (`Walk.IsCycle`).
- The o(1) term is read in the standard way: for every ε > 0 and all sufficiently large n,
  every subgraph with at least (1/2 + ε) n 2^(n-1) edges contains a C_4.
-/

namespace OMA.S_oeis_a245762

/-- The `n`-dimensional hypercube graph `Q_n`. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y (h : hammingDist x y = 1) => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x (h : hammingDist x x = 1) => by simp at h⟩

/-- `H` contains a 4-cycle. -/
def HasC4 {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ (v : V) (c : H.Walk v v), c.IsCycle ∧ c.length = 4

/-- Erdős's conjecture (Erdős Problem 86): every subgraph of `Q_n` with at least
`(1/2 + o(1)) n 2^(n-1)` edges contains a `C_4`. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
        ((1 / 2 : ℝ) + ε) * ((n : ℝ) * 2 ^ (n - 1)) ≤ (H.edgeSet.ncard : ℝ) →
          HasC4 H := by
  sorry

end OMA.S_oeis_a245762
