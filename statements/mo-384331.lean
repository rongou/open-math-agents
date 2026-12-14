import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Johnson graph `J(n, 2)` structure from the Grassmannian graph example

Source: https://mathoverflow.net/questions/384331 (comments on the question describing the
Grassmannian graph of unordered pairs with edge `|{a, b} ∩ {a', b'}| = 1`).
Credit: @yhay81

The question asks about the number of parameters needed to define strongly minimal sets in
`ℵ₀`-categorical, `ℵ₀`-stable theories. The comments introduce the Grassmannian graph of
unordered pairs from a set `A`, where two pairs are adjacent iff their intersection has
cardinality `1`.

Here we formalize the finite version `J(n, 2)` on 2-element subsets of `Fin n`:
1. `J(n, 2)` has `Nat.choose n 2` vertices.
2. Every vertex has degree `2 * (n - 2)`.
3. For `n ≥ 3`, any two distinct vertices are joined by a walk of length at most `2`.

Not stated here: the model-theoretic questions on strongly minimal sets and parameter counts
in infinite `ℵ₀`-categorical, `ℵ₀`-stable theories.
-/

namespace OMA.S_mo_384331

/-- A vertex of the Johnson graph `J(n, 2)` is a 2-element subset of `Fin n`. -/
abbrev Vertex (n : ℕ) := {S : Finset (Fin n) // S.card = 2}

/-- The Johnson graph `J(n, 2)`: two 2-element subsets of `Fin n` are adjacent iff their
intersection has cardinality `1`. -/
def johnsonGraph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj S T := (S.1 ∩ T.1).card = 1
  symm := ⟨fun _ _ h => by rw [Finset.inter_comm]; exact h⟩
  loopless := ⟨fun S h => by rw [Finset.inter_self, S.2] at h; omega⟩

instance (n : ℕ) : DecidableRel (johnsonGraph n).Adj :=
  fun S T => inferInstanceAs (Decidable ((S.1 ∩ T.1).card = 1))

theorem main : ∀ n : ℕ,
    Fintype.card (Vertex n) = Nat.choose n 2 ∧
    (∀ S : Vertex n, (johnsonGraph n).degree S = 2 * (n - 2)) ∧
    (3 ≤ n → ∀ S T : Vertex n, S ≠ T → ∃ w : (johnsonGraph n).Walk S T, w.length ≤ 2) := by
  sorry

end OMA.S_mo_384331
