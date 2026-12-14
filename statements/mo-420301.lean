import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Maximum number of cycles on regular graphs

Source: https://mathoverflow.net/questions/420301
Credit: @davidNbreslauer

The source asks for upper bounds for simple cycles of a prescribed length in a finite
undirected regular graph, especially for fixed degree and growing lengths near the number
of vertices. This formulation gives a family of finite bounds in that regime. A permutation
with one nontrivial cycle encodes its direction with no distinguished starting vertex.
Every ordinary cycle of length at least three has exactly two directions.
-/

namespace OMA.S_mo_420301

open scoped Classical

noncomputable def cycles {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π => π.IsCycle ∧ π.support.card = k ∧ ∀ v ∈ π.support, G.Adj v (π v))

noncomputable def regular {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ v, (Finset.univ.filter (G.Adj v)).card = d

noncomputable def rowFactor (d : ℕ) : ℝ := (d.factorial : ℝ) ^ ((d : ℝ)⁻¹)

/-- Permit loops at exactly L vertices. Optimizing over L gives a bound on the cycle
count, including the Hamiltonian endpoint k = n, L = 0. -/
theorem main : ∀ (n d k L : ℕ) (G : SimpleGraph (Fin n)), regular G d →
    3 ≤ k → k ≤ n → n - k ≤ L → L ≤ n →
    ((cycles G k).card : ℝ) * (k.choose (L - (n-k)) : ℝ) ≤
      (n.choose L : ℝ) * rowFactor d ^ (n-L) * rowFactor (d+1) ^ L := by
  sorry

end OMA.S_mo_420301
