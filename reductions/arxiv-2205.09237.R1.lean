import OMAStatements.S_arxiv_2205_09237
import Mathlib

/-! Iterate a one-step homotopy equivalence along a graph orbit that reaches a Helly graph. -/
-- Source: statements/arxiv-2205.09237.lean

namespace OMA.R_arxiv_2205_09237_R1

-- Selective open: avoids clash between `OMA.S_arxiv_2205_09237.Graph`
-- and Mathlib's root-level `Graph`, and avoids shadowing `main`.
open OMA.S_arxiv_2205_09237 (Clique cliqueGraph iterateClique IsHelly Realization)

/-- Open core: eventual Helly gives a one-step homotopy equivalence. -/
def H1 : Prop :=
  ∀ (G : OMA.S_arxiv_2205_09237.Graph), Finite G.Vertex →
    (∃ m : ℕ, 1 ≤ m ∧ IsHelly (iterateClique G m)) →
      Nonempty (ContinuousMap.HomotopyEquiv (Realization G)
        (Realization (cliqueGraph G)))

/-- Escalante: the clique-Helly property is preserved by the clique operator
(finite graphs). -/
def H2 : Prop :=
  ∀ (G : OMA.S_arxiv_2205_09237.Graph), Finite G.Vertex →
    IsHelly G → IsHelly (cliqueGraph G)

section Iteration

private theorem finite_cliqueGraph (G : OMA.S_arxiv_2205_09237.Graph)
    (hG : Finite G.Vertex) : Finite (cliqueGraph G).Vertex := by
  classical
  haveI := hG
  show Finite (Clique G)
  exact Finite.of_injective (fun S : Clique G => (S.val : Set G.Vertex))
    (fun a b h => Subtype.ext h)

private theorem finite_iterate (G : OMA.S_arxiv_2205_09237.Graph)
    (hG : Finite G.Vertex) : ∀ n, Finite (iterateClique G n).Vertex
  | 0 => hG
  | n + 1 => finite_cliqueGraph _ (finite_iterate G hG n)

private theorem iterate_shift (G : OMA.S_arxiv_2205_09237.Graph) (n : ℕ) :
    iterateClique (cliqueGraph G) n = iterateClique G (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show cliqueGraph (iterateClique (cliqueGraph G) k)
      = cliqueGraph (iterateClique G (k + 1))
    rw [ih]

private theorem chain (h1 : H1) (h2 : H2) :
    ∀ n : ℕ, ∀ G : OMA.S_arxiv_2205_09237.Graph, Finite G.Vertex →
      (∃ m : ℕ, 1 ≤ m ∧ IsHelly (iterateClique G m)) →
        Nonempty (ContinuousMap.HomotopyEquiv (Realization G)
          (Realization (iterateClique G (n + 1)))) := by
  intro n
  induction n with
  | zero =>
    intro G hG hH
    show Nonempty (ContinuousMap.HomotopyEquiv (Realization G)
      (Realization (cliqueGraph G)))
    exact h1 G hG hH
  | succ k ih =>
    intro G hG hH
    obtain ⟨m, hm1, hm⟩ := hH
    obtain ⟨e1⟩ := h1 G hG ⟨m, hm1, hm⟩
    have hKfin : Finite (cliqueGraph G).Vertex := finite_cliqueGraph G hG
    have hKH : ∃ m' : ℕ, 1 ≤ m' ∧
        IsHelly (iterateClique (cliqueGraph G) m') := by
      refine ⟨m, hm1, ?_⟩
      rw [iterate_shift]
      exact h2 (iterateClique G m) (finite_iterate G hG m) hm
    have h := ih (cliqueGraph G) hKfin hKH
    rw [iterate_shift] at h
    obtain ⟨e2⟩ := h
    exact ⟨e1.trans e2⟩

end Iteration

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2205_09237.main := by
  intro h1 h2 G hG hH n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact chain h1 h2 k G hG hH

end OMA.R_arxiv_2205_09237_R1
