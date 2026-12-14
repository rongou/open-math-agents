import OMAStatements.S_mo_224714
import Mathlib
open OMA.S_mo_224714
theorem OMA.solution : type_of% @OMA.S_mo_224714.main := by
  intro A B a
  constructor
  · have e : (completeBipartiteGraph A B).induce (treePart a) =
        SimpleGraph.starGraph (⟨Sum.inl a, Or.inl rfl⟩ : treePart (B := B) a) := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [treePart, Set.mem_setOf_eq] at hx hy
      rcases x with x | x <;> rcases y with y | y <;> simp_all [SimpleGraph.starGraph_adj, Subtype.ext_iff]
    rw [e]
    exact SimpleGraph.isTree_starGraph _
  · intro x hx y hy
    simp only [treePart, Set.mem_setOf_eq, not_or] at hx hy
    rcases x with x | x <;> rcases y with y | y <;> simp_all
