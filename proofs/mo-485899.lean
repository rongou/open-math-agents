import OMAStatements.S_mo_485899
import Mathlib

/-!
A seven-vertex counterexample to CC_GEN, already with a one-vertex clique.
The source question's edits record that CC_GEN is false, following the
classical pseudosimilar-vertex construction cited there from Harary,
Graph Theory (1969), Figure 14.9. The explicit witness below was
constructed independently using that mechanism. This formalizes a known
negative answer; it does not address the separate conjecture CC_ONE.

Related Lean work by Deep Bhattacharjee and Ushashi Bhattacharya formalizes
a different, 63-vertex graph with three card types and five vertex orbits
for Kourovka Notebook 20.71(b):
https://github.com/anaxia-research/urban-chainsaw/tree/0ecee4ef93aba3e8ff6d7ae0dd7659162716700e/lean
That project's Graph, Cards and Main files contain no CC_GEN or simplicial
extension statement. The present proof uses its own seven-vertex witness
and Mathlib's finite graph API.

The two attached sets are {2,5,6} and {1,4,5}. Their extensions are isomorphic
by the permutation (0 7)(1 2 3)(4 5 6). In the base graph, vertex 5 is the
unique degree-two vertex and must be fixed. An automorphism carrying the
first set onto the second must carry vertex 2 to vertex 1 by their degrees.
But vertex 1 is adjacent to vertex 5 and vertex 2 is not, a contradiction.
-/

-- The base graph is encoded as a bitmask (bit x + 7 y for each edge), the extension
-- isomorphism is written in cycle notation, and the final contradiction is one decide
-- over the possible images of vertices 2 and 5.

open OMA.S_mo_485899 Sum

abbrev G : SimpleGraph (Fin 7) := .fromRel fun x y => Nat.testBit 102119000 (x + 7 * y)

instance {A} : DecidableRel (simplicialExtension G A 1).Adj := by
  rintro (_|_) (_|_) <;> dsimp [simplicialExtension] <;> infer_instance

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485899.main) := fun h => by
  let ⟨e, h⟩ := h 7 1 one_pos G {2, 5, 6} {1, 4, 5}
    ⟨⟨c[inl 0, inr 0] * c[inl 1, inl 2, inl 3] * c[inl 4, inl 5, inl 6], by decide⟩⟩
  have := (h 2).1 (by simp)
  have := e.degree_eq 2
  have := e.degree_eq 5
  have := e.map_adj_iff (v := 2) (w := 5)
  generalize e 2 = a, e 5 = b at *
  revert a b
  decide
