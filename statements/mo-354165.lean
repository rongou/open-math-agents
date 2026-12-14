import Mathlib

/-!
# A countable graph whose finite initial segments are 4-colourable is 4-colourable

Source: https://mathoverflow.net/questions/354165 ("In ZF, are there infinite planar graphs
that are not 4-colorable?"), the comment on the question that begins "To the OP". The comment
says that a planar graph that is not 4-colourable would have to be uncountable: fix an
enumeration of the vertices, build the tree whose nodes of height `n` are the 4-colourings of
the first `n` vertices, which is infinite by the four colour theorem, and apply König's lemma.

Conventions: the countable vertex set is enumerated as `ℕ`, so the first `n` vertices are
`{v | v < n}`. A 4-colouring is Mathlib's `SimpleGraph.Colorable 4` (a proper colouring with
`Fin 4`). The four colour theorem, used in the comment for the finite planar graphs spanned by
the first `n` vertices, enters as the hypothesis that each induced subgraph on an initial
segment is 4-colourable; planarity itself is not formalised.

Credit: @yhay81

Not covered: the main question (whether in ZF there is an uncountable planar graph that is not
4-colourable) is not stated. Lean's ambient logic is classical, so this statement does not
certify that the comment's argument avoids the axiom of choice.
-/

namespace OMA.S_mo_354165

theorem main : ∀ G : SimpleGraph ℕ,
    (∀ n : ℕ, (G.induce {v : ℕ | v < n}).Colorable 4) → G.Colorable 4 := by
  sorry

end OMA.S_mo_354165
