import Mathlib

/-!
# Complete graphs are connected and every edge lies in a triangle

The question asks for the name of the class of connected graphs in which every edge belongs to some
triangle, and gives the example: 'For example, every complete graph with more than two vertices
satisfies this property.'

Reading choices: a complete graph on a finite vertex type `V` with more than two vertices
(`⊤ : SimpleGraph V`, `2 < card V`); an edge `uv` belongs to a triangle when some vertex `w` is adjacent
to both `u` and `v`.

Formalized here: such a complete graph is connected and each of its edges lies in a triangle.

Source: https://mathoverflow.net/questions/352931
-/

namespace OMA.S_mo_352931

theorem main : ∀ (V : Type) [Fintype V], 2 < Fintype.card V →
    (⊤ : SimpleGraph V).Connected ∧
      ∀ u v : V, (⊤ : SimpleGraph V).Adj u v →
        ∃ w : V, (⊤ : SimpleGraph V).Adj u w ∧ (⊤ : SimpleGraph V).Adj v w := by
  sorry

end OMA.S_mo_352931
