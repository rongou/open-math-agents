import Mathlib.Combinatorics.SimpleGraph.Trails

/-!
# Finite nonempty cubic graphs admit no Eulerian trail

Source: https://mathoverflow.net/questions/508381 (question body).
Credit: @yhay81

The question notes that a cubic (3-regular) graph does not admit an Euler tour. Here we state
the slightly stronger fact that every nonempty finite 3-regular simple graph admits no Eulerian
trail (`SimpleGraph.Walk.IsEulerian`) between any pair of vertices (in particular, no Eulerian
tour).

Not stated here: the Traveling Salesman Problem hardness question and the Hougardy–Zhong
Tetrahedron Instances.
-/

namespace OMA.S_mo_508381

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 →
      ∀ (u v : V) (p : G.Walk u v), ¬ p.IsEulerian := by
  sorry

end OMA.S_mo_508381
