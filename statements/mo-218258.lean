import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card

/-!
# Layer sizes in connected regular graphs
The number of vertices, degree, and layer index cannot determine the layer size,
and the number of vertices and degree cannot determine the largest layer size.
Source: https://mathoverflow.net/questions/218258
-/

namespace OMA.S_mo_218258

noncomputable def layerSize (G : SimpleGraph (Fin 8)) (v : Fin 8) (k : ℕ) : ℕ :=
  {w | G.edist v w = k}.ncard

theorem main :
    ∃ G H : SimpleGraph (Fin 8),
      G.Connected ∧ H.Connected ∧
      (∀ v, (G.neighborSet v).ncard = 3) ∧
      (∀ v, (H.neighborSet v).ncard = 3) ∧
      layerSize G 0 2 = 3 ∧ layerSize H 0 2 = 4 ∧
      (∀ k, layerSize G 0 k ≤ 3) ∧ (∀ k, layerSize H 0 k ≤ 4) :=
  by sorry

end OMA.S_mo_218258
