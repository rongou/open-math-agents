import Mathlib
/-! # Small flag triangulations
https://mathoverflow.net/questions/362427

Example: the circle. We represent a finite flag complex by its one-skeleton
(its faces are exactly the cliques). A triangulation of a connected closed
one-manifold is characterized by connectedness and every vertex link being
a pair of isolated vertices: equivalently, degree two and no triangles.
-/
namespace OMA.S_mo_362427

def CircleFlag {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ (∀ v, G.degree v = 2) ∧ ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a

theorem main :
    (∃ (G : SimpleGraph (Fin 4)) (d : DecidableRel G.Adj),
      letI := d; CircleFlag G ∧ G.edgeFinset.card = 4) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      CircleFlag G → 4 ≤ Fintype.card V ∧ 4 ≤ G.edgeFinset.card) := by sorry
end OMA.S_mo_362427
