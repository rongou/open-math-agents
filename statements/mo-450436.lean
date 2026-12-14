import Mathlib

/-!
# How many 20-vertex 2-connected 5-regular non-Hamiltonian graphs are there?

Source: https://mathoverflow.net/questions/450436
Credit: @Eloitor

Zhang uses nauty's geng, so the count is up to graph isomorphism. The author
clarifies that vertex connectivity may exceed two in comment 1164467.

The proposed answer 27 comes from the computational census reported in
Left to Solve notes 1457219 and 1460007 for this problem. Note 1458057 lists
representatives. The upper bound is part of the conjecture.
-/

namespace OMA.S_mo_450436

/-- A graph on 20 vertices is 2-connected if it is connected and remains
connected after the deletion of any one vertex. -/
def TwoConnected (G : SimpleGraph (Fin 20)) : Prop :=
  G.Connected ∧ ∀ v : Fin 20, (G.induce {w | w ≠ v}).Connected

open scoped Classical in
def Eligible (G : SimpleGraph (Fin 20)) : Prop :=
  TwoConnected G ∧ G.IsRegularOfDegree 5 ∧ ¬ G.IsHamiltonian

/-- Forget the vertex labels when counting eligible graphs. -/
def upToIso : Setoid {G : SimpleGraph (Fin 20) // Eligible G} where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv := {
    refl := fun _ => ⟨SimpleGraph.Iso.refl⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨f.comp e⟩
  }

theorem main : Nat.card (Quotient upToIso) = 27 := by
  sorry

end OMA.S_mo_450436

