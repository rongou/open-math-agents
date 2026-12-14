import OMAStatements.S_mo_131930
import Mathlib

/-! Disproof: K_{2,3} has minimum degree 2 but no 2-factor; each of the three vertices of the
larger side would need both vertices of the smaller side as neighbours, giving vertex 0 three. -/

namespace P131930
open OMA.S_mo_131930

/-- The complete bipartite graph `K_{2,3}` with sides `{0, 1}` and `{2, 3, 4}`. -/
def K23 : SimpleGraph (Fin 5) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm := ⟨fun u v h => by omega⟩
  loopless := ⟨fun u h => by omega⟩

instance : DecidableRel K23.Adj := fun u v => by unfold K23; infer_instance

lemma minDeg : 2 ≤ K23.minDegree := by
  apply SimpleGraph.le_minDegree_of_forall_le_degree
  decide

lemma no_two_factor {H : SimpleGraph (Fin 5)} (hle : H ≤ K23) (h2 : IsTwoFactor H) : False := by
  have side : ∀ v : Fin 5, 2 ≤ v.val → H.Adj v 0 := by
    intro v hv
    have hsub : H.neighborSet v ⊆ ({0, 1} : Set (Fin 5)) := by
      intro w hw
      have h' := hle hw
      dsimp only [K23] at h' 
      have : w.val < 2 := by omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    have heq := Set.eq_of_subset_of_ncard_le hsub
      (by rw [h2 v, Set.ncard_pair (by decide)]) (Set.toFinite _)
    have : (0 : Fin 5) ∈ H.neighborSet v := by rw [heq]; simp
    exact this
  have hsub : (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) ⊆ H.neighborSet 0 := by
    intro w hw
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    exact (side w (by rcases hw with rfl | rfl | rfl <;> decide)).symm
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, h2 0] at this
  exact absurd this (by decide)

end P131930

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131930.main) := by
  intro h
  obtain ⟨F, hF, -⟩ := h 5 P131930.K23
  have h0 := hF ⟨0, by have := P131930.minDeg; omega⟩
  exact P131930.no_two_factor h0.1 h0.2
