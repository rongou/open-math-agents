import OMAStatements.S_mo_277790
import Mathlib

open OMA.S_mo_277790

namespace OMA.Aux277790

def T : Finset (List (Fin 2)) := {[0,0],[0,1],[1,0],[1,1]}

lemma mem_T (s : List (Fin 2)) (x : List (Fin 2)) (hx : x ∈ windows 2 s) :
    x ∈ T := by
  unfold windows at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hi
  have hlen : ((s.drop i).take 2).length = 2 := by
    simp only [List.length_take, List.length_drop]; omega
  generalize (s.drop i).take 2 = x at hlen
  match x, hlen with
  | [a, b], _ =>
    revert a b
    decide

lemma big (s : List (Fin 2)) (h : 6 ≤ s.length) : ¬ UniqueWindows 2 s := by
  intro hu
  unfold UniqueWindows at hu
  have hsub : (windows 2 s).toFinset ⊆ T := by
    intro x hx
    exact mem_T s x (List.mem_toFinset.mp hx)
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hu] at h1
  have : (windows 2 s).length = s.length - 1 := by
    unfold windows; simp only [List.length_map, List.length_range]; omega
  have h4 : T.card = 4 := by decide
  omega

end OMA.Aux277790

theorem OMA.solution : type_of% @OMA.S_mo_277790.main := by
  refine ⟨by unfold UniqueWindows; decide, by unfold UniqueWindows; decide, by unfold UniqueWindows; decide, OMA.Aux277790.big⟩
