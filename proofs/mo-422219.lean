import OMAStatements.S_mo_422219
import Mathlib
open OMA.S_mo_422219
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev K := ZMod 11
private abbrev P := Pt K
private def pt (i : Nat) : P := .aff ((i/11 : Nat) : K) (i%11 : Nat)
private def s : List P := [46,35,26,25,12,11,1,0].map pt
private def pairs (a b : ℕ) (ws : Words K) := ws.flatMap fun w => [pt a :: pt b :: w, pt b :: pt a :: w]
private def z := pairs 46 35 (pairs 26 25 (pairs 12 11 (pairs 1 0 [[]])))
private instance (a b c : P) : Decidable (good a b c) := by unfold good; infer_instance
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
private theorem maximal : ∀ x : P, x ∈ s ∨ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ¬good a b x := by decide +kernel
private theorem absent {ws : Words K} (hw : Deg 9 ws) (p : ℕ) : s ∉ faces p ws := by
  intro h
  obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
  obtain ⟨i, _, hi⟩ := List.mem_map.mp h
  have sub : s ⊆ t := hi ▸ (t.eraseIdx_sublist i).subset
  obtain ⟨len, nd, arc⟩ := hw t ht
  have back : t ⊆ s := by
    intro x hx
    rcases maximal x with yes | ⟨a,ha,b,hb,ab,bad⟩
    · exact yes
    · by_contra hn
      exact bad (arc a (sub ha) b (sub hb) x hx ab (fun e => hn (e ▸ hb)) (fun e => hn (e ▸ ha)))
  have hle := nd.length_le_of_subset back
  rw [len] at hle
  contradiction
private def conic : List P := (List.range 9).map fun i => .aff (i : K) ((i : K)^2)
private instance dArc (l : List P) : Decidable (Arc l) := by
 unfold Arc
 letI (a b c : P) : Decidable (a≠b → b≠c → a≠c → good a b c) := inferInstance
 letI (a b : P) : Decidable (∀ c∈l, a≠b → b≠c → a≠c → good a b c) := List.decidableBAll _ _
 letI (a : P) : Decidable (∀ b∈l, ∀ c∈l, a≠b → b≠c → a≠c → good a b c) := List.decidableBAll _ _
 infer_instance
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422219.main) := by
  intro h
  obtain ⟨u,v,hu,hv,eq⟩ := h K (by simp) 8 (by decide) ⟨conic, by decide +kernel⟩ z [] (by decide +kernel) (by simp [Deg])
    (by decide +kernel)
  have hm : s ∈ faces 1 u ++ faces 0 v ++ z := List.mem_append_right _ (by decide +kernel : s ∈ z)
  have hh := eq.mem_iff.mpr hm
  simpa [absent hu, absent hv] using hh
