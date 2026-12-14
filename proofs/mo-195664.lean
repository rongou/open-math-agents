import OMAStatements.S_mo_195664

open OMA.S_mo_195664

namespace OMA.P_mo_195664

lemma eq_one (w : Vec 1) (h : simplex w) : w = fun _ => 1 := by
  obtain ⟨-, hs⟩ := h
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simpa using hs

end OMA.P_mo_195664

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195664.main) := by
  intro h
  have hu : simplex (fun _ : Fin 1 => (1 : ℝ)) := by
    refine ⟨fun _ => one_pos, ?_⟩
    simp
  obtain ⟨T, r, hcard, hT, -⟩ :=
    h 1 one_pos {fun _ => 1} (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact hu) (fun _ => 1) (Finset.mem_singleton_self _) 2 two_pos
  have hsub : T ⊆ {fun _ => 1} := by
    intro w hw
    rw [Finset.mem_singleton]
    exact OMA.P_mo_195664.eq_one w (hT w hw).1
  have := Finset.card_le_card hsub
  rw [hcard, Finset.card_singleton] at this
  omega
