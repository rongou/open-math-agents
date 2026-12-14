import OMAReductions.R_mo_453558_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_453558_R1.H1 := by
  intro V _ G _ ⟨a, b, h, hpath, hcov⟩
  classical
  refine ⟨{a}, by simp, ?_⟩
  intro u v p hp
  have h_univ : h.support.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x => List.mem_toFinset.mpr (hcov x)
  have h_card : Fintype.card V = h.length + 1 := by
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ = h.support.toFinset.card := by rw [h_univ]
      _ = h.support.length := List.toFinset_card_of_nodup hpath.support_nodup
      _ = h.length + 1 := SimpleGraph.Walk.length_support h
  have hlen : h.length ≤ p.length := hp.2 a b h hpath
  have p_card : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.1.support_nodup, SimpleGraph.Walk.length_support]
  have p_card_eq : p.support.toFinset.card = Fintype.card V :=
    le_antisymm (Finset.card_le_univ _) (by omega)
  have p_univ : p.support.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ p_card_eq
  have ha : a ∈ p.support := by
    rw [← List.mem_toFinset, p_univ]
    exact Finset.mem_univ a
  exact ⟨a, Finset.mem_singleton_self a, ha⟩
