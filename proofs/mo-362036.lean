import OMAStatements.S_mo_362036
import Mathlib
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_362036.main := by
  intro k
  constructor
  · rintro ⟨f, h1, h2⟩
    have hq : ∀ q ∈ (univ.erase (0 : Fin 16)),
        (univ.filter (fun d => f d 0 = f d q)).card = 1 := by
      intro q hq
      have hne : (0 : Fin 16) ≠ q := fun h => by simp [← h] at hq
      obtain ⟨d, hd, hu⟩ := h2 0 q hne
      rw [card_eq_one]
      refine ⟨d, ?_⟩
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => hu e h, fun h => h ▸ hd⟩
    have hd : ∀ d : Fin k,
        ((univ.erase (0 : Fin 16)).filter (fun q => f d 0 = f d q)).card = 3 := by
      intro d
      have h4 := h1 d (f d 0)
      have : (univ.erase (0 : Fin 16)).filter (fun q => f d 0 = f d q)
          = (univ.filter (fun p => f d p = f d 0)).erase 0 := by
        ext q
        simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
        constructor
        · rintro ⟨a, b⟩; exact ⟨a, b.symm⟩
        · rintro ⟨a, b⟩; exact ⟨a, b.symm⟩
      rw [this, card_erase_of_mem (by simp), h4]
    have key : ∑ q ∈ univ.erase (0 : Fin 16),
        (univ.filter (fun d => f d 0 = f d q)).card
        = ∑ d : Fin k, ((univ.erase (0 : Fin 16)).filter (fun q => f d 0 = f d q)).card := by
      simp only [card_filter]
      rw [sum_comm]
    rw [sum_congr rfl hq, sum_congr rfl (fun d _ => hd d)] at key
    simp at key
    omega
  · rintro rfl
    refine ⟨![![0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3],
      ![0, 1, 2, 3, 1, 0, 3, 2, 2, 3, 0, 1, 3, 2, 1, 0],
      ![0, 1, 2, 3, 2, 3, 0, 1, 3, 2, 1, 0, 1, 0, 3, 2],
      ![0, 1, 2, 3, 3, 2, 1, 0, 1, 0, 3, 2, 2, 3, 0, 1],
      ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]], ?_, ?_⟩
    · decide +kernel
    · unfold ExistsUnique
      decide +kernel

