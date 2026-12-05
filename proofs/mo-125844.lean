import OMAStatements.S_mo_125844
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125844.main) := by
  intro h
  have key : ∀ g : FreeGroup (Fin 2),
      FreeGroup.lift (fun i : Fin 2 => if i = 0 then (Equiv.swap (0 : Fin 3) 1) else Equiv.swap 1 2) g = 1 →
      g ≠ FreeGroup.of 0 ∧ g ≠ FreeGroup.of 1 ∧
      g ≠ (FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 := by
    intro g hg
    refine ⟨?_, ?_, ?_⟩ <;>
    · rintro rfl
      first
        | (simp at hg; done)
        | (simp at hg; revert hg; decide)
  have h1 : (FreeGroup.of (0 : Fin 2)) ≠ 1 := fun e => (key 1 (map_one _)).1 e.symm
  have h2 : (FreeGroup.of (1 : Fin 2)) ≠ 1 := fun e => (key 1 (map_one _)).2.1 e.symm
  have hne : (FreeGroup.of (0 : Fin 2)) ≠
      (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 := by
    intro e
    apply (key 1 (map_one _)).2.2
    rw [mul_assoc, mul_assoc, ← mul_assoc _ (FreeGroup.of 0), ← e]
    simp
  have := h 2 1 le_rfl one_pos (fun _ => FreeGroup.of 0) (FreeGroup.of 0) (fun _ => 0)
    (fun _ => h1) h1 {1, FreeGroup.of 1} ?_ ?_
  · rw [Finset.card_pair h2.symm] at this
    omega
  · intro x _
    refine ⟨2, ?_⟩
    simp [OMA.S_mo_125844.W, List.finRange_succ, pow_two]
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · simp at hxy
      exact absurd hxy hne
    · simp at hxy
      exact absurd hxy.symm hne
    · rfl
