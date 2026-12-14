import OMAReductions.R_oeis_a319476_R1_H2_R1
import Mathlib

-- Step oeis-a319476.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a319476.R1.H2.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a319476

namespace OMA.AuxStep

def dd (x u y v : Fin 9) : ℤ :=
  ((x.val : ℤ)-u.val)^2 + ((y.val : ℤ)-v.val)^2

def samples (a b c d e : Fin 9) : Finset ℤ :=
  {dd 0 1 a b, dd 0 2 a c, dd 0 4 a d, dd 0 8 a e,
   dd 1 2 b c, dd 1 4 b d, dd 1 8 b e,
   dd 2 4 c d, dd 2 8 c e, dd 4 8 d e}

def distinct5 (a b c d e : Fin 9) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e

instance (a b c d e : Fin 9) : Decidable (distinct5 a b c d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem row0 : ∀ b c d e : Fin 9, distinct5 0 b c d e → 5 ≤ (samples 0 b c d e).card := by
  intro b
  fin_cases b <;> decide

theorem row1 : ∀ b c d e : Fin 9, distinct5 1 b c d e → 5 ≤ (samples 1 b c d e).card := by
  intro b
  fin_cases b <;> decide

theorem row2 : ∀ b c d e : Fin 9, distinct5 2 b c d e → 5 ≤ (samples 2 b c d e).card := by
  intro b
  fin_cases b <;> decide

theorem row3 : ∀ b c d e : Fin 9, distinct5 3 b c d e → 5 ≤ (samples 3 b c d e).card := by
  intro b
  fin_cases b <;> decide

theorem row4 : ∀ b c d e : Fin 9, distinct5 4 b c d e → 5 ≤ (samples 4 b c d e).card := by
  intro b
  fin_cases b <;> decide

theorem row5 : ∀ b c d e : Fin 9, distinct5 5 b c d e → 5 ≤ (samples 5 b c d e).card := by
  intro b
  fin_cases b <;> decide

theorem row6 : ∀ b c d e : Fin 9, distinct5 6 b c d e → 5 ≤ (samples 6 b c d e).card := by
  intro b
  fin_cases b <;> decide

theorem row7 : ∀ b c d e : Fin 9, distinct5 7 b c d e → 5 ≤ (samples 7 b c d e).card := by
  intro b
  fin_cases b <;> decide

theorem row8 : ∀ b c d e : Fin 9, distinct5 8 b c d e → 5 ≤ (samples 8 b c d e).card := by
  intro b
  fin_cases b <;> decide

theorem sample_lower : ∀ a b c d e : Fin 9, distinct5 a b c d e → 5 ≤ (samples a b c d e).card := by
  intro a
  fin_cases a
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8


open OMA.S_oeis_a319476

theorem dd_mem (σ : Equiv.Perm (Fin 9)) (i j : Fin 9) (h : i ≠ j) :
    dd i j (σ i) (σ j) ∈ dists 9 σ := by
  apply Finset.mem_image.mpr
  exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem perm_lower (σ : Equiv.Perm (Fin 9)) : 5 ≤ (dists 9 σ).card := by
  have hs : distinct5 (σ 0) (σ 1) (σ 2) (σ 4) (σ 8) := by
    unfold distinct5
    repeat' constructor
    all_goals exact fun h => (by decide : _ ≠ _) (σ.injective h)
  apply (sample_lower _ _ _ _ _ hs).trans
  apply Finset.card_le_card
  intro t ht
  simp only [samples, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals apply dd_mem; decide

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a319476_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a319476_R1_H2_R1.H1 OMA.S_oeis_a319476.a
  apply Finset.le_min'
  intro x hx
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx
  exact OMA.AuxStep.perm_lower σ
