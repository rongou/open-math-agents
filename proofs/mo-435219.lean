import OMAStatements.S_mo_435219
import Mathlib

open OMA.S_mo_435219

theorem OMA.solution : type_of% @OMA.S_mo_435219.main := by
  classical
  intro n hn D X _ _ ⟨b⟩
  have h := Fintype.card_congr b.side
  let A := Σ x : X, Fin (b.size x)
  have ha : Fintype.card A = 0 ↔ IsEmpty X := by
    constructor
    · intro hh
      exact ⟨fun x => by
        have hp : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨(⟨x, ⟨0, b.positive x⟩⟩ : A)⟩
        omega⟩
    · intro hx
      haveI : IsEmpty A := ⟨fun a => hx.false a.1⟩
      exact Fintype.card_eq_zero
  change Fintype.card (V n ⊕ ((D × Fin 12) ⊕ A)) = _ at h
  simp only [E, V, T, P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  have he : Fintype.card D = n.choose 3 ↔ IsEmpty X := by
    rw [← ha]
    rcases hn with rfl | rfl <;> norm_num [Nat.choose] at h ⊢ <;> omega
  refine ⟨he, ?_⟩
  intro hx
  have hd := he.mpr hx
  have hz : Fintype.card X = 0 := Fintype.card_eq_zero
  constructor <;> rintro rfl <;> unfold chi <;> rw [hd, hz] <;>
    norm_num [E, V, T, P, Nat.choose] <;> omega
