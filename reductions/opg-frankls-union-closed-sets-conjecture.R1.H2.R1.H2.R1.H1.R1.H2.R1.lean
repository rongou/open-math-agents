import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Source: reductions/opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H2.R1.H1.R1.lean
namespace OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Finset

private lemma frequent {α : Type} [DecidableEq α] (F : Finset (Finset α)) (z : α)
    (closed : ∀ S ∈ F, z ∉ S → insert z S ∈ F) :
    F.card ≤ 2 * (F.filter (fun S => z ∈ S)).card := by
  have bound : (F.filter (fun S => z ∉ S)).card ≤ (F.filter (fun S => z ∈ S)).card := by
    apply Finset.card_le_card_of_injOn (fun S => insert z S)
    · intro S hS
      obtain ⟨h,hs⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨closed S h hs, mem_insert_self _ _⟩
    · intro S hS T hT eq
      have h := congrArg (fun U : Finset α => U.erase z) eq
      simpa only [erase_insert (mem_filter.mp hS).2, erase_insert (mem_filter.mp hT).2] using h
  have total := F.card_filter_add_card_filter_not (fun S => z ∈ S)
  omega

private def Exceptional (J : Finset (Fin 3)) : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∃ A ∈ F, A.Nonempty) → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.card ≠ 1 ∧ A.card ≠ 2) → (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∀ (x : Fin 3 ↪ α), Finset.univ.map x ∈ F →
    ∀ Y : Finset α, Y ∈ F → 3 ≤ Y.card → Disjoint Y (Finset.univ.map x) →
      insert (x 0) Y ∈ F → insert (x 2) Y ∉ F →
      ((F.filter (fun S => S \ univ.map x = Y)).image
        (fun S => univ.filter (fun i => x i ∈ S))) = insert univ J.powerset →
      (∃ A ∈ F, x 0 ∉ A ∧ insert (x 0) A ∉ F ∧ ¬ Y ⊆ A) →
      ∃ z : α, F.card ≤ 2 * (F.filter (fun S => z ∈ S)).card

def H1 : Prop := Exceptional {0}

def H2 : Prop := Exceptional {0,1}

theorem main : H1 → H2 → OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro one two α inst F ne union sizes mixed x hx Y hY big dis ins miss trace
  by_cases good : ∀ A ∈ F, x 0 ∉ A → insert (x 0) A ∈ F
  · exact ⟨x 0, frequent F (x 0) good⟩
  push Not at good
  obtain ⟨A,ha,out,bad⟩ := good
  have gap : ¬ Y ⊆ A := by
    intro sub
    have u := union _ ins A ha
    rw [insert_union, union_eq_right.mpr sub] at u
    exact bad u
  rcases trace with h | h
  · exact one α F ne union sizes mixed x hx Y hY big dis ins miss h ⟨A,ha,out,bad,gap⟩
  · exact two α F ne union sizes mixed x hx Y hY big dis ins miss h ⟨A,ha,out,bad,gap⟩

end OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1
