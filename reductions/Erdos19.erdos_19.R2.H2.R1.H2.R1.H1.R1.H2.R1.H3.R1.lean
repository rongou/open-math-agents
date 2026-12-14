import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction `R1` of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H2.R1.H3`

Splits the finite near-block residue into the four possible small orders.
-/

section

open Finset

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-- The unique seven-vertex case. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 7))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 3) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    ∃ c : L → Fin 7, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The eight-vertex case with maximum block size three. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 8))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 3) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    ∃ c : L → Fin 8, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The eight-vertex case with maximum block size four. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 8))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 4) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    ∃ c : L → Fin 8, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The unique nine-vertex case. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 9))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 4) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    ∃ c : L → Fin 9, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h7 h83 h84 h9 n L hsize hlin hcov hcrit hnear hcase
  obtain ⟨b₀, hb₀, hb₀near⟩ := hnear
  obtain ⟨b, jb, cmax, g, hc⟩ := hcase
  have w : b.card + (Finset.univ \ b).card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have f : (Finset.univ \ b).card ≤ 6 := by
    have hbmax := cmax b₀ hb₀
    omega
  rcases hc with hb3 | h4
  · have d : ∀ a ∈ L, a.card ≤ 3 := λ a ha => (cmax a ha).trans (le_of_eq hb3)
    by_cases m : (Finset.univ \ b).card = 4
    · have r : n = 7 := by omega
      subst r
      exact h7 L hsize d hlin
    · by_cases l : (Finset.univ \ b).card = 5
      · have i : n = 8 := by omega
        subst i
        exact h83 L hsize d hlin
      · have o6 : (Finset.univ \ b).card = 6 := by omega
        have i : n = 9 := by omega
        subst i
        exact h9 L hsize (λ a ha => (d a ha).trans (by decide)) hlin
  · obtain ⟨hb4, outle⟩ := h4
    have d : ∀ a ∈ L, a.card ≤ 4 := λ a ha => (cmax a ha).trans (le_of_eq hb4)
    by_cases m : (Finset.univ \ b).card = 4
    · have i : n = 8 := by omega
      subst i
      exact h84 L hsize d hlin
    · have o5 : (Finset.univ \ b).card = 5 := by omega
      have i : n = 9 := by omega
      subst i
      exact h9 L hsize d hlin

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

end
