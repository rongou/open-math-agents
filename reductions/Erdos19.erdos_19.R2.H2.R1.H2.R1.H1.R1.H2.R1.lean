import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Reduction `R1` of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H2`

Splits the near-block branch according to the maximum block size and the number
of outside vertices.  The three branches isolate the small critical-neighborhood
arguments, the large-block/local-neighborhood arguments, and the finite
small-order catalogues.
-/

section

open Finset

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-- Near-block cases handled by the critical-neighborhood arguments. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (∃ b ∈ L, n ≤ b.card + 6) →
    (∃ b ∈ L, (∀ a ∈ L, a.card ≤ b.card) ∧
      (b.card = 2 ∨ (Finset.univ \ b).card ≤ 3)) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Near-block cases handled by the large-block local-neighborhood arguments. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (∃ b ∈ L, n ≤ b.card + 6) →
    (∃ b ∈ L, (∀ a ∈ L, a.card ≤ b.card) ∧
      (4 ≤ (Finset.univ \ b).card ∧
      (5 ≤ b.card ∨ b.card = 4 ∧ (Finset.univ \ b).card = 6))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Near-block cases handled by the finite small-order catalogues. -/
def H3 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (∃ b ∈ L, n ≤ b.card + 6) →
    (∃ b ∈ L, (∀ a ∈ L, a.card ≤ b.card) ∧
      (4 ≤ (Finset.univ \ b).card ∧
      (b.card = 3 ∨ b.card = 4 ∧ (Finset.univ \ b).card ≤ 5))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro hnb hln hsn n L hsize hlin hcov hcrit hnear
  have hnear0 := hnear
  obtain ⟨b₀, hb₀, hb₀near⟩ := hnear
  obtain ⟨b, jb, cmax⟩ := L.exists_max_image Finset.card ⟨b₀, hb₀⟩
  have w : b.card + (Finset.univ \ b).card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  by_cases o : b.card = 2
  · exact hnb n L hsize hlin hcov hcrit hnear0 ⟨b, jb, cmax, Or.inl o⟩
  by_cases q : (Finset.univ \ b).card ≤ 3
  · exact hnb n L hsize hlin hcov hcrit hnear0 ⟨b, jb, cmax, Or.inr q⟩
  have x : 2 ≤ b.card := hsize b jb
  by_cases s : 7 ≤ b.card
  · exact hln n L hsize hlin hcov hcrit hnear0 ⟨b, jb, cmax, by omega, Or.inl (by omega)⟩
  by_cases t : b.card = 6
  · exact hln n L hsize hlin hcov hcrit hnear0 ⟨b, jb, cmax, by omega, Or.inl (by omega)⟩
  by_cases u : b.card = 5
  · exact hln n L hsize hlin hcov hcrit hnear0 ⟨b, jb, cmax, by omega, Or.inl (by omega)⟩
  by_cases p : b.card = 4
  · by_cases z : (Finset.univ \ b).card = 6
    · exact hln n L hsize hlin hcov hcrit hnear0 ⟨b, jb, cmax, by omega, Or.inr ⟨p, z⟩⟩
    · have zle : (Finset.univ \ b).card ≤ 5 := by
        have fout : (Finset.univ \ b).card ≤ 6 := by
          have hbmax := cmax b₀ hb₀
          omega
        omega
      exact hsn n L hsize hlin hcov hcrit hnear0 ⟨b, jb, cmax, by omega, Or.inr ⟨p, zle⟩⟩
  · have v : b.card = 3 := by omega
    exact hsn n L hsize hlin hcov hcrit hnear0 ⟨b, jb, cmax, by omega, Or.inl v⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H2_R1

end
