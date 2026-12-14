import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1
import Mathlib

open Finset
open scoped Classical

/- Sort the four colors of each block. A largest fiber of the resulting
map has density at least the reciprocal of the number of all four-tuples. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1.H2 := by
  intro α β k c B Q nonempty rainbow
  have tuple (p : β) (hp : p ∈ Q) : ∃ s : Fin 4 → Fin k, StrictMono s ∧
      ∀ i, ∃ a ∈ B p, c a = s i := by
    let D := (B p).image c
    have h : D.card = 4 := (card_image_iff.mpr (rainbow p hp).2).trans (rainbow p hp).1
    exact ⟨D.orderEmbOfFin h,(D.orderEmbOfFin h).strictMono,
      fun i => mem_image.mp (D.orderEmbOfFin_mem h i)⟩
  obtain ⟨p₀,h₀⟩ := nonempty
  let f (p : β) : Fin 4 → Fin k :=
    if hp : p ∈ Q then (tuple p hp).choose else (tuple p₀ h₀).choose
  have nice (p : β) (hp : p ∈ Q) : StrictMono (f p) ∧ ∀ i, ∃ a ∈ B p, c a = f p i := by
    simp only [f,dif_pos hp]
    exact (tuple p hp).choose_spec
  let D := Q.image f
  let G (s : Fin 4 → Fin k) := Q.filter fun p => f p = s
  obtain ⟨s,hs,mx⟩ := exists_max_image D (fun t => (G t).card)
    ⟨f p₀,mem_image_of_mem f h₀⟩
  obtain ⟨p,hp,e⟩ := mem_image.mp hs
  have bound : Q.card ≤ k^4 * (G s).card := by
    have all : Q.filter (fun p => f p ∈ D) = Q :=
      filter_true_of_mem fun u hu => mem_image_of_mem _ hu
    have cnt : D.card ≤ k^4 := by
      simpa [Fintype.card_fun] using card_le_univ D
    calc
      Q.card = ∑ t ∈ D, (G t).card := by
        unfold G
        rw [sum_card_fiberwise_eq_card_filter,all]
      _ ≤ ∑ _ ∈ D, (G s).card := sum_le_sum mx
      _ ≤ k^4 * (G s).card := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ cnt
  refine ⟨s,G s,e ▸ (nice p hp).1,filter_subset ..,by exact_mod_cast bound,?_⟩
  intro u hu
  obtain ⟨h,e⟩ := mem_filter.mp hu
  rw [← e]
  exact (nice u h).2
