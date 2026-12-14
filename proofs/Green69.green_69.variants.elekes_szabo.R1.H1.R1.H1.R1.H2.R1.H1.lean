import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
The conic itself witnesses `OnCubic`: it is a nonzero polynomial (being irreducible) of total
degree `2 ≤ 3`, and it vanishes on every point of `B`. So any ten points of `B` lie on a cubic,
and `B` has ten points as soon as `9 < #B`.
-/

theorem OMA.solution :
    OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k _
  refine ⟨9, ?_⟩
  intro B hB _ hG _
  obtain ⟨G, hirr, hdeg, hvan⟩ := hG
  obtain ⟨S, hSB, hS⟩ := Finset.exists_subset_card_eq (show 10 ≤ B.card by omega)
  refine ⟨S, hSB, hS, ?_⟩
  unfold Green69.OnCubic
  exact ⟨G, hirr.ne_zero, by omega, fun a ha => hvan a (hSB ha)⟩
