import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1_H1_R1
import Mathlib
namespace OMAProof99640H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1_H1_R1.H1 := by
  intro s n hs V hV G hG h3
  classical
  have key : ∀ W : Finset ℝ², W ⊆ V → ∀ H ⊆ G, (∀ L ∈ H, 3 ≤ (W.filter (fun p => p ∈ L)).card) →
      n ^ 2 + 2 * n * W.card ≤ 2 * s * H.card →
      ∃ V' ⊆ V, ∃ G' ⊆ G, n ^ 2 ≤ 2 * s * G'.card ∧
        (∀ L ∈ G', 3 ≤ (V'.filter (fun p => p ∈ L)).card) ∧
        ∀ p ∈ V', n ≤ s * (G'.filter (fun L => p ∈ L)).card := by
    intro W
    induction W using Finset.strongInduction with
    | H W ih =>
    intro hWV H hHG hH3 hinv
    by_cases hlow : ∃ p ∈ W, s * (H.filter (fun L => p ∈ L)).card < n
    · obtain ⟨p, hpW, hp⟩ := hlow
      have hsplit := Finset.card_filter_add_card_filter_not (s := H) (fun L => p ∈ L)
      have hcW := Finset.card_erase_add_one hpW
      refine ih (W.erase p) (Finset.erase_ssubset hpW) ((Finset.erase_subset p W).trans hWV)
        (H.filter (fun L => p ∉ L)) ((Finset.filter_subset _ _).trans hHG) ?_ ?_
      · intro L hL
        obtain ⟨hLH, hpL⟩ := Finset.mem_filter.mp hL
        have e : (W.erase p).filter (fun x => x ∈ L) = W.filter (fun x => x ∈ L) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hx⟩, hxL⟩; exact ⟨hx, hxL⟩
          · rintro ⟨hx, hxL⟩; exact ⟨⟨fun h => hpL (h ▸ hxL), hx⟩, hxL⟩
        rw [e]
        exact hH3 L hLH
      · have e1 : n * W.card = n * (W.erase p).card + n := by rw [← hcW]; ring
        have e2 : s * H.card = s * (H.filter (fun L => p ∈ L)).card +
            s * (H.filter (fun L => p ∉ L)).card := by rw [← hsplit]; ring
        nlinarith
    · push Not at hlow
      refine ⟨W, hWV, H, hHG, ?_, hH3, hlow⟩
      nlinarith
  apply key V (subset_refl _) G (subset_refl _) h3
  calc n ^ 2 + 2 * n * V.card = n * n + n * (2 * V.card) := by ring
    _ ≤ n * n + n * n := Nat.add_le_add_left (Nat.mul_le_mul_left _ hV) _
    _ = 2 * n ^ 2 := by ring
    _ ≤ 2 * (s * G.card) := Nat.mul_le_mul_left _ hG
    _ = 2 * s * G.card := by ring

end OMAProof99640H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1_H1_R1.H1 := OMAProof99640H1.main
