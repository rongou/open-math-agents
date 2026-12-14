import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1
open Finset

-- Credit: @Oceanswave
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1.H1 := by
  intro Z Q h5 hQ
  have hsum : ∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card = 4 * Q.card := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter, filter_mem_eq_inter]
    rw [sum_congr rfl fun F hF => by rw [inter_eq_right.2 (hQ F hF).1, (hQ F hF).2.1]]
    simp [mul_comm]
  refine ⟨?_, ?_, hsum, ?_⟩
  · let pairs : Finset ℂ → Finset (ℂ × ℂ) := fun F => F.offDiag
    have hdisj : (Q : Set (Finset ℂ)).PairwiseDisjoint pairs := by
      intro F1 hF1 F2 hF2 hne
      refine disjoint_left.mpr fun uv huv1 huv2 => ?_
      obtain ⟨hu1, hv1, huv⟩ := mem_offDiag.mp huv1
      obtain ⟨hu2, hv2, _⟩ := mem_offDiag.mp huv2
      exact hne (OMA.R_Erdos101_erdos_101_R11.complex_quad_unique_of_two_pts h5
        (hQ F1 hF1).1 (hQ F1 hF1).2.1 (hQ F1 hF1).2.2
        (hQ F2 hF2).1 (hQ F2 hF2).2.1 (hQ F2 hF2).2.2 huv hu1 hv1 hu2 hv2)
    have hcard : ∀ F ∈ Q, (pairs F).card = 12 := fun F hF => by
      dsimp only [pairs]; rw [offDiag_card, (hQ F hF).2.1]
    have hsub : Q.biUnion pairs ⊆ Z.offDiag := by
      intro uv huv
      obtain ⟨F, hFQ, huvF⟩ := mem_biUnion.mp huv
      obtain ⟨hu, hv, hne⟩ := mem_offDiag.mp huvF
      exact mem_offDiag.mpr ⟨(hQ F hFQ).1 hu, (hQ F hFQ).1 hv, hne⟩
    calc 12 * Q.card = ∑ F ∈ Q, (pairs F).card := by
          rw [sum_congr rfl hcard]; simp [mul_comm]
      _ = (Q.biUnion pairs).card := (card_biUnion hdisj).symm
      _ ≤ Z.offDiag.card := card_le_card hsub
      _ = Z.card * Z.card - Z.card := offDiag_card (s := Z)
      _ = Z.card * (Z.card - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  · intro z hz
    let Qz := Q.filter (fun F => z ∈ F)
    let stars : Finset ℂ → Finset ℂ := fun F => F.erase z
    have hdisj : (Qz : Set (Finset ℂ)).PairwiseDisjoint stars := by
      intro F1 hF1 F2 hF2 hne
      refine disjoint_left.mpr fun w hw1 hw2 => ?_
      obtain ⟨hwz, hw1F⟩ := mem_erase.mp hw1
      obtain ⟨_, hw2F⟩ := mem_erase.mp hw2
      obtain ⟨hF1Q, hz1⟩ := mem_filter.mp hF1
      obtain ⟨hF2Q, hz2⟩ := mem_filter.mp hF2
      exact hne (OMA.R_Erdos101_erdos_101_R11.complex_quad_unique_of_two_pts h5
        (hQ F1 hF1Q).1 (hQ F1 hF1Q).2.1 (hQ F1 hF1Q).2.2
        (hQ F2 hF2Q).1 (hQ F2 hF2Q).2.1 (hQ F2 hF2Q).2.2 hwz.symm hz1 hw1F hz2 hw2F)
    have hcard : ∀ F ∈ Qz, (stars F).card = 3 := fun F hF => by
      dsimp only [stars]
      obtain ⟨hFQ, hzF⟩ := mem_filter.mp hF
      rw [card_erase_of_mem hzF, (hQ F hFQ).2.1]
    have hsub : Qz.biUnion stars ⊆ Z.erase z := by
      intro w hw
      obtain ⟨F, hFQz, hwF⟩ := mem_biUnion.mp hw
      obtain ⟨hwz, hwF'⟩ := mem_erase.mp hwF
      exact mem_erase.mpr ⟨hwz, (hQ F (mem_filter.mp hFQz).1).1 hwF'⟩
    calc 3 * Qz.card = ∑ F ∈ Qz, (stars F).card := by
          rw [sum_congr rfl hcard]; simp [mul_comm]
      _ = (Qz.biUnion stars).card := (card_biUnion hdisj).symm
      _ ≤ (Z.erase z).card := card_le_card hsub
      _ = Z.card - 1 := card_erase_of_mem hz
  · let f : ℂ → ℕ := fun z => (Q.filter (fun F => z ∈ F)).card
    have hcs := sum_mul_sq_le_sq_mul_sq Z (fun z => (f z : ℝ)) (fun _ => (1 : ℝ))
    have h1 : (∑ z ∈ Z, (f z : ℝ) * 1) = 4 * (Q.card : ℝ) := by simpa using (by exact_mod_cast hsum : (∑ z ∈ Z, (f z : ℝ)) = 4 * (Q.card : ℝ))
    have h2 : (∑ _z ∈ Z, (1 : ℝ) ^ 2) = (Z.card : ℝ) := by simp
    rw [h1, h2] at hcs
    have hreal : (16 : ℝ) * (Q.card : ℝ) ^ 2 ≤ (Z.card : ℝ) * ∑ z ∈ Z, (f z : ℝ) ^ 2 := by
      nlinarith
    exact_mod_cast hreal
