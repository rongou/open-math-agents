import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6
open Finset

namespace OMA.S142del3

/-- An AP-free subset of `[1, N]` has at most `r k N` elements. -/
lemma card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) : S.card ≤ Erdos142.r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using card_le_card hU

/-- Deleting the first term of every positive-step 3-term progression leaves a 3-AP-free set. -/
lemma free_of_delete {M : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M) :
    ((S \ ((Icc 1 M ×ˢ Icc 1 M).filter
      (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).image Prod.fst : Finset ℕ) :
        Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
  intro T hT hAP
  obtain ⟨a, d, hcard, hterms⟩ := hAP
  exfalso
  have m0 : a ∈ T := by
    rw [hterms]
    exact ⟨0, by norm_num, by simp⟩
  have m1 : a + d ∈ T := by
    rw [hterms]
    exact ⟨1, by norm_num, by simp⟩
  have m2 : a + 2 * d ∈ T := by
    rw [hterms]
    exact ⟨2, by norm_num, by simp⟩
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]
        rintro _ ⟨i, -, rfl⟩
        simp
      · exact Set.singleton_subset_iff.mpr m0
    rw [hs] at hcard
    simp at hcard
  have h0 := mem_sdiff.mp (mem_coe.mp (hT m0))
  have h1 := mem_sdiff.mp (mem_coe.mp (hT m1))
  have h2 := mem_sdiff.mp (mem_coe.mp (hT m2))
  have b0 := mem_Icc.mp (hS h0.1)
  have b1 := mem_Icc.mp (hS h1.1)
  apply h0.2
  refine mem_image.mpr ⟨(a, d), ?_, rfl⟩
  rw [mem_filter, mem_product]
  exact ⟨⟨mem_Icc.mpr ⟨b0.1, b0.2⟩, mem_Icc.mpr ⟨hd, by omega⟩⟩, h0.1, h1.1, h2.1⟩

end OMA.S142del3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6.H1 := by
  intro M S hS hP
  have hsub : S \ ((Icc 1 M ×ˢ Icc 1 M).filter
      (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).image Prod.fst ⊆ Icc 1 M :=
    sdiff_subset.trans hS
  have hr := OMA.S142del3.card_le_maxCard hsub (OMA.S142del3.free_of_delete hS)
  have hc : S.card ≤ (S \ ((Icc 1 M ×ˢ Icc 1 M).filter
      (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).image Prod.fst).card +
      (((Icc 1 M ×ˢ Icc 1 M).filter
      (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).image Prod.fst).card :=
    card_le_card_sdiff_add_card
  have hi : (((Icc 1 M ×ˢ Icc 1 M).filter
      (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).image Prod.fst).card ≤
      ((Icc 1 M ×ˢ Icc 1 M).filter
      (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card :=
    card_image_le
  omega
