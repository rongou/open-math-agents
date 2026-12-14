import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7
open Finset

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R7.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R7
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): basic facts about `Erdos142.r` (max AP-free subset of `[1, N]`). -/

private lemma od_r_le {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) : S.card ≤ Erdos142.r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro x ⟨T, hT, -, rfl⟩
    simpa using card_le_card hT
  · exact ⟨S, hS, hf, rfl⟩

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7.H1
  intro k N S hk hS hP
  classical
  set P := (Icc 1 N ×ˢ Icc 1 N).filter
    (fun p => ∀ i < k - 1, p.1 + i * p.2 ∈ S) with hPdef
  have hc1 : S.card ≤ (S \ P.image Prod.fst).card + (P.image Prod.fst).card := by
    first
    | exact card_le_card_sdiff_add_card
    | (rw [card_sdiff_add_card]; exact card_le_card subset_union_left)
  have hc2 : (P.image Prod.fst).card ≤ P.card := card_image_le
  have hfree : (((S \ P.image Prod.fst : Finset ℕ)) : Set ℕ).IsAPOfLengthFree ((k - 1 : ℕ) : ℕ∞) := by
    intro t ht hap
    exfalso
    obtain ⟨a, d, hc, heq⟩ := hap
    have hmem : ∀ n : ℕ, n < k - 1 → a + n • d ∈ t := by
      intro n hn
      rw [heq]
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    have hd : d ≠ 0 := by
      rintro rfl
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, smul_zero, add_zero]
        constructor
        · rintro ⟨n, -, rfl⟩
          rfl
        · rintro rfl
          exact ⟨0, by exact_mod_cast (show 0 < k - 1 by omega), rfl⟩
      rw [ht1] at hc
      change Set.encard _ = _ at hc
      rw [Set.encard_singleton] at hc
      have : (1 : ℕ) = k - 1 := by exact_mod_cast hc
      omega
    have hall : ∀ n : ℕ, n < k - 1 → a + n * d ∈ S \ P.image Prod.fst := by
      intro n hn
      have := ht (hmem n hn)
      rw [smul_eq_mul] at this
      exact mem_coe.mp this
    have m0 := mem_sdiff.mp (hall 0 (by omega))
    have m1 := mem_sdiff.mp (hall 1 (by omega))
    simp only [zero_mul, add_zero, one_mul] at m0 m1
    apply m0.2
    refine mem_image.mpr ⟨(a, d), ?_, rfl⟩
    have ha := mem_Icc.mp (hS m0.1)
    have ha2 := mem_Icc.mp (hS m1.1)
    simp only [hPdef, mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨ha.1, ha.2⟩, by omega, by omega⟩, fun i hi => (mem_sdiff.mp (hall i hi)).1⟩
  have hr := od_r_le (sdiff_subset.trans hS) hfree
  omega

end ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7.H1 := ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H1.leaf
