import OMAReductions.R_Erdos101_erdos_101_R16_H2_R2
import Mathlib

namespace OMAE101R17
open Finset
open scoped Classical

private lemma balanced_peel {α ι : Type*} [DecidableEq α] (V : Finset α) (I : Finset ι) (C : ι → Finset α) (ρ : ℝ)
    (hC : ∀ w ∈ I, C w ⊆ V ∧ (C w).card = 4) :
    ∃ A ⊆ V, ∃ X ⊆ V,
      3 * I.card ≤ 8 * (I.filter fun w => (A ∩ C w).card = 2).card ∧
      ((I.filter fun w => (A ∩ C w).card = 2).card : ℝ) - ρ * V.card * (V.card - X.card) ≤
        (((I.filter fun w => (A ∩ C w).card = 2).filter fun w => C w ⊆ X).card : ℝ) ∧
      ∀ z ∈ X, ρ * V.card ≤
        ((((I.filter fun w => (A ∩ C w).card = 2).filter fun w => C w ⊆ X).filter fun w => z ∈ C w).card : ℝ) := by
  have hsum : ∑ A ∈ V.powerset, 3 * I.card ≤
      ∑ A ∈ V.powerset, 8 * (I.filter fun w => (A ∩ C w).card = 2).card := by
    rw [sum_const, card_powerset, smul_eq_mul, ← mul_sum]; simp only [card_filter]; rw [sum_comm, mul_sum]
    calc 2 ^ V.card * (3 * I.card) = ∑ _ ∈ I, 3 * 2 ^ V.card := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ ∑ w ∈ I, 8 * ∑ A ∈ V.powerset, if (A ∩ C w).card = 2 then 1 else 0 := sum_le_sum fun w hw => by
          rw [← card_filter]
          have hB := (hC w hw).1; have h4 := (hC w hw).2
          have hcard : 6 * 2 ^ (V.card - 4) ≤ (V.powerset.filter fun A => (A ∩ C w).card = 2).card := by
            have hprod : ((C w).powersetCard 2 ×ˢ (V \ C w).powerset).card = 6 * 2 ^ (V.card - 4) := by
              rw [card_product, card_powersetCard, card_powerset, card_sdiff_of_subset hB, h4]; rfl
            rw [← hprod]
            refine card_le_card_of_injOn (fun p => p.1 ∪ p.2) (fun p hp => ?_) (fun p hp q hq he => ?_)
            · obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hp)
              obtain ⟨h1s, h1c⟩ := mem_powersetCard.mp h1; have h2s := mem_powerset.mp h2
              refine mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr (union_subset (h1s.trans hB) (h2s.trans sdiff_subset)), ?_⟩)
              have : (p.1 ∪ p.2) ∩ C w = p.1 := by
                ext x; simp only [mem_inter, mem_union]
                exact ⟨fun ⟨hx, hxB⟩ => hx.resolve_right fun h => (mem_sdiff.mp (h2s h)).2 hxB, fun h => ⟨Or.inl h, h1s h⟩⟩
              rw [this, h1c]
            · obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hp); obtain ⟨h1', h2'⟩ := mem_product.mp (mem_coe.mp hq)
              have key : ∀ U W : Finset α, U ⊆ C w → W ⊆ V \ C w → (U ∪ W) ∩ C w = U ∧ (U ∪ W) \ C w = W := fun U W hU hW =>
                ⟨by ext x; simp only [mem_inter, mem_union]; exact ⟨fun ⟨hx, hxB⟩ => hx.resolve_right fun h => (mem_sdiff.mp (hW h)).2 hxB, fun h => ⟨Or.inl h, hU h⟩⟩,
                 by ext x; simp only [mem_sdiff, mem_union]; exact ⟨fun ⟨hx, hxB⟩ => hx.resolve_left fun h => hxB (hU h), fun h => ⟨Or.inr h, (mem_sdiff.mp (hW h)).2⟩⟩⟩
              have k1 := key _ _ (mem_powersetCard.mp h1).1 (mem_powerset.mp h2)
              have k2 := key _ _ (mem_powersetCard.mp h1').1 (mem_powerset.mp h2')
              dsimp at he; exact Prod.ext (by rw [← k1.1, ← k2.1, he]) (by rw [← k1.2, ← k2.2, he])
          have h16 : 2 ^ V.card = 16 * 2 ^ (V.card - 4) := by
            have := card_le_card hB; rw [h4] at this
            rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
          omega
  obtain ⟨A, hA, hbal⟩ := exists_le_of_sum_le ⟨∅, empty_mem_powerset V⟩ hsum
  set I1 := I.filter fun w => (A ∩ C w).card = 2 with hI1
  set Fam := V.powerset.filter fun X => (I1.card : ℝ) - ρ * V.card * (V.card - X.card) ≤ ((I1.filter fun w => C w ⊆ X).card : ℝ)
  have hPF : V ∈ Fam := mem_filter.mpr ⟨mem_powerset_self V, by
    rw [filter_true_of_mem fun w hw => (hC w (mem_filter.mp hw).1).1]; simp [I1]⟩
  obtain ⟨X, hXF, hXmin⟩ := exists_min_image Fam card ⟨V, hPF⟩
  obtain ⟨hXP, hXpot⟩ := mem_filter.mp hXF
  refine ⟨A, mem_powerset.mp hA, X, mem_powerset.mp hXP, hbal, hXpot, fun z hz => ?_⟩
  by_contra hlt
  have hW' : I1.filter (fun w => C w ⊆ X.erase z) = (I1.filter fun w => C w ⊆ X).filter fun w => z ∉ C w := by
    ext w; simp only [mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans (erase_subset _ _)⟩, fun hzC => notMem_erase z X (h2 hzC)⟩,
      fun ⟨⟨h1, h2⟩, hzC⟩ => ⟨h1, fun x hx => mem_erase.mpr ⟨fun h => hzC (h ▸ hx), h2 hx⟩⟩⟩
  have hsplitR : (((I1.filter fun w => C w ⊆ X).filter fun w => z ∈ C w).card : ℝ) +
      (((I1.filter fun w => C w ⊆ X).filter fun w => z ∉ C w).card : ℝ) =
      ((I1.filter fun w => C w ⊆ X).card : ℝ) := by exact_mod_cast card_filter_add_card_filter_not _
  have hX1 : 1 ≤ X.card := card_pos.mpr ⟨z, hz⟩
  have hmem : X.erase z ∈ Fam := mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hXP)), by
    rw [hW', card_erase_of_mem hz, Nat.cast_sub hX1, Nat.cast_one]; nlinarith⟩
  have := hXmin _ hmem; rw [card_erase_of_mem hz] at this; omega

end OMAE101R17

open Finset EuclideanGeometry in open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R2.H1 := fun V W ε hε hW hdense => by
  set C : AffineSubspace ℝ ℝ² → Finset ℝ² := fun w => V.filter fun v => v ∈ w
  have hC : ∀ w ∈ W, C w ⊆ V ∧ (C w).card = 4 := fun w hw => ⟨filter_subset _ _, hW w hw⟩
  obtain ⟨A, hAV, X, hXV, hbal, hXpot, hdeg⟩ := OMAE101R17.balanced_peel V W C (3 * ε / 16) hC
  set W1 := W.filter fun w => (A ∩ C w).card = 2 with hW1
  change 3 * W.card ≤ 8 * W1.card at hbal
  change (W1.card : ℝ) - 3 * ε / 16 * V.card * (V.card - X.card) ≤ ((W1.filter fun w => C w ⊆ X).card : ℝ) at hXpot
  change ∀ z ∈ X, 3 * ε / 16 * V.card ≤ (((W1.filter fun w => C w ⊆ X).filter fun w => z ∈ C w).card : ℝ) at hdeg
  have hkey : ∀ w ∈ W1.filter (fun w => C w ⊆ X), ∀ Y ⊆ V,
      (Y ∩ X).filter (fun v => v ∈ w) = Y ∩ C w := fun w hw Y hY => by
    have hCX := (mem_filter.mp hw).2; ext v; simp only [mem_filter, mem_inter, C]
    exact ⟨fun ⟨⟨hvY, _⟩, hv⟩ => ⟨hvY, hY hvY, hv⟩, fun ⟨hvY, hvV, hv⟩ => ⟨⟨hvY, hCX (mem_filter.mpr ⟨hvV, hv⟩)⟩, hv⟩⟩
  refine ⟨A ∩ X, (V \ A) ∩ X, W1.filter fun w => C w ⊆ X, inter_subset_left.trans hAV,
    inter_subset_left.trans sdiff_subset,
    disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1,
    (filter_subset _ _).trans (filter_subset _ _), ?_, fun w hw => ?_, fun v hv => ?_⟩
  · have hbalR : (3 : ℝ) * W.card ≤ 8 * W1.card := by exact_mod_cast hbal
    have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
    have hρ : 0 ≤ 3 * ε / 16 * (V.card : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (V.card : ℝ) - X.card ≤ V.card by linarith) hρ]
  · obtain ⟨hw1, _⟩ := mem_filter.mp hw; obtain ⟨hwW, hA2⟩ := mem_filter.mp hw1
    refine ⟨by rw [hkey w hw A hAV, hA2], ?_⟩
    rw [hkey w hw (V \ A) sdiff_subset, show (V \ A) ∩ C w = C w \ (A ∩ C w) by
      ext v; simp only [mem_inter, mem_sdiff]
      exact ⟨fun ⟨⟨_, hA⟩, hCv⟩ => ⟨hCv, fun h => hA h.1⟩, fun ⟨hCv, h⟩ => ⟨⟨(hC w hwW).1 hCv, fun hA => h ⟨hA, hCv⟩⟩, hCv⟩⟩,
      card_sdiff_of_subset inter_subset_right, (hC w hwW).2, hA2]
  · have hvX : v ∈ X := by rcases mem_union.mp hv with h | h <;> exact (mem_inter.mp h).2
    have e : (W1.filter fun w => C w ⊆ X).filter (fun w => v ∈ C w) =
        (W1.filter fun w => C w ⊆ X).filter fun w => v ∈ w :=
      filter_congr fun w _ => by simp only [C, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hXV hvX, h⟩⟩
    rw [← e]; exact hdeg v hvX
