import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2
open Finset

/-!
# Proof of Erdos101.erdos_101.R2.H1.R2.H2.R2.H1

Iterative minimum-degree vertex peeling across the union `U = V0 ∪ V1 ∪ V2 ∪ V3` deletes
at most `|S| * ((ρ / 2) * |S|)` lines while preserving the exact single-point intersection
of every surviving line with each of the four parts. The pencil bound on four-point lines
then forces each surviving part to have cardinality at least `(ρ / 2) * |S|`.

Credit: @DPS0340
-/

namespace Proof40245H2R2H1

open EuclideanGeometry
open scoped Classical

private lemma filter_erase_inter_of_not_mem {W V : Finset ℝ²} {p : ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hpL : p ∉ L) :
    ((W.erase p ∩ V).filter (fun q => q ∈ L)) = (W ∩ V).filter (fun q => q ∈ L) := by
  ext q
  simp only [mem_filter, mem_inter, mem_erase]
  constructor
  · rintro ⟨⟨⟨_, hqW⟩, hqV⟩, hqL⟩; exact ⟨⟨hqW, hqV⟩, hqL⟩
  · rintro ⟨⟨hqW, hqV⟩, hqL⟩
    refine ⟨⟨⟨?_, hqW⟩, hqV⟩, hqL⟩
    rintro rfl
    exact hpL hqL

private lemma four_card_S {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma pencil_le_card {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²} (hp : p ∈ S) :
    (B.filter (fun L => p ∈ L)).card ≤ S.card := by
  let P := B.filter (fun L => p ∈ L)
  let others : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLB, hpL⟩ := mem_filter.mp hL
    obtain ⟨hMB, hpM⟩ := mem_filter.mp hM
    refine disjoint_left.mpr fun q hqL hqM => ?_
    obtain ⟨hqp, hqL'⟩ := mem_erase.mp hqL
    have hqM' := (mem_erase.mp hqM).2
    have hL1 := OMA.R_Erdos101_erdos_101_R2_H1_R2.line_eq_of_mem_linesWithPointsFor
      (hB L hLB) hpL (mem_filter.mp hqL').2 hqp.symm
    have hM1 := OMA.R_Erdos101_erdos_101_R2_H1_R2.line_eq_of_mem_linesWithPointsFor
      (hB M hMB) hpM (mem_filter.mp hqM').2 hqp.symm
    exact hne (hL1.symm.trans hM1)
  have hcard : ∀ L ∈ P, 1 ≤ (others L).card := by
    intro L hL
    obtain ⟨hLB, hpL⟩ := mem_filter.mp hL
    have h4 := four_card_S (hB L hLB)
    dsimp [others]
    rw [card_erase_of_mem (mem_filter.mpr ⟨hp, hpL⟩), h4]
    omega
  have hsub : P.biUnion others ⊆ S := by
    intro q hq
    obtain ⟨L, _, hq'⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp (mem_erase.mp hq').2).1
  calc P.card = ∑ _L ∈ P, 1 := by simp
    _ ≤ ∑ L ∈ P, (others L).card := sum_le_sum hcard
    _ = (P.biUnion others).card := (card_biUnion hdisj).symm
    _ ≤ S.card := card_le_card hsub

private lemma part_size_of_rainbow {S W : Finset ℝ²} (hWS : W ⊆ S) (hn : 0 < S.card)
    {B : Finset (AffineSubspace ℝ ℝ²)} {η : ℝ}
    (hBfour : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hBmeet : ∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1)
    (hBdense : η * (S.card : ℝ) ^ 2 ≤ B.card) :
    η * S.card ≤ W.card := by
  have hsub : B ⊆ W.biUnion (fun p => B.filter (fun L => p ∈ L)) := by
    intro L hL
    have hpos : 0 < (W.filter (fun p => p ∈ L)).card := by rw [hBmeet L hL]; omega
    obtain ⟨p, hp⟩ := card_pos.mp hpos
    obtain ⟨hpW, hpL⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨p, hpW, mem_filter.mpr ⟨hL, hpL⟩⟩
  have hcard : B.card ≤ W.card * S.card := by
    calc B.card ≤ (W.biUnion (fun p => B.filter (fun L => p ∈ L))).card := card_le_card hsub
      _ ≤ ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card := card_biUnion_le
      _ ≤ ∑ _p ∈ W, S.card := sum_le_sum fun p hp => pencil_le_card hBfour (hWS hp)
      _ = W.card * S.card := by simp
  have hcardR : (B.card : ℝ) ≤ (W.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hcard
  have hnR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hn
  nlinarith only [hBdense, hcardR, hnR]

theorem h1 : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2.H1 := by
  intro ρ hρ S hS1 _ V0 V1 V2 V3 hV0 hV1 hV2 hV3 _ _ _ _ _ _ A hAdense hA
  let U := V0 ∪ V1 ∪ V2 ∪ V3
  have hUS : U ⊆ S := by
    intro p hp
    simp only [U, mem_union] at hp
    rcases hp with ((hp0 | hp1) | hp2) | hp3
    · exact hV0 hp0
    · exact hV1 hp1
    · exact hV2 hp2
    · exact hV3 hp3
  have peel : ∀ k : ℕ, ∀ W : Finset ℝ², W.card = k → W ⊆ U →
      ∀ C : Finset (AffineSubspace ℝ ℝ²), C ⊆ A →
        (A.card : ℝ) ≤ (C.card : ℝ) + ((ρ / 2) * S.card) * ((U.card - W.card : ℕ) : ℝ) →
        (∀ L ∈ C,
          ((W ∩ V0).filter (fun p => p ∈ L)).card = 1 ∧
          ((W ∩ V1).filter (fun p => p ∈ L)).card = 1 ∧
          ((W ∩ V2).filter (fun p => p ∈ L)).card = 1 ∧
          ((W ∩ V3).filter (fun p => p ∈ L)).card = 1) →
        ∃ W' ⊆ W, ∃ C' ⊆ C,
          (A.card : ℝ) ≤ (C'.card : ℝ) + ((ρ / 2) * S.card) * ((U.card - W'.card : ℕ) : ℝ) ∧
          (∀ L ∈ C',
            ((W' ∩ V0).filter (fun p => p ∈ L)).card = 1 ∧
            ((W' ∩ V1).filter (fun p => p ∈ L)).card = 1 ∧
            ((W' ∩ V2).filter (fun p => p ∈ L)).card = 1 ∧
            ((W' ∩ V3).filter (fun p => p ∈ L)).card = 1) ∧
          (∀ p ∈ W', (ρ / 2) * S.card ≤ (C'.filter (fun L => p ∈ L)).card) := by
    intro k
    induction k with
    | zero =>
      intro W hWcard _ C _ hinv hrb
      refine ⟨W, Subset.rfl, C, Subset.rfl, hinv, hrb, ?_⟩
      intro p hp
      exact absurd hp (by rw [card_eq_zero.mp hWcard]; simp)
    | succ k ih =>
      intro W hWcard hWU C hCA hinv hrb
      by_cases hdeg : ∀ p ∈ W, (ρ / 2) * S.card ≤ (C.filter (fun L => p ∈ L)).card
      · exact ⟨W, Subset.rfl, C, Subset.rfl, hinv, hrb, hdeg⟩
      · push Not at hdeg
        obtain ⟨p, hpW, hpdeg⟩ := hdeg
        let W1 := W.erase p
        let C1 := C.filter (fun L => p ∉ L)
        have hW1card : W1.card = k := by
          dsimp [W1]; rw [card_erase_of_mem hpW, hWcard]; omega
        have hW1U : W1 ⊆ U := (erase_subset p W).trans hWU
        have hC1A : C1 ⊆ A := (filter_subset _ C).trans hCA
        have hWUcard : W.card ≤ U.card := card_le_card hWU
        have hdiffNat : U.card - W1.card = (U.card - W.card) + 1 := by omega
        have hdiffR : ((U.card - W1.card : ℕ) : ℝ) = ((U.card - W.card : ℕ) : ℝ) + 1 := by
          exact_mod_cast hdiffNat
        have hCsplit : (C.filter (fun L => p ∈ L)).card + C1.card = C.card := by
          dsimp [C1]; exact card_filter_add_card_filter_not (s := C) (fun L => p ∈ L)
        have hCsplitR : ((C.filter (fun L => p ∈ L)).card : ℝ) + (C1.card : ℝ) = (C.card : ℝ) := by
          exact_mod_cast hCsplit
        have hinv1 : (A.card : ℝ) ≤ (C1.card : ℝ) + ((ρ / 2) * S.card) * ((U.card - W1.card : ℕ) : ℝ) := by
          rw [hdiffR]; nlinarith only [hinv, hCsplitR, hpdeg]
        have hrb1 : ∀ L ∈ C1,
            ((W1 ∩ V0).filter (fun q => q ∈ L)).card = 1 ∧
            ((W1 ∩ V1).filter (fun q => q ∈ L)).card = 1 ∧
            ((W1 ∩ V2).filter (fun q => q ∈ L)).card = 1 ∧
            ((W1 ∩ V3).filter (fun q => q ∈ L)).card = 1 := by
          intro L hL
          obtain ⟨hLC, hpL⟩ := mem_filter.mp hL
          obtain ⟨h0, h1, h2, h3⟩ := hrb L hLC
          dsimp [W1]
          rw [filter_erase_inter_of_not_mem hpL, filter_erase_inter_of_not_mem hpL,
              filter_erase_inter_of_not_mem hpL, filter_erase_inter_of_not_mem hpL]
          exact ⟨h0, h1, h2, h3⟩
        obtain ⟨W', hW'W1, C', hC'C1, hinv', hrb', hdeg'⟩ :=
          ih W1 hW1card hW1U C1 hC1A hinv1 hrb1
        exact ⟨W', hW'W1.trans (erase_subset p W),
          C', hC'C1.trans (filter_subset _ C), hinv', hrb', hdeg'⟩
  have hUV0 : U ∩ V0 = V0 := inter_eq_right.mpr fun p hp => by
    simp only [U, mem_union]; left; left; left; exact hp
  have hUV1 : U ∩ V1 = V1 := inter_eq_right.mpr fun p hp => by
    simp only [U, mem_union]; left; left; right; exact hp
  have hUV2 : U ∩ V2 = V2 := inter_eq_right.mpr fun p hp => by
    simp only [U, mem_union]; left; right; exact hp
  have hUV3 : U ∩ V3 = V3 := inter_eq_right.mpr fun p hp => by
    simp only [U, mem_union]; right; exact hp
  have hrb0 : ∀ L ∈ A,
      ((U ∩ V0).filter (fun p => p ∈ L)).card = 1 ∧
      ((U ∩ V1).filter (fun p => p ∈ L)).card = 1 ∧
      ((U ∩ V2).filter (fun p => p ∈ L)).card = 1 ∧
      ((U ∩ V3).filter (fun p => p ∈ L)).card = 1 := by
    rw [hUV0, hUV1, hUV2, hUV3]
    exact fun L hL => (hA L hL).2
  obtain ⟨W', _, A', hA'A, hinv', hrb', hdeg'⟩ :=
    peel U.card U rfl Subset.rfl A Subset.rfl (by simp) hrb0
  have hA'dense : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ A'.card := by
    have hdiffle : U.card - W'.card ≤ S.card :=
      (Nat.sub_le U.card W'.card).trans (card_le_card hUS)
    have hdiffleR : ((U.card - W'.card : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hdiffle
    have hmul : ((ρ / 2) * (S.card : ℝ)) * ((U.card - W'.card : ℕ) : ℝ) ≤
        ((ρ / 2) * (S.card : ℝ)) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hdiffleR (by positivity)
    nlinarith only [hAdense, hinv', hmul]
  have hA'four : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L hL => (hA L (hA'A hL)).1
  have hW0S : W' ∩ V0 ⊆ S := inter_subset_right.trans hV0
  have hW1S : W' ∩ V1 ⊆ S := inter_subset_right.trans hV1
  have hW2S : W' ∩ V2 ⊆ S := inter_subset_right.trans hV2
  have hW3S : W' ∩ V3 ⊆ S := inter_subset_right.trans hV3
  refine ⟨W' ∩ V0, W' ∩ V1, W' ∩ V2, W' ∩ V3,
    inter_subset_right, inter_subset_right,
    inter_subset_right, inter_subset_right,
    part_size_of_rainbow hW0S (by omega) hA'four (fun L hL => (hrb' L hL).1) hA'dense,
    part_size_of_rainbow hW1S (by omega) hA'four (fun L hL => (hrb' L hL).2.1) hA'dense,
    part_size_of_rainbow hW2S (by omega) hA'four (fun L hL => (hrb' L hL).2.2.1) hA'dense,
    part_size_of_rainbow hW3S (by omega) hA'four (fun L hL => (hrb' L hL).2.2.2) hA'dense,
    A', hA'A, hA'dense, fun L hL => ⟨hA'four L hL, hrb' L hL⟩, ?_⟩
  intro p hp
  apply hdeg' p
  simp only [mem_union, mem_inter] at hp
  rcases hp with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h

end Proof40245H2R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2.H1 :=
  Proof40245H2R2H1.h1
