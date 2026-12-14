import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2
import Mathlib

open EuclideanGeometry
open scoped Classical

-- Geometry helpers adapted from the four-line packing proofs by @DPS0340.
private lemma line_eq_of_two_pts {S : Finset ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma card_inter_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_filter, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2.H1 := by
  classical
  intro τ hτ S T hTS _ hsize hstars
  let F := (four_lines_finite S).toFinset.filter
    (fun L => ∃ p ∈ T, p ∈ L)
  let tr (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have valid {L} (hL : L ∈ F) : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL).1
  have four {L} (hL : L ∈ F) : (tr L).card = 4 := card_inter_eq_four (valid hL)
  have unique {L M} (hL : L ∈ F) (hM : M ∈ F)
      (h : 1 < (tr L ∩ tr M).card) : L = M := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h
    exact line_eq_of_two_pts (valid hL) (valid hM) hpq
      (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hq).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).2
  refine ⟨F.image tr, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · have degree (p) (hp : p ∈ T) :
          τ * S.card ≤ ((F.filter (fun L => p ∈ L)).card : ℝ) := by
        obtain ⟨A, hA, ha⟩ := hstars p hp
        apply hA.trans
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro L hL
        obtain ⟨hi, hv⟩ := ha L hL
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(four_lines_finite S).mem_toFinset.mpr hv, p, hp, hi⟩, hi⟩
      have upper : (∑ p ∈ T, (F.filter (fun L => p ∈ L)).card) ≤ 4 * F.card := by
        calc
          _ = ∑ L ∈ F, (T.filter (fun p => p ∈ L)).card :=
            (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)).symm
          _ ≤ ∑ _L ∈ F, 4 := Finset.sum_le_sum fun L hL =>
            (Finset.card_le_card (Finset.filter_subset_filter _ hTS)).trans (four hL).le
          _ = _ := by simp [mul_comm]
      have bound : (∑ p ∈ T, ((F.filter (fun L => p ∈ L)).card : ℝ)) ≤ 4 * F.card := by
        exact_mod_cast upper
      have lower := Finset.sum_le_sum degree
      simp only [Finset.sum_const, nsmul_eq_mul] at lower
      nlinarith only [mul_le_mul_of_nonneg_right hsize (show 0 ≤ τ * S.card by positivity),
        lower, bound]
    · intro L hL M hM he
      apply unique hL hM
      rw [← he, Finset.inter_self, four hL]
      decide
  · rintro _ he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨p, hp, hi⟩ := (Finset.mem_filter.mp hL).2
    exact ⟨Finset.filter_subset _ _, four hL,
      p, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hTS hp, hi⟩, hp⟩⟩
  · intro e he f hf hne
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hf
    exact le_of_not_gt fun h => hne (congrArg tr (unique hL hM h))
  · intro e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a, _, b, _, _, h⟩ := (valid hL).1
    have col : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
      rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
      refine ⟨b -ᵥ a, fun x hx => ?_⟩
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
    rw [h] at col
    exact col.subset fun x hx => (Finset.mem_filter.mp hx).2
