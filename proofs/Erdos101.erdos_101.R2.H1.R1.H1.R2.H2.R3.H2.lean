import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3

/-!
Steiner pair packing. Each line of `A` meets `S` in exactly four points, so it carries
4 * 3 = 12 ordered pairs of distinct points of `S`. Two distinct points determine their line
(`affineSpan_pair_eq_of_mem_of_mem_of_ne`), so the pair sets of distinct lines are disjoint,
and all of them lie in `S.offDiag`, which has `|S|² - |S|` elements.
-/

namespace OMA.P_Erdos101_R2_H1_R1_H1_R2_H2_R3_H2

open EuclideanGeometry Finset
open scoped Classical

lemma line_pairs (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ((S.filter (fun p => p ∈ L)).offDiag).card = 12 := by
  have hc : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := hL.2
  have he : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [he, Set.ncard_coe_finset] at hc
  rw [offDiag_card, hc]

lemma line_eq_of_two {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, -, b, -, -, rfl⟩, -⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

end OMA.P_Erdos101_R2_H1_R1_H1_R2_H2_R3_H2

open EuclideanGeometry Finset OMA.P_Erdos101_R2_H1_R1_H1_R2_H2_R3_H2 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3.H2 := by
  classical
  intro S A hA
  let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hcard : ∀ L ∈ A, (P L).card = 12 := fun L hL => line_pairs S L (hA L hL)
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro L1 h1 L2 h2 hne
    rw [Function.onFun, disjoint_left]
    rintro ⟨p, q⟩ hpq1 hpq2
    simp only [P, mem_offDiag, mem_filter] at hpq1 hpq2
    apply hne
    rw [← line_eq_of_two (hA L1 h1) hpq1.1.2 hpq1.2.1.2 hpq1.2.2,
      line_eq_of_two (hA L2 h2) hpq2.1.2 hpq2.2.1.2 hpq2.2.2]
  have hsub : A.biUnion P ⊆ S.offDiag := by
    intro x hx
    simp only [mem_biUnion, P, mem_offDiag, mem_filter] at hx ⊢
    obtain ⟨L, -, h⟩ := hx
    exact ⟨h.1.1, h.2.1.1, h.2.2⟩
  have h1 : (A.biUnion P).card = 12 * A.card := by
    rw [card_biUnion hdisj, sum_congr rfl hcard, sum_const, smul_eq_mul,
      mul_comm]
  have h2 := card_le_card hsub
  rw [offDiag_card] at h2
  omega
