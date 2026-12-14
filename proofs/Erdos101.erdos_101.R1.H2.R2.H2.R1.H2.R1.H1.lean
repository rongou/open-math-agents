import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1
-- Credit: @HomelessNoodles
-- H1 := ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),     (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ S.card

/-
A line through two distinct points p, q with the same second coordinate is the level set of that
coordinate: its points are lineMap p q t, whose second coordinate is p 1, and conversely a point r
with r 1 = p 1 is lineMap p q t for t = (r 0 - p 0) / (q 0 - p 0). So the counted lines are
horizontal; two of them through a common point have the same level and coincide. Hence their point
sets in S, which have exactly 4 elements each, are pairwise disjoint subsets of S.
-/

open EuclideanGeometry

lemma horiz_mem_iff {p q r : ℝ²} (hpq : p ≠ q) (hy : p 1 = q 1) :
    r ∈ line[ℝ, p, q] ↔ r 1 = p 1 := by
  have h0 : p 0 ≠ q 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · exact h
    · exact hy
  have h0' : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
  constructor
  · intro hr
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
    simp [AffineMap.lineMap_apply, hy]
  · intro hr
    have hrep : AffineMap.lineMap p q ((r 0 - p 0) / (q 0 - p 0)) = r := by
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply]
        field_simp
        ring
      · simp [AffineMap.lineMap_apply, hr, hy]
    rw [← hrep]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

lemma line_eq_of_mem {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) : L = line[ℝ, p, q] := by
  simp only [linesWithPointsFor, Set.mem_ofPred_eq] at hL
  obtain ⟨⟨p₀, -, q₀, -, -, hL₀⟩, -⟩ := hL
  subst hL₀
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq).symm

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro S A hA
  classical
  set C := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1) with hC
  have hS4 : ∀ L ∈ C, (S.filter (fun x => x ∈ L)).card = 4 := by
    intro L hL
    have hmem := hA L (Finset.mem_filter.mp hL).1
    simp only [linesWithPointsFor, Set.mem_ofPred_eq] at hmem
    rw [← hmem.2, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [and_comm]
  have hdisj : (C : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => S.filter (fun x => x ∈ L)) := by
    intro L hL L' hL' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨hLA, p, -, q, -, hpL, hqL, hpq, hy⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
    obtain ⟨hLA', p', -, q', -, hpL', hqL', hpq', hy'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL')
    have hrL := (Finset.mem_filter.mp hr).2
    have hrL' := (Finset.mem_filter.mp hr').2
    have hLe := line_eq_of_mem (hA L hLA) hpL hqL hpq
    have hLe' := line_eq_of_mem (hA L' hLA') hpL' hqL' hpq'
    rw [hLe] at hrL
    rw [hLe'] at hrL'
    have hr1 := (horiz_mem_iff hpq hy).mp hrL
    have hr1' := (horiz_mem_iff hpq' hy').mp hrL'
    have hp'in : p' ∈ line[ℝ, p, q] := (horiz_mem_iff hpq hy).mpr (by rw [← hr1, hr1'])
    have hq'in : q' ∈ line[ℝ, p, q] := (horiz_mem_iff hpq hy).mpr (by rw [← hr1, hr1', hy'])
    apply hne
    rw [hLe, hLe', affineSpan_pair_eq_of_mem_of_mem_of_ne hp'in hq'in hpq']
  calc 4 * C.card = ∑ L ∈ C, (S.filter (fun x => x ∈ L)).card := by
        rw [Finset.sum_congr rfl hS4, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (C.biUnion (fun L => S.filter (fun x => x ∈ L))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun L _ => Finset.filter_subset _ _))
