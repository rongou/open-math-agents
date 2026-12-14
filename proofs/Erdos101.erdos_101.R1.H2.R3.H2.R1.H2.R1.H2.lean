import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R1.H2`

Distinct unit-slope four-point lines (`p 0 - p 1 = q 0 - q 1`) are pairwise disjoint on `S`
and each carries four points of `S`, so `4 * |Ad| ≤ |S|`.
-/

namespace Erdos101R1H1R2H2R1H2R1H2

open EuclideanGeometry
open scoped Classical

private lemma diag_line_eq {p q : ℝ²} (hpq : p ≠ q) (hd : p 0 - p 1 = q 0 - q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 0 - u 1 = p 0 - p 1} := by
  have h0 : q 0 - p 0 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp h).symm
    · have : q 0 = p 0 := sub_eq_zero.mp h
      change p 1 = q 1
      linarith
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 0 - (AffineMap.lineMap p q t) 1 = p 0 - p 1
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -t * hd
  · intro hud
    have hud' : u 0 - u 1 = p 0 - p 1 := hud
    refine ⟨(u 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = u 0
      rw [div_mul_cancel₀ _ h0]; ring
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hq1 : q 1 - p 1 = q 0 - p 0 := by linarith
      change (u 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = u 1
      rw [hq1, div_mul_cancel₀ _ h0]
      linarith

private lemma line_eq_of_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨_, _, _, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

end Erdos101R1H1R2H2R1H2R1H2

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro S A hA
  let Ad := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1)
  have hdisj : (Ad : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => S.filter (fun r => r ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨hL₁A, p₁, _, q₁, _, hp₁, hq₁, hpq₁, hd₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨hL₂A, p₂, _, q₂, _, hp₂, hq₂, hpq₂, hd₂⟩ := Finset.mem_filter.mp hL₂
    have heq₁ : (L₁ : Set ℝ²) = {u : ℝ² | u 0 - u 1 = p₁ 0 - p₁ 1} := by
      rw [← Erdos101R1H1R2H2R1H2R1H2.line_eq_of_four (hA L₁ hL₁A) hp₁ hq₁ hpq₁]
      exact Erdos101R1H1R2H2R1H2R1H2.diag_line_eq hpq₁ hd₁
    have heq₂ : (L₂ : Set ℝ²) = {u : ℝ² | u 0 - u 1 = p₂ 0 - p₂ 1} := by
      rw [← Erdos101R1H1R2H2R1H2R1H2.line_eq_of_four (hA L₂ hL₂A) hp₂ hq₂ hpq₂]
      exact Erdos101R1H1R2H2R1H2R1H2.diag_line_eq hpq₂ hd₂
    apply Finset.disjoint_left.mpr
    intro r hr₁ hr₂
    have hr₁' : r 0 - r 1 = p₁ 0 - p₁ 1 := by
      have : r ∈ (L₁ : Set ℝ²) := (Finset.mem_filter.mp hr₁).2
      rw [heq₁] at this; exact this
    have hr₂' : r 0 - r 1 = p₂ 0 - p₂ 1 := by
      have : r ∈ (L₂ : Set ℝ²) := (Finset.mem_filter.mp hr₂).2
      rw [heq₂] at this; exact this
    apply hne
    apply SetLike.coe_injective
    rw [heq₁, heq₂, ← hr₁', ← hr₂']
  have hcard4 : ∀ L ∈ Ad, (S.filter (fun r => r ∈ L)).card = 4 := fun L hL =>
    Erdos101R1H1R2H2R1H2R1H2.four_points (hA L (Finset.mem_filter.mp hL).1)
  have hsub : Ad.biUnion (fun L => S.filter (fun r => r ∈ L)) ⊆ S := by
    intro r hr
    obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hrL).1
  calc 4 * Ad.card = ∑ _L ∈ Ad, 4 := by simp [mul_comm]
    _ = ∑ L ∈ Ad, (S.filter (fun r => r ∈ L)).card := (Finset.sum_congr rfl hcard4).symm
    _ = (Ad.biUnion (fun L => S.filter (fun r => r ∈ L))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub
