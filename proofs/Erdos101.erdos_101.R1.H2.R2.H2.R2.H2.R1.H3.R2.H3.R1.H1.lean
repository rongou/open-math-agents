import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2_H3_R1
import Mathlib

/-! Four-point lines of a fixed slope are disjoint intercept fibers. -/

open EuclideanGeometry
open scoped EuclideanGeometry Classical

private lemma line_eq_intercept_fiber (m : ℝ) {p q : ℝ²} (hne : p ≠ q)
    (hpq : p 1 - m * p 0 = q 1 - m * q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {z | z 1 - m * z 0 = p 1 - m * p 0} := by
  have hx : q 0 - p 0 ≠ 0 := by
    intro h
    have h₀ : p 0 = q 0 := by linarith
    have h₁ : p 1 = q 1 := by
      rw [h₀] at hpq
      exact sub_left_inj.mp hpq
    apply hne
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  have hcoord (t : ℝ) (i : Fin 2) :
      AffineMap.lineMap p q t i = t * (q i - p i) + p i := by
    simp [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
  have hintercept (t : ℝ) :
      AffineMap.lineMap p q t 1 - m * AffineMap.lineMap p q t 0 = p 1 - m * p 0 := by
    rw [hcoord, hcoord]
    linear_combination -t * hpq
  ext z
  change z ∈ line[ℝ, p, q] ↔ z 1 - m * z 0 = p 1 - m * p 0
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact hintercept t
  · intro hz
    let t := (z 0 - p 0) / (q 0 - p 0)
    have ht₀ : AffineMap.lineMap p q t 0 = z 0 := by
      rw [hcoord, show t * (q 0 - p 0) = z 0 - p 0 from div_mul_cancel₀ _ hx]
      ring
    have ht₁ := hintercept t
    rw [ht₀, ← hz] at ht₁
    refine ⟨t, PiLp.ext fun i => ?_⟩
    fin_cases i
    · exact ht₀
    · exact sub_left_inj.mp ht₁

-- The disjoint union count follows Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R3.H1.
private lemma count_lines_of_slope (m : ℝ) (S : Finset ℝ²)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S,
      p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - m * p 0 = q 1 - m * q 0)).card ≤ S.card := by
  let B := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S,
    p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - m * p 0 = q 1 - m * q 0)
  let pts (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have hfour : ∀ L ∈ B, (pts L).card = 4 := by
    intro L hL
    have hLA := (Finset.mem_filter.mp hL).1
    simpa [pts, ← Set.ncard_coe_finset, Finset.coe_filter, Set.inter_def, and_comm]
      using (hA L hLA).2
  have hfiber (L : AffineSubspace ℝ ℝ²) (hL : L ∈ B) :
      ∃ c : ℝ, (L : Set ℝ²) = {z | z 1 - m * z 0 = c} := by
    obtain ⟨hLA, p, _, q, _, hp, hq, hpq, heq⟩ := Finset.mem_filter.mp hL
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA L hLA
    rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq]
    exact ⟨_, line_eq_intercept_fiber m hpq heq⟩
  have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro z hzL hzM
    obtain ⟨c, hc⟩ := hfiber L hL
    obtain ⟨d, hd⟩ := hfiber M hM
    have hzc : z 1 - m * z 0 = c := by
      have hz : z ∈ (L : Set ℝ²) := (Finset.mem_filter.mp hzL).2
      rwa [hc] at hz
    have hzd : z 1 - m * z 0 = d := by
      have hz : z ∈ (M : Set ℝ²) := (Finset.mem_filter.mp hzM).2
      rwa [hd] at hz
    have hcd : c = d := hzc.symm.trans hzd
    exact hne (SetLike.coe_injective (by rw [hc, hd, hcd]))
  calc
    4 * B.card = (B.biUnion pts).card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_const_nat hfour, Nat.mul_comm]
    _ ≤ S.card := Finset.card_le_card fun z hz => by
      obtain ⟨L, _, hzL⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp hzL).1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2_H3_R1.H1 := by
  intro S A hA
  exact ⟨count_lines_of_slope 1 S A hA, count_lines_of_slope (-1) S A hA⟩
