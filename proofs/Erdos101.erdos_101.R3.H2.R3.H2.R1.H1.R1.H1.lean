import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1
import Mathlib
-- Step Erdos101.erdos_101.R3.H2.R3.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H1
-- Credit: @futurum-dev
-- four_points is copied from the merged reduction Erdos101.erdos_101.R5; vertical_line_mem is the lemma of the
-- reduction file.
/-! A counted triple is {x, y, z} with x, y on a common vertical four-point line. Given x in T, such a y lies on the
vertical line through x, which carries exactly four points of T, so there are at most four choices of y; with |T|
choices each for x and z there are at most 4 |T|^2 triples. The disjointness premise is not needed. -/
namespace OMA101Vert
open EuclideanGeometry
open scoped Classical
lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2
lemma partners_le (T : Finset ℝ²) (x : ℝ²) :
    (T.filter (fun y => x ≠ y ∧ x 0 = y 0 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 4 := by
  rcases Finset.eq_empty_or_nonempty (T.filter (fun y => x ≠ y ∧ x 0 = y 0 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))) with h | ⟨y0, hy0⟩
  · simp [h]
  · obtain ⟨-, hne, h0, hL⟩ := Finset.mem_filter.mp hy0
    rw [← four_points hL]
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, (OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1.vertical_line_mem h0 hne y).mpr hy.2.2.1.symm⟩
end OMA101Vert
open EuclideanGeometry OMA101Vert in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1.H1 := by
  intro T _
  let F : ℝ² → Finset ℝ² := fun x => T.filter (fun y => x ≠ y ∧ x 0 = y 0 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let D : Finset ((_ : ℝ²) × ℝ²) := T.sigma F
  let g : ((_ : ℝ²) × ℝ²) × ℝ² → Finset ℝ² := fun w => {w.1.1, w.1.2, w.2}
  have hsub : (T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ⊆ (D ×ˢ T).image g := by
    intro s hs
    obtain ⟨hs3, x, hx, y, hy, hxy, h0, hL⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsT, hcard⟩ := Finset.mem_powersetCard.mp hs3
    obtain ⟨z, hzs, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({x, y} : Finset ℝ²))
      (t := s) (by rw [hcard]; exact Finset.card_le_two.trans_lt (by norm_num))
    have h3 : ({x, y, z} : Finset ℝ²).card = 3 :=
      Finset.card_eq_three.mpr ⟨x, y, z, hxy, fun h => hz (by simp [h]), fun h => hz (by simp [h]), rfl⟩
    have heq : ({x, y, z} : Finset ℝ²) = s :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset hx
        (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hzs))) (by rw [hcard, h3])
    exact Finset.mem_image.mpr ⟨(⟨x, y⟩, z), Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr
      ⟨hsT hx, Finset.mem_filter.mpr ⟨hsT hy, hxy, h0, hL⟩⟩, hsT hzs⟩, heq⟩
  have hD : D.card ≤ 4 * T.card := by
    calc D.card = ∑ x ∈ T, (F x).card := Finset.card_sigma _ _
      _ ≤ ∑ _x ∈ T, 4 := Finset.sum_le_sum fun x _ => partners_le T x
      _ = 4 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc _ ≤ ((D ×ˢ T).image g).card := Finset.card_le_card hsub
    _ ≤ D.card * T.card := Finset.card_image_le.trans (Finset.card_product _ _).le
    _ ≤ 4 * T.card * T.card := Nat.mul_le_mul_right _ hD
    _ = 4 * T.card ^ 2 := by ring
