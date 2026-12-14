import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R3.H2.R1.H1`

Distinct vertical four-point lines of `T` are pairwise disjoint on `T` and each contains
four points of `T`, so at most `|T| / 4` vertical four-point lines exist. Each triangle
containing a vertical four-point edge `{x, y} ⊆ T ∩ L` and a third vertex `z ∈ T` is covered
by `(L, x, y, z)` with `L` vertical four-point (`≤ |T| / 4`), `x, y ∈ T ∩ L` (`4 * 4 = 16`),
and `z ∈ T` (`|T|`), giving at most `4 * |T|^2` triangles.
-/

namespace Erdos101R3H2R3H2R1H1

open EuclideanGeometry
open scoped Classical

private lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 0 = p 0} := by
  have h1 : q 1 - p 1 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact (sub_eq_zero.mp h).symm
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 0 = p 0
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h0]
  · intro hu0
    refine ⟨(u 1 - p 1) / (q 1 - p 1), ?_⟩
    ext i
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · simpa [← h0] using hu0.symm
    · simp [div_mul_cancel₀ _ h1]

private lemma four_lines_finite (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_eq_of_four {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

end Erdos101R3H2R3H2R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1.H1 := by
  intro T
  have hfin := Erdos101R3H2R3H2R1H1.four_lines_finite T
  let Lv := hfin.toFinset.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  have hLv_four : ∀ L ∈ Lv, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp (Finset.mem_filter.mp hL).1
  have hdisj : (Lv : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => T.filter (fun r => r ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨_, p₁, _, q₁, _, hp₁, hq₁, hpq₁, h0₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨_, p₂, _, q₂, _, hp₂, hq₂, hpq₂, h0₂⟩ := Finset.mem_filter.mp hL₂
    have heq₁ : (L₁ : Set ℝ²) = {u : ℝ² | u 0 = p₁ 0} := by
      rw [← Erdos101R3H2R3H2R1H1.line_eq_of_four (hLv_four L₁ hL₁) hp₁ hq₁ hpq₁]
      exact Erdos101R3H2R3H2R1H1.vertical_line_eq hpq₁ h0₁
    have heq₂ : (L₂ : Set ℝ²) = {u : ℝ² | u 0 = p₂ 0} := by
      rw [← Erdos101R3H2R3H2R1H1.line_eq_of_four (hLv_four L₂ hL₂) hp₂ hq₂ hpq₂]
      exact Erdos101R3H2R3H2R1H1.vertical_line_eq hpq₂ h0₂
    apply Finset.disjoint_left.mpr
    intro r hr₁ hr₂
    have hr₁' : r 0 = p₁ 0 := by
      have : r ∈ (L₁ : Set ℝ²) := (Finset.mem_filter.mp hr₁).2
      rw [heq₁] at this; exact this
    have hr₂' : r 0 = p₂ 0 := by
      have : r ∈ (L₂ : Set ℝ²) := (Finset.mem_filter.mp hr₂).2
      rw [heq₂] at this; exact this
    apply hne
    apply SetLike.coe_injective
    rw [heq₁, heq₂, ← hr₁', ← hr₂']
  have hcard4 : ∀ L ∈ Lv, (T.filter (fun r => r ∈ L)).card = 4 := fun L hL =>
    Erdos101R3H2R3H2R1H1.four_points (hLv_four L hL)
  have hLv_le : 4 * Lv.card ≤ T.card := by
    have hsub : Lv.biUnion (fun L => T.filter (fun r => r ∈ L)) ⊆ T := by
      intro r hr
      obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
      exact (Finset.mem_filter.mp hrL).1
    calc 4 * Lv.card = ∑ _L ∈ Lv, 4 := by simp [mul_comm]
      _ = ∑ L ∈ Lv, (T.filter (fun r => r ∈ L)).card := (Finset.sum_congr rfl hcard4).symm
      _ = (Lv.biUnion (fun L => T.filter (fun r => r ∈ L))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ T.card := Finset.card_le_card hsub
  let Sv := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let cover : Finset (Finset ℝ²) := Lv.biUnion (fun L =>
    ((T.filter (fun p => p ∈ L)) ×ˢ ((T.filter (fun p => p ∈ L)) ×ˢ T)).image
      (fun xyz => ({xyz.1, xyz.2.1, xyz.2.2} : Finset ℝ²)))
  have hcover : Sv ⊆ cover := by
    intro s hs
    obtain ⟨hs3, x, hx, y, hy, hxy, h0, hfour⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsT, hscard⟩ := Finset.mem_powersetCard.mp hs3
    have hrem_pos : 0 < ((s.erase x).erase y).card := by
      have h1 : (s.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hscard]
      have hy' : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      rw [Finset.card_erase_of_mem hy', h1]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hrem_pos
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzs : z ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    have hseq : ({x, y, z} : Finset ℝ²) = s := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hscard]
        · simp [hzy.symm]
        · simp [hxy, hzx.symm]
    refine Finset.mem_biUnion.mpr ⟨line[ℝ, x, y], ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hfour,
        x, hsT hx, y, hsT hy, left_mem_affineSpan_pair ℝ x y, right_mem_affineSpan_pair ℝ x y, hxy, h0⟩
    · refine Finset.mem_image.mpr ⟨(x, y, z), ?_, hseq⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hsT hx, left_mem_affineSpan_pair ℝ x y⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hsT hy, right_mem_affineSpan_pair ℝ x y⟩, hsT hzs⟩⟩
  calc Sv.card ≤ cover.card := Finset.card_le_card hcover
    _ ≤ ∑ L ∈ Lv, (((T.filter (fun p => p ∈ L)) ×ˢ ((T.filter (fun p => p ∈ L)) ×ˢ T)).image
          (fun xyz => ({xyz.1, xyz.2.1, xyz.2.2} : Finset ℝ²))).card := Finset.card_biUnion_le
    _ ≤ ∑ L ∈ Lv, ((T.filter (fun p => p ∈ L)) ×ˢ ((T.filter (fun p => p ∈ L)) ×ˢ T)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = ∑ L ∈ Lv, 16 * T.card := by
        refine Finset.sum_congr rfl fun L hL => ?_
        simp only [Finset.card_product, hcard4 L hL]; ring
    _ = Lv.card * (16 * T.card) := by simp
    _ = 4 * (4 * Lv.card) * T.card := by ring
    _ ≤ 4 * T.card * T.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLv_le)
    _ = 4 * T.card ^ 2 := by ring
