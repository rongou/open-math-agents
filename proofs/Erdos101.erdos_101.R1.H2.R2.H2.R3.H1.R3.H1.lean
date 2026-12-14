import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R3
-- Credit: @alecsadl3r-eng

open EuclideanGeometry
open scoped Classical

namespace W3Aux

lemma line_eq_of_two_pts {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hpq : p ≠ q) (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq)

lemma card_filter_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 := h.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset] at h2
  exact h2

lemma card_mul_le_of_disjoint {α β : Type*} (A : Finset α) (F : α → Finset β)
    (U : Finset β) (c : ℕ) (hc : ∀ a ∈ A, (F a).card = c) (hsub : ∀ a ∈ A, F a ⊆ U)
    (hdis : ∀ a ∈ A, ∀ b ∈ A, ∀ x, x ∈ F a → x ∈ F b → a = b) : c * A.card ≤ U.card := by
  have h1 : (A.biUnion F).card = ∑ a ∈ A, (F a).card := by
    apply Finset.card_biUnion
    intro a ha b hb hab
    show Disjoint (F a) (F b)
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hab (hdis a (by simpa using ha) b (by simpa using hb) x hx hx')
  calc c * A.card = ∑ a ∈ A, (F a).card := by
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion F).card := h1.symm
    _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

theorem incidence_sum (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ L ∈ A, (∑ p ∈ S, if p ∈ L then 1 else 0) = 4 := by
    intro L hL
    rw [← Finset.card_filter]
    exact card_filter_four (hA L hL)
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]

theorem star_cap (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (p : ℝ²) (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  rw [← Finset.card_erase_of_mem hp]
  apply card_mul_le_of_disjoint (A.filter (fun L => p ∈ L))
    (fun L => (S.filter (fun q => q ∈ L)).erase p)
  · intro L hL
    rw [Finset.mem_filter] at hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hL.2⟩), card_filter_four (hA L hL.1)]
  · intro L hL x hx
    rw [Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, (Finset.mem_filter.mp hx.2).1⟩
  · intro L1 h1 L2 h2 x hx hx'
    rw [Finset.mem_filter] at h1 h2
    rw [Finset.mem_erase] at hx hx'
    exact line_eq_of_two_pts (hA L1 h1.1) (hA L2 h2.1) hx.1 (Finset.mem_filter.mp hx.2).2 h1.2
      (Finset.mem_filter.mp hx'.2).2 h2.2

end W3Aux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R3.H1 := by
  intro S A hA
  exact ⟨W3Aux.incidence_sum S A hA, fun p hp => W3Aux.star_cap S A hA p hp⟩
