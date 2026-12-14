import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R2.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R2.H2.R3
-- Credit: @ProprietorIvan
-- H2 := ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),     (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     12 * A.card ≤ S.card * (S.card - 1)

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R3.H2 := by
  classical
  intro S A hA
  have hcard : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    obtain ⟨_, hn⟩ := hA L hL
    have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (↑L ∩ ↑S) := by
      ext x
      simp [and_comm]
    rw [← Set.ncard_coe_finset, hset]
    exact hn
  have hline : ∀ L ∈ A, ∀ p q : ℝ², p ∈ L → q ∈ L → p ≠ q → line[ℝ, p, q] = L := by
    intro L hL p q hp hq hpq
    obtain ⟨hdet, _⟩ := hA L hL
    obtain ⟨a, _, b, _, _, rfl⟩ := hdet
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (S.filter (fun p => p ∈ L)).offDiag) := by
    intro L hL L' hL' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    exact hne ((hline L (Finset.mem_coe.mp hL) p q h1.1.2 h1.2.1.2 h1.2.2).symm.trans
      (hline L' (Finset.mem_coe.mp hL') p q h2.1.2 h2.2.1.2 h2.2.2))
  have hsub : A.biUnion (fun L => (S.filter (fun p => p ∈ L)).offDiag) ⊆ S.offDiag := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    obtain ⟨L, _, h1, h2, h3⟩ := hx
    exact ⟨h1.1, h2.1, h3⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.offDiag_card] at h1
  have h2 : ∑ L ∈ A, ((S.filter (fun p => p ∈ L)).offDiag).card = ∑ _L ∈ A, 12 :=
    Finset.sum_congr rfl (fun L hL => by rw [Finset.offDiag_card, hcard L hL])
  rw [h2, Finset.sum_const, smul_eq_mul] at h1
  calc 12 * A.card = A.card * 12 := mul_comm _ _
    _ ≤ S.card * S.card - S.card := h1
    _ = S.card * (S.card - 1) := (Nat.mul_sub_one _ _).symm

