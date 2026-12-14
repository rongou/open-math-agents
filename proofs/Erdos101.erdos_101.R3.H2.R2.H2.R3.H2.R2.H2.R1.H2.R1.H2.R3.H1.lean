import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R2.H2.R3
-- Credit: @ProprietorIvan
-- H1 := ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),     (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (2 : ℝ) * p 0 = q 1 - (2 : ℝ) * q 0)).card ≤ S.card ∧     4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-2 : ℝ) * p 0 = q 1 - (-2 : ℝ) * q 0)).card ≤ S.card

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R3.H1 := by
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
  have hext : ∀ a b : ℝ², a 0 = b 0 → a 1 = b 1 → a = b := by
    intro a b h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have aux : ∀ (m : ℝ) (B : Finset (AffineSubspace ℝ ℝ²)), B ⊆ A →
      (∀ L ∈ B, ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - m * p 0 = q 1 - m * q 0) →
      4 * B.card ≤ S.card := by
    intro m B hBA hB
    obtain ⟨v, hv0c, hv1c⟩ : ∃ v : ℝ², v 0 = 1 ∧ v 1 = m := ⟨!₂[1, m], by simp, by simp⟩
    have hv0 : v ≠ 0 := by
      intro h
      rw [h] at hv0c
      simp at hv0c
    have htrans : ∀ L ∈ B, ∀ x : ℝ², x ∈ L → v +ᵥ x ∈ L := by
      intro L hL x hx
      obtain ⟨p, _, q, _, hpL, hqL, hpq, hslope⟩ := hB L hL
      have hdir : q -ᵥ p ∈ L.direction := AffineSubspace.vsub_mem_direction hqL hpL
      have h0 : q 0 - p 0 ≠ 0 := by
        intro h0
        apply hpq
        have hq0 : q 0 = p 0 := by linarith
        rw [hq0] at hslope
        exact hext p q hq0.symm (by linarith)
      have hqp : q -ᵥ p = (q 0 - p 0) • v := by
        apply hext
        · simp [hv0c]
        · simp [hv1c]
          linarith
      have hvdir : v ∈ L.direction := by
        have hveq : v = (q 0 - p 0)⁻¹ • (q -ᵥ p) := by
          rw [hqp, smul_smul, inv_mul_cancel₀ h0, one_smul]
        rw [hveq]
        exact L.direction.smul_mem _ hdir
      exact AffineSubspace.vadd_mem_of_mem_direction hvdir hx
    have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => S.filter (fun p => p ∈ L)) := by
      intro L hL L' hL' hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2
      have hL1 := Finset.mem_coe.mp hL
      have hL2 := Finset.mem_coe.mp hL'
      have hxy : x ≠ v +ᵥ x := by
        intro h
        apply hv0
        have h' : v +ᵥ x = (0 : ℝ²) +ᵥ x := by
          rw [zero_vadd]
          exact h.symm
        exact vadd_right_cancel x h'
      exact hne ((hline L (hBA hL1) x (v +ᵥ x) h1.2 (htrans L hL1 x h1.2) hxy).symm.trans
        (hline L' (hBA hL2) x (v +ᵥ x) h2.2 (htrans L' hL2 x h2.2) hxy))
    have hsub : B.biUnion (fun L => S.filter (fun p => p ∈ L)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_filter] at hx
      obtain ⟨L, _, h1, _⟩ := hx
      exact h1
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at h1
    have h2 : ∑ L ∈ B, (S.filter (fun p => p ∈ L)).card = ∑ _L ∈ B, 4 :=
      Finset.sum_congr rfl (fun L hL => hcard L (hBA hL))
    rw [h2, Finset.sum_const, smul_eq_mul] at h1
    omega
  exact ⟨aux 2 _ (Finset.filter_subset _ _) (fun L hL => (Finset.mem_filter.mp hL).2),
    aux (-2) _ (Finset.filter_subset _ _) (fun L hL => (Finset.mem_filter.mp hL).2)⟩

