import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R3

open EuclideanGeometry
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R3.H2 := by
  intro S hcap
  have hcard_le : ∀ p ∈ S, (S.filter (fun q => p 0 = q 0)).card ≤ 4 := by
    intro p hp
    by_contra hgt
    have h5 : 5 ≤ (S.filter (fun q => p 0 = q 0)).card := by omega
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq h5
    apply hcap (A : Set ℝ²)
    · intro q hq
      exact Finset.mem_coe.mpr (Finset.filter_subset _ _ (hAS hq))
    · exact A.finite_toSet
    · rw [Set.ncard_coe_finset, hAcard]
    · rw [collinear_iff_exists_forall_eq_smul_vadd]
      let v : ℝ² := !₂[0, 1]
      refine ⟨p, v, fun q hq => ⟨q 1 - p 1, ?_⟩⟩
      have hq0 : p 0 = q 0 := (Finset.mem_filter.mp (hAS hq)).2
      ext i
      fin_cases i
      · simp [v, hq0]
      · simp [v]
  calc
    ((S ×ˢ S).filter (fun v => v.1 0 = v.2 0)).card
      = ∑ v ∈ S ×ˢ S, if v.1 0 = v.2 0 then 1 else 0 := by
          rw [Finset.card_filter]
    _ = ∑ p ∈ S, ∑ q ∈ S, if p 0 = q 0 then 1 else 0 := by
          rw [Finset.sum_product]
    _ = ∑ p ∈ S, (S.filter (fun q => p 0 = q 0)).card := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
    _ ≤ ∑ _p ∈ S, 4 := Finset.sum_le_sum hcard_le
    _ = 4 * S.card := by simp [mul_comm]
