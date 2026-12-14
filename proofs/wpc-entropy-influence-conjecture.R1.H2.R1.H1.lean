import OMAReductions.R_wpc_entropy_influence_conjecture_R1_H2_R1

open OMA.S_wpc_entropy_influence_conjecture

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  refine ⟨(K : ℝ) / Real.log 2, fun n f => ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm_zero : ∀ S : Finset (Fin n), ¬ (1 ≤ S.card ∧ S.card < n) →
      fourier f S ^ 2 *
        Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
          fourier f T ^ 2) / fourier f S ^ 2) = 0 := by
    intro S hS
    have hcard_le : S.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    have hsingleton :
        Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card) = {S} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hT
        have h0n : S.card = 0 ∨ S.card = n := by omega
        rcases h0n with h0 | hn
        · rw [Finset.card_eq_zero.mp (hT.trans h0), Finset.card_eq_zero.mp h0]
        · have hTu : T = Finset.univ := Finset.eq_univ_of_card T (by rw [Fintype.card_fin]; omega)
          have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; omega)
          rw [hTu, hSu]
      · rintro rfl; rfl
    rw [hsingleton, Finset.sum_singleton]
    by_cases ha : fourier f S ^ 2 = 0
    · simp [ha]
    · rw [div_self ha, Real.logb_one, mul_zero]
  have hsum_eq :
      ∑ S : Finset (Fin n), fourier f S ^ 2 *
        Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
          fourier f T ^ 2) / fourier f S ^ 2) =
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
        fourier f S ^ 2 *
          Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
            fourier f T ^ 2) / fourier f S ^ 2)) / Real.log 2 := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n) Finset.univ)]
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Real.logb, mul_div_assoc]
    · intro S _ hnot
      exact hterm_zero S (by simpa using hnot)
  rw [hsum_eq]
  by_cases hn2 : 2 ≤ n
  · have hbound := hK n hn2 f
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hbound hlog2_pos.le
  · have hempty :
        Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty, zero_div]
    have hI : 0 ≤ totalInfluence f := by
      unfold totalInfluence
      exact Finset.sum_nonneg fun S _ => by positivity
    positivity
