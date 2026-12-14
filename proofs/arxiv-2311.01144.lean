import OMAStatements.S_arxiv_2311_01144

open Finset

-- Pascal's identity pairs subsets that differ at one position.
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_01144.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [sum_filter, sum_powerset_apply_card (fun k => if k ≤ m + 2 - 2 then (m + 2 - k) / 2 else 0)]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ = ∑ k ∈ range (m + 2 + 1), (m + 2).choose k * (k / 2) := by
      conv_rhs => rw [← sum_range_reflect (fun k => (m + 2).choose k * (k / 2)) (m + 2 + 1)]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ m + 2 := mem_range_succ_iff.mp hk
      rw [show m + 2 + 1 - 1 - k = m + 2 - k by omega, Nat.choose_symm hk']
      split_ifs with h
      · rfl
      · simp [show (m + 2 - k) / 2 = 0 by omega]
    _ = _ := by
      have hp := sum_choose_succ_mul (R := ℕ) (fun k _ => k / 2) (m + 1)
      simp only [Nat.cast_id] at hp
      rw [hp, ← sum_add_distrib]
      simp only [Nat.add_sub_cancel]
      rw [mul_comm (2 ^ m)]
      change _ = (m + 1) * 2 ^ (m + 1 - 1)
      rw [← Nat.sum_range_mul_choose (m + 1)]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_add, show k / 2 + (k + 1) / 2 = k by omega, mul_comm]
