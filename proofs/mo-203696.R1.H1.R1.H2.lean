import OMAReductions.R_mo_203696_R1_H1_R1

-- Step mo-203696.R1.H1.R1.H2
-- Credit: @shingokmg
-- Method: u = sum of 3^i over i in s; induction on k peeling off the lowest base-3 digit.

namespace OMA.P_mo_203696_R1_H1_R1_H2
open OMA.S_mo_203696

lemma zo_step (b u : ℕ) (hb : b ≤ 1) (hu : ZeroOneDigits 3 u) : ZeroOneDigits 3 (b + 3 * u) := by
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · intro d hd
    interval_cases b
    · simp at hd
    · simp at hd; omega
  · intro d hd
    rw [Nat.digits_add 3 (by norm_num) b u (by omega) (Or.inr hu0.ne')] at hd
    rcases List.mem_cons.mp hd with h | h
    · omega
    · exact hu d h

lemma gen (q : ℕ) : ∀ (k : ℕ) (f : ℕ → Bool), ∃ u : ℕ, u < 3 ^ k ∧ ZeroOneDigits 3 u ∧
    (u : ZMod q) = ∑ i ∈ Finset.range k, if f i then (3 : ZMod q) ^ i else 0 := by
  intro k
  induction k with
  | zero => intro f; exact ⟨0, by simp, by simp [ZeroOneDigits], by simp⟩
  | succ k ih =>
    intro f
    obtain ⟨u, hu, hz, he⟩ := ih (fun i => f (i + 1))
    refine ⟨(if f 0 then 1 else 0) + 3 * u, ?_, zo_step _ _ (by split_ifs <;> omega) hz, ?_⟩
    · rw [pow_succ]; split_ifs <;> omega
    · rw [Finset.sum_range_succ']
      push_cast
      rw [he, Finset.mul_sum, add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
      · split_ifs <;> simp

end OMA.P_mo_203696_R1_H1_R1_H2

open OMA.S_mo_203696 OMA.P_mo_203696_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_203696_R1_H1_R1.H2 := by
  intro q k s
  classical
  obtain ⟨u, hu, hz, he⟩ := gen q k (fun i => decide (∃ hi : i < k, (⟨i, hi⟩ : Fin k) ∈ s))
  refine ⟨u, hu, hz, ?_⟩
  rw [he, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp
