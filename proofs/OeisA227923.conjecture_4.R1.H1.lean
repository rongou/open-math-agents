import OMAReductions.R_OeisA227923_conjecture_4_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA227923_conjecture_4_R1.H1 := by
  intro n h l
  obtain ⟨x, f, e, H⟩ : ∃ x < n, 0 < x ∧ ∀ p ∈ [6 * x - 1, 12 * x - 1, 6 * (n - x) - 1, 6 * (n - x) + 5], ¬∃ m < 110, 2 ≤ m ∧ m * m ≤ p ∧ m ∣ p := by
    interval_cases n <;> decide +kernel
  refine ⟨x, n - x, e, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
    exact Nat.prime_def_le_sqrt.2 ⟨by omega, fun m a b d => H _ (by simp) ⟨m, b.trans_lt (Nat.sqrt_lt.2 (by omega)), a, Nat.le_sqrt.1 b, d⟩⟩
