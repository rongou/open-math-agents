import OMAStatements.S_mo_308419
import Mathlib

/-! Take `a = 2k + 1`, `b = 2k + 3` and `α = -(a^2 + a + 1)` with `k > max B 1`: then
`α b ≡ a` and `α^2 ≡ -1` modulo `q = a^2 + b^2`, and `|α| / √q ≥ k > B` since `√q ≤ 4(k + 1)`. -/

theorem OMA.solution : type_of% @OMA.S_mo_308419.main := by
  intro B
  obtain ⟨k, hk⟩ := exists_nat_gt (max B 1)
  have hkB : B < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have hk1 : 1 < k := by exact_mod_cast (le_max_right B 1).trans_lt hk
  refine ⟨2 * k + 1, 2 * k + 3, -((2 * k + 1 : ℕ) ^ 2 + (2 * k + 1 : ℕ) + 1), by omega, by omega, by omega,
    by rw [show 2 * k + 3 = 2 + (2 * k + 1) by omega, Nat.coprime_add_self_right, Nat.coprime_two_right]
       exact ⟨k, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast
    nlinarith
  · push_cast
    nlinarith
  · exact Int.modEq_iff_dvd.2 ⟨(k : ℤ) + 1, by push_cast; ring⟩
  · exact Int.modEq_iff_dvd.2 ⟨-(2 * (k : ℤ) ^ 2 + 2 * k + 1), by push_cast; ring⟩
  · rw [abs_of_neg (neg_lt_zero.2 (by positivity)), lt_div_iff₀ (by positivity)]
    have hs : √(((2 * k + 1) ^ 2 + (2 * k + 3) ^ 2 : ℕ) : ℝ) ≤ 4 * (k + 1) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by push_cast; nlinarith⟩
    have := Real.sqrt_nonneg (((2 * k + 1) ^ 2 + (2 * k + 3) ^ 2 : ℕ) : ℝ)
    push_cast at hs this ⊢
    nlinarith
