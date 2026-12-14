import OMAReductions.R_oeis_a236241_R1

open OMA.S_oeis_a236241 Finset

local instance (n : ℕ) : Decidable n.Prime := decidable_of_iff' _ Nat.prime_def_le_sqrt

theorem P {j p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = j - 1) : prime j = p := by
  rw [prime, ← hc, Nat.nth_count hp]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a236241_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, hkn, hk, hd, hm⟩ : ∃ k < n, 0 < k ∧ 8 ∣ (n - k).totient ∧ k.totient + (n - k).totient / 8 ∈ [5, 7, 8, 12, 13] := by
    interval_cases n <;> decide +kernel
  unfold a
  classical
  refine card_pos.2 ⟨k, mem_filter.2 ⟨mem_Ioo.2 ⟨hk, hkn⟩, hd, ?_⟩⟩
  generalize k.totient + (n - k).totient / 8 = j at hm ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · rw [P (p := 11) (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [P (p := 17) (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [P (p := 19) (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [P (p := 37) (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [P (p := 41) (by decide +kernel) (by decide +kernel)]; decide +kernel
