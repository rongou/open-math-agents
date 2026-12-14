import OMAReductions.R_oeis_a231555_R1

def q (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => n < d * d || n % d != 0 && q n f (d + 1)

theorem Q (n f : ℕ) : ∀ d, q n f d → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  induction f with
  | zero => simp [q]
  | succ f ih =>
    intro d h m hm hmn hdv
    simp only [q, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith
    rcases hm.eq_or_lt with rfl | hm
    · exact h1 (Nat.mod_eq_zero_of_dvd hdv)
    exact ih (d + 1) h2 m hm hmn hdv

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a231555_R1.H1 := by
  intro n h1 h2
  obtain ⟨y, -, hy, hx, h, hq⟩ : ∃ y < n, 0 < y ∧ 0 < n - y ∧ 2 ≤ (n - y) * (n - y + 1) + Nat.fib y ∧ q ((n - y) * (n - y + 1) + Nat.fib y) 2000 2 := by
    interval_cases n <;> decide +kernel
  exact ⟨n - y, y, hx, hy, by omega, Nat.prime_def_le_sqrt.2 ⟨h, fun m h3 h4 => Q _ _ 2 hq m h3 (Nat.le_sqrt.1 h4)⟩⟩
