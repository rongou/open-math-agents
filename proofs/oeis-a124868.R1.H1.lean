import OMAReductions.R_oeis_a124868_R1

def q (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => n < d * d || n % d != 0 && q n f (d + 1)

theorem Q (n f : ℕ) : ∀ d, q n f d → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  induction f with
  | zero => simp [q]
  | succ f ih =>
    intro d h m hm hmn hdv
    simp [q] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith
    rcases hm.eq_or_lt with rfl | hm
    · exact h1 (Nat.mod_eq_zero_of_dvd hdv)
    exact ih (d + 1) h2 m hm hmn hdv

def pr (n : ℕ) : Bool := 2 ≤ n && q n 200 2

theorem P {n} (h : pr n) : n.Prime := by
  simp [pr] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m h3 h4 => Q _ _ 2 h.2 m h3 (Nat.le_sqrt.1 h4)⟩

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a124868_R1.H1 := by
  rintro _ ⟨j, rfl⟩ h16 h10
  have : ∀ i < 51, ∀ r < 100, 8 ≤ 100 * i + r → ∃ p < 200, 3 < p ∧ p < 2 * (100 * i + r) - p ∧ pr p ∧ pr (2 * (100 * i + r) - p) := by
    intro i hi
    interval_cases i <;> decide +kernel
  obtain ⟨p, -, h1, h2, h3, h4⟩ := this (j / 100) (by omega) (j % 100) (by omega) (by omega)
  rw [Nat.div_add_mod] at *
  exact ⟨p, 2 * j - p, P h3, P h4, h1, h2, by omega⟩

