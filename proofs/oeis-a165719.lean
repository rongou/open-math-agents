import OMAStatements.S_oeis_a165719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a165719.main := by
  have key (k : ℕ) (h : 1 ≤ k) : 8 ∣ k * (k + 9) ↔ ∃ m, 1 ≤ m ∧ (k = 8 * m - 1 ∨ k = 8 * m) := by
    have : 8 ∣ k * (k + 9) ↔ k % 8 = 0 ∨ k % 8 = 7 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod]
      have := Nat.mod_lt k (by decide : 0 < 8)
      interval_cases k % 8 <;> simp
    rw [this]
    constructor
    · rintro (h | h)
      · exact ⟨k / 8, by omega, .inr (by omega)⟩
      · exact ⟨k / 8 + 1, by omega, .inl (by omega)⟩
    · rintro ⟨m, hm, h | h⟩ <;> omega
  refine ⟨key, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨k, h, e⟩, p⟩
    obtain ⟨m, hm, rfl | rfl⟩ := (key k h).1 ⟨v, e⟩
    · rcases m with _ | c
      · omega
      · rw [show 8 * (c + 1) - 1 = 8 * c + 7 by omega] at e
        rw [show v = (8 * c + 7) * (c + 2) by nlinarith] at p
        rcases Nat.prime_mul_iff.1 p with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · rw [show v = m * (8 * m + 9) by nlinarith] at p ⊢
      rcases Nat.prime_mul_iff.1 p with ⟨-, h⟩ | ⟨-, rfl⟩ <;> omega
  · rintro rfl
    exact ⟨⟨8, by decide, by decide⟩, by decide⟩
