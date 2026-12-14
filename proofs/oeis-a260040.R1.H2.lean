-- oeis-a260040.R1.H2: T(n,n-3): three terms with b(k,0) = 1, b(k,1) = (k+1)(k+4)/2, b(k,2) = (k+1)(k+4)(k+5)(k+6)/12.
import OMAReductions.R_oeis_a260040_R1
import Mathlib

open OMA.S_oeis_a260040

namespace OMA.P_a260040

theorem fpos (n : ℕ) : ((n.factorial : ℕ) : ℚ) ≠ 0 := by
  exact_mod_cast (Nat.factorial_pos n).ne'

theorem b0 (k : ℕ) : b k 0 = 1 := by
  unfold b
  simp only [mul_zero, zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, mul_one]
  rw [show k + 1 = k + 1 from rfl, Nat.factorial_succ k]
  have := fpos k; have := fpos (k + 2)
  push_cast
  field_simp

theorem b1 (k : ℕ) : b k 1 = ((k : ℚ) + 1) * ((k : ℚ) + 4) / 2 := by
  unfold b
  rw [show 2 * 1 + k = k + 2 by ring, show k + 2 + 2 = (k + 3) + 1 by ring,
    show 1 + k + 2 = k + 3 by ring, show 1 + k + 1 = k + 2 by ring,
    Nat.factorial_succ (k + 3)]
  have := fpos (k + 3); have := fpos (k + 2)
  simp only [Nat.factorial, Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

theorem b2 (k : ℕ) : b k 2 = ((k : ℚ) + 1) * ((k : ℚ) + 4) * ((k : ℚ) + 5) * ((k : ℚ) + 6) / 12 := by
  unfold b
  rw [show 2 * 2 + k = k + 4 by ring, show k + 4 + 2 = (k + 3) + 3 by ring,
    show 2 + k + 2 = k + 4 by ring, show 2 + k + 1 = k + 3 by ring,
    show k + 4 = (k + 3) + 1 by ring]
  have := fpos (k + 3)
  simp only [Nat.factorial, Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

end OMA.P_a260040

open OMA.P_a260040 in
theorem OMA.solution : OMA.R_oeis_a260040_R1.H2 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 3 = k by omega]
  unfold T A260039
  rw [show k + 3 - k = 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [show (3 - 1 - 0 : ℕ) = 2 from rfl, show (3 - 1 - 1 : ℕ) = 1 from rfl,
    show (3 - 1 - 2 : ℕ) = 0 from rfl, b0, b1, b2]
  push_cast
  field_simp
  ring
