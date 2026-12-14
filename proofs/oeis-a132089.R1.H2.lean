-- oeis-a132089.R1.H2: sum_j C(n,j) = 2^n, and the parity term sums to 2^q (n = 2q) or 2^(q+1) (n = 2q+1),
-- by pairing j = 2i, 2i+1.
import OMAReductions.R_oeis_a132089_R1
import Mathlib

open OMA.S_oeis_a132089

namespace OMA.P_a132089

theorem pairsum (f : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k), f j = ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

theorem e1 (i : ℕ) : 2 * i % 2 = 0 := by omega
theorem e2 (i : ℕ) : (2 * i + 1) % 2 = 1 := by omega
theorem e3 (i : ℕ) : 2 * i / 2 = i := by omega
theorem e4 (i : ℕ) : (2 * i + 1) / 2 = i := by omega

theorem Seven (q : ℕ) :
    ∑ j ∈ Finset.range (2 * q + 1), (2 * q % 2).choose (j % 2) * (2 * q / 2).choose (j / 2) = 2 ^ q := by
  rw [Finset.sum_range_succ, pairsum]
  simp only [e1, e2, e3, e4, Nat.choose_zero_succ, one_mul, zero_mul, add_zero, Nat.choose_self]
  rw [← Nat.sum_range_choose, Finset.sum_range_succ, Nat.choose_self]

theorem Sodd (q : ℕ) :
    ∑ j ∈ Finset.range (2 * q + 1 + 1), ((2 * q + 1) % 2).choose (j % 2) * ((2 * q + 1) / 2).choose (j / 2) =
      2 ^ (q + 1) := by
  rw [show 2 * q + 1 + 1 = 2 * (q + 1) by ring, pairsum]
  simp only [e1, e2, e3, e4, Nat.choose_zero_right, Nat.choose_self, one_mul]
  rw [Finset.sum_add_distrib, Nat.sum_range_choose, pow_succ]
  ring

theorem z2 (k : ℕ) : (2 : ℚ) ^ ((k : ℤ) - 2) = 2 ^ k / 4 := by
  rw [zpow_sub₀ two_ne_zero, zpow_natCast]; norm_num

theorem z1 (k : ℕ) : (2 : ℚ) ^ ((k : ℤ) - 1) = 2 ^ k / 2 := by
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]

end OMA.P_a132089

open OMA.P_a132089 in
theorem OMA.solution : OMA.R_oeis_a132089_R1.H2 := by
  intro n
  have hs : ∑ j ∈ Finset.range (n + 1), L n j =
      ((∑ j ∈ Finset.range (n + 1), (n.choose j + (n % 2).choose (j % 2) * (n / 2).choose (j / 2)) : ℕ) : ℚ) / 2 := by
    unfold L; rw [Nat.cast_sum, Finset.sum_div]
  rw [hs, Finset.sum_add_distrib, Nat.sum_range_choose, A005418, z2, z1]
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [Seven, show (2 * q + 1) / 2 = q by omega]
    push_cast
    ring
  · rw [Sodd, show (2 * q + 1 + 1) / 2 = q + 1 by omega]
    push_cast
    ring
