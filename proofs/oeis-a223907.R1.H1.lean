-- oeis-a223907.R1: |s(4,m)| = 0,6,11,6,1 gives a(n) = 6*2^n + 11*3^n + 6*4^n + 5^n; the g.f. denominator has roots 1/2..1/5.
import OMAReductions.R_oeis_a223907_R1
import Mathlib

open OMA.S_oeis_a223907 PowerSeries

namespace OMA.P_a223907

theorem ac (n : ℕ) : a n = 6 * 2 ^ n + 11 * 3 ^ n + 6 * 4 ^ n + 5 ^ n := by
  unfold a hatc
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have s0 : Nat.stirlingFirst 4 0 = 0 := by decide
  have s1 : Nat.stirlingFirst 4 1 = 6 := by decide
  have s2 : Nat.stirlingFirst 4 2 = 11 := by decide
  have s3 : Nat.stirlingFirst 4 3 = 6 := by decide
  have s4 : Nat.stirlingFirst 4 4 = 1 := by decide
  rw [s0, s1, s2, s3, s4]
  push_cast
  ring

end OMA.P_a223907

theorem OMA.solution : OMA.R_oeis_a223907_R1.H1 := by
  intro n _
  rw [OMA.P_a223907.ac, pow_add, pow_add, pow_mul]
  ring
