import OMAReductions.R_OeisA232194_conjecture_6_R1_H2_R1
import Mathlib.Tactic

/-! A gap between successive positive Pell denominators bounds the number below the coefficient. -/

namespace A232194SquareGap

/-- The larger denominator exceeds the square root belonging to the smaller one. -/
theorem root_lt_next {n q r x y : ℕ} (hq : 0 < q) (hqr : q < r)
    (hx : n * q ^ 2 + 1 = x ^ 2) (hy : n * r ^ 2 + 1 = y ^ 2) : x < r := by
  have identity : (x * r) ^ 2 + q ^ 2 = (y * q) ^ 2 + r ^ 2 := by
    rw [mul_pow, mul_pow, ← hx, ← hy]
    ring
  have hqr2 : q ^ 2 < r ^ 2 := Nat.pow_lt_pow_left hqr (by decide)
  have cross : y * q < x * r := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have gap : (y * q) ^ 2 + x * r ≤ (x * r) ^ 2 := calc
    (y * q) ^ 2 + x * r ≤ (x * r) * (y * q) + x * r := by
      simpa only [pow_two] using Nat.add_le_add_right (Nat.mul_le_mul_right (y * q) cross.le) (x * r)
    _ = (x * r) * (y * q + 1) := by ring
    _ ≤ (x * r) ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_left (x * r) cross
  have hpos : 0 < q ^ 2 := pow_pos hq _
  have hmul : x * r < r * r := by rw [← pow_two]; omega
  exact lt_of_not_ge fun h => hmul.not_ge (Nat.mul_le_mul_right r h)

/-- Among positive q at most n, at most two values of n*q²+1 are squares. -/
theorem no_three_squares (n u v w : ℕ) (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hwn : w ≤ n) : ¬ (IsSquare (n * u ^ 2 + 1) ∧ IsSquare (n * v ^ 2 + 1) ∧
      IsSquare (n * w ^ 2 + 1)) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
  simp only [← pow_two] at hx hy hz
  have hxv := root_lt_next hu huv hx hy
  have hyw := root_lt_next (hu.trans huv) hvw hy hz
  have hxv2 : x ^ 2 < v ^ 2 := Nat.pow_lt_pow_left hxv (by decide)
  have hyw2 : y ^ 2 < w ^ 2 := Nat.pow_lt_pow_left hyw (by decide)
  have hu2 : 1 ≤ u ^ 2 := pow_pos hu _
  have hn1 : n ≤ n * u ^ 2 := by simpa using Nat.mul_le_mul_left n hu2
  have hnv : n ≤ v ^ 2 := by omega
  have hnn : n ^ 2 ≤ n * v ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left n hnv
  have hwn2 := Nat.pow_le_pow_left hwn 2
  omega

end A232194SquareGap

theorem OMA.solution : OMA.R_OeisA232194_conjecture_6_R1_H2_R1.H2 :=
  A232194SquareGap.no_three_squares
