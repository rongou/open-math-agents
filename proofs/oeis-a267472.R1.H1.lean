-- oeis-a267472.R1: words q has closed form 6 words q = q(q+1)(2q+1) + 3(q-1)q(q+1) + 6q^2(q-1)^2,
-- so the coefficients are a quartic in n and their fifth difference vanishes.
import OMAReductions.R_oeis_a267472_R1
import Mathlib

open OMA.S_oeis_a267472

namespace OMA.P_a267472

theorem sum_ite_one (q b : ℕ) (hb : b < q) (X Y : ℤ) :
    (∑ a ∈ Finset.range q, if a = b then X else Y) = X + ((q : ℤ) - 1) * Y := by
  have h : ∀ a, (if a = b then X else Y) = Y + (if a = b then X - Y else 0) := by
    intro a; split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    Finset.sum_ite_eq', Finset.mem_range, if_pos hb, nsmul_eq_mul]
  ring

theorem words_eq (q : ℕ) : words q =
    ∑ b ∈ Finset.range q, (((b : ℤ) + 1) ^ 2 + ((q : ℤ) - 1) * (((b : ℤ) + 1) + ((q : ℤ) - 1) * q)) := by
  unfold words
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_range] at hb
  rw [sum_ite_one q b hb, sum_ite_one q b hb]

theorem gsum (Q : ℤ) (N : ℕ) : 6 * ∑ b ∈ Finset.range N, (((b : ℤ) + 1) ^ 2 + (Q - 1) * (((b : ℤ) + 1) + (Q - 1) * Q)) =
    (N : ℤ) * (N + 1) * (2 * N + 1) + 3 * (Q - 1) * N * (N + 1) + 6 * N * (Q - 1) ^ 2 * Q := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem hw (q : ℕ) : 6 * words q =
    (q : ℤ) * (q + 1) * (2 * q + 1) + 3 * ((q : ℤ) - 1) * q * (q + 1) + 6 * q * ((q : ℤ) - 1) ^ 2 * q := by
  rw [words_eq, gsum]

theorem rec5 (t : ℕ) : coeff (t+6) = 5*coeff (t+5) - 10*coeff (t+4) + 10*coeff (t+3) - 5*coeff (t+2) + coeff (t+1) := by
  simp only [coeff]
  have h7 := hw (t + 5 + 2)
  have h6 := hw (t + 4 + 2)
  have h5 := hw (t + 3 + 2)
  have h4 := hw (t + 2 + 2)
  have h3 := hw (t + 1 + 2)
  have h2 := hw (t + 0 + 2)
  push_cast at h7 h6 h5 h4 h3 h2
  have key : 6 * words (t + 5 + 2) = 6 * (5 * words (t + 4 + 2) - 10 * words (t + 3 + 2) +
      10 * words (t + 2 + 2) - 5 * words (t + 1 + 2) + words (t + 0 + 2)) := by
    linear_combination h7 - 5 * h6 + 10 * h5 - 10 * h4 + 5 * h3 - h2
  simp only [add_zero] at key
  linarith

end OMA.P_a267472

theorem OMA.solution : OMA.R_oeis_a267472_R1.H1 := by
  intro m
  rcases (show m ≤ 5 ∨ 6 ≤ m by omega) with h | h
  · interval_cases m <;> decide
  · obtain ⟨t, rfl⟩ : ∃ t, m = t + 6 := ⟨m - 6, by omega⟩
    simp only [shift, if_pos (show 1 ≤ t + 6 by omega), if_pos (show 2 ≤ t + 6 by omega),
      if_pos (show 3 ≤ t + 6 by omega), if_pos (show 4 ≤ t + 6 by omega),
      if_pos (show 5 ≤ t + 6 by omega)]
    rw [show t + 6 - 1 = t + 5 by omega, show t + 6 - 2 = t + 4 by omega,
      show t + 6 - 3 = t + 3 by omega, show t + 6 - 4 = t + 2 by omega,
      show t + 6 - 5 = t + 1 by omega, OMA.P_a267472.rec5 t]
    have : numerator (t + 6) = 0 := by simp [numerator]
    rw [this]; ring
