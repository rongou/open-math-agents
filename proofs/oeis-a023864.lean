import OMAStatements.S_oeis_a023864
import Mathlib

namespace OMA.A023864

open OMA.S_oeis_a023864 Finset PowerSeries

private abbrev F (n : ℕ) : ℤ := Nat.fib n

private theorem fib_step (n : ℕ) : F (n + 2) = F n + F (n + 1) := by
  exact_mod_cast Nat.fib_add_two (n := n)

private def S (n k : ℕ) : ℤ := ∑ i ∈ Icc 1 k, (i : ℤ) * F (n + 2 - i)

private theorem a_eq (n : ℕ) : a023864 n = S n ((n + 1) / 2) := by
  cases n <;> simp [a023864, S]

private theorem sum_fib (n k : ℕ) (hk : k ≤ n + 2) :
    S (n + 2) k = S (n + 1) k + S n k := by
  unfold S
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (Finset.mem_Icc.mp hi).2
  rw [show n + 2 + 2 - i = (n + 2 - i) + 2 by omega,
    show n + 1 + 2 - i = (n + 2 - i) + 1 by omega, fib_step]
  ring

private theorem sum_succ (n k : ℕ) :
    S n (k + 1) = S n k + (↑(k + 1) : ℤ) * F (n + 1 - k) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega), show n + 2 - (k + 1) = n + 1 - k by omega]

private def weighted (u : ℤ) (v m : ℕ) : ℤ := ((m : ℤ) + u) * F (m + v)

/-- A linear weight times a Fibonacci shift is annihilated by the square of
the Fibonacci recurrence operator. -/
private theorem weighted_rec (u : ℤ) (v m : ℕ) :
    weighted u v (m + 4) - 2 * weighted u v (m + 3) - weighted u v (m + 2) +
      2 * weighted u v (m + 1) + weighted u v m = 0 := by
  simp only [weighted, show m + 4 + v = m + v + 4 by omega,
    show m + 3 + v = m + v + 3 by omega, show m + 2 + v = m + v + 2 by omega,
    show m + 1 + v = m + v + 1 by omega]
  push_cast
  linear_combination ((m : ℤ) + u + 4) * fib_step (m + v + 2) -
    ((m : ℤ) + u + 2) * fib_step (m + v + 1) - ((m : ℤ) + u) * fib_step (m + v)

private def c (n : ℕ) : ℤ :=
  if n % 2 = 0 then weighted 0 0 (n / 2) else weighted 1 2 (n / 2)

private theorem c_even (m : ℕ) : c (2 * m) = (m : ℤ) * F m := by
  simp only [c, if_pos (show 2 * m % 2 = 0 by omega),
    show 2 * m / 2 = m by omega, weighted, add_zero]

private theorem c_odd (m : ℕ) : c (2 * m + 1) = ((m : ℤ) + 1) * F (m + 2) := by
  simp only [c, if_neg (show (2 * m + 1) % 2 ≠ 0 by omega),
    show (2 * m + 1) / 2 = m by omega, weighted]

/-- Apply the Fibonacci recurrence on the common summation range before adding
the single term from the longer range. -/
private theorem a_rec (n : ℕ) : a023864 (n + 2) - a023864 (n + 1) - a023864 n = c (n + 2) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [a_eq, a_eq, a_eq,
      show (2 * m + 2 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1) / 2 = m by omega,
      show 2 * m + 2 = 2 * (m + 1) by omega, c_even,
      show 2 * (m + 1) = 2 * m + 2 by omega]
    have hf := sum_fib (2 * m) (m + 1) (by omega)
    have hs := sum_succ (2 * m) m
    rw [show 2 * m + 1 - m = m + 1 by omega] at hs
    linear_combination hf + hs
  · rw [a_eq, a_eq, a_eq,
      show (2 * m + 1 + 2 + 1) / 2 = m + 2 by omega,
      show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, c_odd,
      show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega]
    have hf := sum_fib (2 * m + 1) (m + 1) (by omega)
    have hs := sum_succ (2 * m + 3) (m + 1)
    rw [show 2 * m + 3 + 1 - (m + 1) = m + 3 by omega] at hs
    push_cast at hs ⊢
    linear_combination hf + hs

private theorem c_rec (n : ℕ) :
    c (n + 8) - 2 * c (n + 6) - c (n + 4) + 2 * c (n + 2) + c n = 0 := by
  have hs (j : ℕ) : c (n + 2 * j) =
      if n % 2 = 0 then weighted 0 0 (n / 2 + j) else weighted 1 2 (n / 2 + j) := by
    unfold c
    rw [show (n + 2 * j) % 2 = n % 2 by omega, show (n + 2 * j) / 2 = n / 2 + j by omega]
  change c (n + 2 * 4) - 2 * c (n + 2 * 3) - c (n + 2 * 2) +
    2 * c (n + 2 * 1) + c (n + 2 * 0) = 0
  rw [hs 4, hs 3, hs 2, hs 1, hs 0]
  split_ifs <;> exact weighted_rec _ _ _

private theorem first_factor :
    (1 - X - X ^ 2 : ℤ⟦X⟧) * PowerSeries.mk a023864 = PowerSeries.mk c := by
  rw [show (1 - X - X ^ 2 : ℤ⟦X⟧) * PowerSeries.mk a023864 =
    PowerSeries.mk a023864 - PowerSeries.mk a023864 * X ^ 1 -
      PowerSeries.mk a023864 * X ^ 2 by ring]
  ext n
  simp only [map_sub, coeff_mul_X_pow', coeff_mk]
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp only [if_pos (show 1 ≤ k + 2 by omega), if_pos (show 2 ≤ k + 2 by omega),
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    exact a_rec k

private theorem second_factor :
    ((1 - X ^ 2 - X ^ 4) ^ 2 : ℤ⟦X⟧) * PowerSeries.mk c =
      X + X ^ 2 + 2 * X ^ 3 + X ^ 6 := by
  rw [show ((1 - X ^ 2 - X ^ 4) ^ 2 : ℤ⟦X⟧) * PowerSeries.mk c =
      PowerSeries.mk c - (PowerSeries.mk c * X ^ 2 + PowerSeries.mk c * X ^ 2)
        - PowerSeries.mk c * X ^ 4 + (PowerSeries.mk c * X ^ 6 + PowerSeries.mk c * X ^ 6)
        + PowerSeries.mk c * X ^ 8 by ring,
    show (X + X ^ 2 + 2 * X ^ 3 + X ^ 6 : ℤ⟦X⟧) = X ^ 1 + X ^ 2 + (X ^ 3 + X ^ 3) + X ^ 6 by ring]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    simp only [if_pos (show 2 ≤ k + 8 by omega), if_pos (show 4 ≤ k + 8 by omega),
      if_pos (show 6 ≤ k + 8 by omega), if_pos (show 8 ≤ k + 8 by omega),
      if_neg (show ¬ (k + 8 = 1) by omega), if_neg (show ¬ (k + 8 = 2) by omega),
      if_neg (show ¬ (k + 8 = 3) by omega), if_neg (show ¬ (k + 8 = 6) by omega),
      show k + 8 - 2 = k + 6 by omega, show k + 8 - 4 = k + 4 by omega,
      show k + 8 - 6 = k + 2 by omega, show k + 8 - 8 = k by omega]
    linarith [c_rec k]

end OMA.A023864

open PowerSeries OMA.A023864 in
theorem OMA.solution : type_of% @OMA.S_oeis_a023864.main := by
  rw [mul_comm (1 - X - X ^ 2 : ℤ⟦X⟧), mul_assoc, first_factor, second_factor]
