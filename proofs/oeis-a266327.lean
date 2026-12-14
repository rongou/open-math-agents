import OMAStatements.S_oeis_a266327
import Mathlib

open OMA.S_oeis_a266327 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t % 2 = 0 ∧ i = t) ∨ (t % 2 = 1 ∧ (i = t - 1 ∨ i = t))) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 20 l c r = (!l && c && !r || l && !c && !r) := by decide
    rw [Bool.eq_iff_iff, state, e, ih, ih, ih]
    simp
    omega

lemma K (n : ℕ) : 1 * (a n : ℤ) = 6 - 5 * (-1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  have e : 2 * n + 1 = 2 * n - 1 + 1 + 1 := by omega
  unfold a
  rw [e, sum_range_succ, sum_range_succ, sum_eq_zero fun k hk => if_neg (by
    rw [S]; simp at hk ⊢; omega)]
  rcases Nat.even_or_odd n with h | h <;> [have := Nat.even_iff.mp h; have := Nat.odd_iff.mp h] <;>
    simp [S, h.neg_one_pow, show 2 * n - (2 * n - 1) = 1 by omega,
      show 2 * n - (2 * n - 1 + 1) = 0 by omega] <;> omega

lemma R (n : ℕ) (hn : 1 < n) : (a n : ℤ) = a (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have := K (m + 2); have := K m
  simp [pow_add] at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a266327.main := by
  refine ⟨K, R, ?_⟩
  have v : a 0 = 1 ∧ a 1 = 11 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) * (1 + X)) = F - F * X ^ 2 by ring,
    show (1 + 11 * X : ℤ⟦X⟧) = X ^ 0 + (11 : ℤ) • X ^ 1 by simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp [v.1, v.2]
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith
