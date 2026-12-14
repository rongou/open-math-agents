import OMAReductions.R_oeis_a038667_R1
import Mathlib

/-!
Bridge: the integer bound (k+1)|b - a| < a forces a > 0 and gives
|b/a - 1| = |b - a|/a < 1/(k+1); every epsilon > 0 exceeds some 1/(k+1).
-/

theorem OMA.b (f g : ℕ → ℕ)
    (h : ∀ k N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      ((k : ℤ) + 1) * |1 * ((f n : ℕ) : ℤ) - 1 * ((g n : ℕ) : ℤ)| < 1 * ((g n : ℕ) : ℤ)) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      |(f n : ℝ) / (g n : ℝ) - 1| < ε := by
  intro ε c N
  obtain ⟨k, d⟩ := exists_nat_one_div_lt c
  obtain ⟨n, e, p, q⟩ := h k N
  refine ⟨n, e, p, ?_⟩
  have h : ((k : ℝ) + 1) * |1 * (f n : ℝ) - 1 * (g n : ℝ)| < 1 * (g n : ℝ) := by
    exact_mod_cast q
  have i : ((k : ℝ) + 1) * |(f n : ℝ) - (g n : ℝ)| < (g n : ℝ) := by
    simpa only [one_mul] using h
  have j := abs_nonneg ((f n : ℝ) - (g n : ℝ))
  have l : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have m : (0 : ℝ) < (g n : ℝ) := by
    have := mul_nonneg l.le j
    linarith
  rw [div_sub_one m.ne', abs_div, abs_of_pos m, div_lt_iff₀ m]
  have o : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ l] at d
    linarith
  have h3 := mul_lt_mul_of_pos_left i c
  have h4 := mul_nonneg (sub_nonneg.mpr o.le) j
  nlinarith

theorem OMA.solution : OMA.R_oeis_a038667_R1.H1 := by
  intro h
  exact OMA.b OMA.S_oeis_a038667.b OMA.S_oeis_a038667.a h

