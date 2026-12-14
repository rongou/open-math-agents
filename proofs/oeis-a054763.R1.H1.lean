import OMAReductions.R_oeis_a054763_R1
import Mathlib

/-!
Bridge for the limit 1/2: the integer bound (k+1)|2Z - N| < 2N forces N > 0 and gives
|Z/N - 1/2| = |2Z - N|/(2N) < 1/(k+1); every epsilon > 0 exceeds some 1/(k+1).
-/

open Filter

theorem OMA.b (f g : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N,
      ((k : ℤ) + 1) * |2 * ((f x : ℕ) : ℤ) - 1 * ((g x : ℕ) : ℤ)| < 2 * ((g x : ℕ) : ℤ)) :
    Tendsto (fun x : ℕ => (f x : ℝ) / (g x : ℝ)) atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε a
  obtain ⟨k, b⟩ := exists_nat_one_div_lt a
  obtain ⟨N, c⟩ := h k
  refine ⟨N, fun x d => ?_⟩
  have e := c x d
  have q : ((k : ℝ) + 1) * |2 * (f x : ℝ) - 1 * (g x : ℝ)| < 2 * (g x : ℝ) := by
    exact_mod_cast e
  have r : ((k : ℝ) + 1) * |2 * (f x : ℝ) - (g x : ℝ)| < 2 * (g x : ℝ) := by
    simpa only [one_mul] using q
  have h := abs_nonneg (2 * (f x : ℝ) - (g x : ℝ))
  have i : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have j : (0 : ℝ) < (g x : ℝ) := by
    have := mul_nonneg i.le h
    linarith
  have l : (0 : ℝ) < 2 * (g x : ℝ) := by linarith
  have m : (f x : ℝ) / (g x : ℝ) - 1 / 2
      = (2 * (f x : ℝ) - (g x : ℝ)) / (2 * (g x : ℝ)) := by
    rw [div_sub_div _ _ j.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [Real.dist_eq, m, abs_div, abs_of_pos l, div_lt_iff₀ l]
  have n : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ i] at b
    linarith
  have o := mul_lt_mul_of_pos_left r a
  have p := mul_nonneg (sub_nonneg.mpr n.le) h
  nlinarith

theorem OMA.solution : OMA.R_oeis_a054763_R1.H1 := by
  intro h
  exact OMA.b
    (fun N => ((Finset.Icc 1 N).filter (fun k => OMA.S_oeis_a054763.a k = 0)).card)
    (fun N => N) h

