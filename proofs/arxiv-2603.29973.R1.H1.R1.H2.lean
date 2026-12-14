import OMAReductions.R_arxiv_2603_29973_R1_H1_R1
import Mathlib

-- Step arxiv-2603.29973.R1.H1.R1.H2: hypothesis H2 of reduction arxiv-2603.29973.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2603_29973


namespace OMA.AuxStep
open Polynomial

lemma shift (p : ℤ[X]) (B : ℤ) (hb : 0 ≤ B)
    (h : ∀ j, |p.coeff j| * 2 ^ j ≤ B) :
    ∀ j, |(X * p).coeff j| * 2 ^ j ≤ 2 * B := by
  intro j
  cases j with
  | zero => simp [hb]
  | succ j =>
    rw [coeff_X_mul, pow_succ]
    linarith [h j]

lemma bound (n : ℕ) : ∀ j,
    |(((X ^ 2 + C 8 * X + C (-3) : ℤ[X]) ^ n).coeff j)| * 2 ^ j ≤ 24 ^ n := by
  induction n with
  | zero =>
    intro j
    cases j <;> simp [coeff_one]
  | succ n ih =>
    have h := shift _ _ (by positivity) ih
    have hh := shift _ _ (by positivity) h
    intro j
    rw [pow_succ', add_mul, add_mul, sq, mul_assoc, mul_assoc (C _), coeff_add,
      coeff_add, coeff_C_mul, coeff_C_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) (by positivity)) ?_
    rw [abs_mul, abs_mul, pow_succ]
    rw [← sq Polynomial.X]
    norm_num only [abs_neg, abs_of_pos (show (0 : ℤ) < 8 by decide), abs_of_pos (show (0 : ℤ) < 3 by decide)]
    linarith [ih j, h j, hh j, show (0 : ℤ) ≤ 24 ^ n by positivity]

end OMA.AuxStep

theorem OMA.solution : OMA.R_arxiv_2603_29973_R1_H1_R1.H2 := by
  intro k
  have h := OMA.AuxStep.bound (2 * k) (2 * k)
  rw [show (24 : ℤ) = 12 * 2 by norm_num, mul_pow] at h
  have ht := le_of_mul_le_mul_right h (by positivity)
  unfold OMA.S_arxiv_2603_29973.trinomial
  exact_mod_cast ht
