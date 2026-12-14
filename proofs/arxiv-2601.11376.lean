import OMAStatements.S_arxiv_2601_11376
import Mathlib

open OMA.S_arxiv_2601_11376

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_11376.main := by
  intro k p q _ hk hp hq _ _ hne
  let d := Nat.dist (p ^ 3) (k * q ^ 3)
  have hd : 1 ≤ d := by unfold d Nat.dist; omega
  have hpB : p < k * q * d := by
    by_cases h : p < k * q
    · exact h.trans_le (Nat.le_mul_of_pos_right _ hd)
    · have hqp : q + 1 ≤ p := by nlinarith
      have hgap : k * q ^ 3 + p ≤ p ^ 3 := by
        nlinarith [Nat.mul_le_mul_right (q ^ 2) (not_lt.1 h), Nat.mul_le_mul_left p (Nat.pow_le_pow_left hqp 2)]
      have hpd : p ≤ d := by unfold d Nat.dist; omega
      nlinarith [Nat.mul_le_mul_right d (show 2 ≤ k * q by nlinarith)]
  have hqB : q ≤ p * d := by
    by_cases h : q ≤ p
    · exact h.trans (Nat.le_mul_of_pos_right _ hd)
    · have hgap : p ^ 3 + q ≤ k * q ^ 3 := by
        nlinarith [Nat.pow_le_pow_left (not_le.1 h).le 3, Nat.mul_le_mul_right (q ^ 3) hk, Nat.le_self_pow (by decide : 3 ≠ 0) q]
      exact (show q ≤ d by unfold d Nat.dist; omega).trans (Nat.le_mul_of_pos_left _ hp)
  let A := max (p ^ 3) (k * q ^ 3); let B := d * q * k * p
  have hpsq : p ^ 2 < B := by dsimp [B]; nlinarith
  have hB : 1 < B := by nlinarith
  have hbnd : A ^ 2 < B ^ 3 := by
    dsimp [A]; rcases le_total (k * q ^ 3) (p ^ 3) with h | h
    · rw [max_eq_left h, show (p ^ 3) ^ 2 = (p ^ 2) ^ 3 by ring]; exact Nat.pow_lt_pow_left hpsq (by decide)
    · rw [max_eq_right h]
      calc (k * q ^ 3) ^ 2 = k ^ 2 * (q * q) ^ 3 := by ring
        _ < k ^ 3 * (q * q) ^ 3 := Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
        _ ≤ k ^ 3 * (q * (p * d)) ^ 3 := by gcongr
        _ = B ^ 3 := by dsimp [B]; ring
  have hA : 0 < A := (pow_pos hp 3).trans_le (le_max_left _ _)
  have hlog := Real.log_lt_log (by positivity : 0 < (A : ℝ) ^ 2) (by exact_mod_cast hbnd : (A : ℝ) ^ 2 < (B : ℝ) ^ 3)
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog
  exact (div_lt_iff₀ (Real.log_pos (by exact_mod_cast hB))).2 (by linarith)
