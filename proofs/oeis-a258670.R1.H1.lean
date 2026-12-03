import OMAReductions.R_oeis_a258670_R1
import Mathlib

/-!
Bridge: take f n = (2n)!. For n at least 4, n^4 is at most (n+1)^n, which is at most
n! * (n+1)^n, which is at most (n+n)! = (2n)!. So the hypothesis applies with c = 1, N = 4,
and its conclusion is the target by unfolding a258670.
-/

theorem OMA.a258670_pow_four_le (n : ℕ) (hn : 4 ≤ n) : n ^ 4 ≤ Nat.factorial (2 * n) := by
  have a := @Nat.factorial_mul_pow_le_factorial n n
  have b : n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ n) 4
  have c : (n + 1) ^ 4 ≤ (n + 1) ^ n := Nat.pow_le_pow_right (Nat.succ_pos n) hn
  have d : 0 < Nat.factorial n := Nat.factorial_pos n
  rw [two_mul]
  calc n ^ 4 ≤ (n + 1) ^ n := b.trans c
    _ ≤ Nat.factorial n * (n + 1) ^ n := Nat.le_mul_of_pos_left _ d
    _ ≤ Nat.factorial (n + n) := a

theorem OMA.solution : OMA.R_oeis_a258670_R1.H1 := by
  intro h
  have key : ∀ n : ℕ, n ≥ 4 → (1 : ℝ) * (n : ℝ) ^ 4 ≤ ((Nat.factorial (2 * n) : ℕ) : ℝ) := by
    intro n hn
    rw [one_mul]
    exact_mod_cast OMA.a258670_pow_four_le n hn
  exact h (fun n => Nat.factorial (2 * n)) ⟨1, one_pos, 4, key⟩
