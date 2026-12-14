import OMAStatements.S_oeis_a041042
import Mathlib

open OMA.S_oeis_a041042

theorem a (k c : ℕ) :
    beta (6 * (k + 1 + 1) + c) = -2702 * beta (6 * (k + 1) + c) - beta (6 * k + c) := by
  rw [show 6 * (k + 1 + 1) + c = 6 * k + c + 12 by ring, beta, show 6 * k + c + 6 = 6 * (k + 1) + c by ring]

theorem b (k : ℕ) : ((block (k + 1)).1 : ℤ) = 51 * (block k).1 + 520 * (block k).2 ∧
    ((block (k + 1)).2 : ℤ) = 260 * (block k).1 + 2651 * (block k).2 := by
  simp [block]

def Q (k : ℕ) : Prop :=
  beta (6 * k + 1) = (-1) ^ k * ((block k).1 : ℤ) ∧
  beta (6 * k + 2) = (-1) ^ k * ((block k).2 : ℤ) ∧
  beta (6 * k + 4) = (-1) ^ k * (((block k).1 + 10 * (block k).2 : ℕ) : ℤ) ∧
  beta (6 * k + 6) = -(-1) ^ k * ((5 * (block k).1 + 51 * (block k).2 : ℕ) : ℤ)

theorem c (k : ℕ) : Q k ∧ Q (k + 1) := by
  induction k with
  | zero => norm_num [Q, block, beta]
  | succ k l =>
    obtain ⟨⟨d, e, f, g⟩, h, i, j, k⟩ := l
    refine ⟨⟨h, i, j, k⟩, ?_⟩
    simp only [Q, a, d, e, f, g, h, i, j, k, Nat.cast_add, Nat.cast_mul, b]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring


open OMA.S_oeis_a041042 in
theorem OMA.solution : type_of% @OMA.S_oeis_a041042.main := by
  intro n
  obtain ⟨⟨m, q, r, s⟩, -⟩ := c (n / 4)
  have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  simp only [numerator, part]
  interval_cases n % 4
  · exact ⟨6 * (n / 4) + 1, by rw [m, abs_mul, Nat.abs_cast]; simp [weights]⟩
  · exact ⟨6 * (n / 4) + 2, by rw [q, abs_mul, Nat.abs_cast]; simp [weights]⟩
  · exact ⟨6 * (n / 4) + 4, by rw [r, abs_mul, Nat.abs_cast]; simp [weights]⟩
  · exact ⟨6 * (n / 4) + 6, by rw [s, abs_mul, Nat.abs_cast]; simp [weights]⟩

