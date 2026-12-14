import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1
import Mathlib

-- Step Mathoverflow75792.complexity_two_pow.R2.H1.R1.H1: hypothesis H1 of reduction Mathoverflow75792.complexity_two_pow.R2.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Mathoverflow75792


namespace OMA.AuxStep

open Mathoverflow75792

theorem selberg : ∀ m k : ℕ, Reachable m k → m ^ 3 ≤ 3 ^ k := by
  intro m k h
  have one (y B : ℕ) (h : (y + 1) ^ 3 ≤ B * 3) : (y + 2) ^ 3 ≤ B * 9 := by
    rcases y with _ | _ | y <;> first | omega | nlinarith [Nat.zero_le (y ^ 3), Nat.zero_le (y ^ 2)]
  induction h with
  | one => decide
  | mul _ _ h1 h2 => rw [mul_pow, pow_add]; exact Nat.mul_le_mul h1 h2
  | @add x y a b hx hy h1 h2 =>
    obtain ⟨x, a, rfl, rfl⟩ := hx.dec
    obtain ⟨y, b, rfl, rfl⟩ := hy.dec
    have := Nat.one_le_pow a 3 (by decide)
    have := Nat.one_le_pow b 3 (by decide)
    rw [pow_add 3 (a + 1), pow_succ 3 a, pow_succ 3 b] at *
    generalize 3 ^ a = A at *
    generalize 3 ^ b = B at *
    rcases x with _ | x
    · nlinarith [one y B h2]
    rcases y with _ | y
    · nlinarith [one _ A h1]
    nlinarith [Nat.mul_le_mul h1 h2, Nat.pow_le_pow_left (show x + 1 + 1 + (y + 1 + 1) ≤ (x + 1 + 1) * (y + 1 + 1) by nlinarith) 3]

end OMA.AuxStep

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1.H1 := by
  unfold OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1.H1
  intro n hn0 hn9 k hk hr
  have h := OMA.AuxStep.selberg _ _ hr
  have h2 : 3 ^ k ≤ 3 ^ (2 * n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 := le_trans h h2
  interval_cases n <;> norm_num at h3
