import OMAStatements.S_mo_202163
import Mathlib

open LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_202163.main := by
  intro p _ k A _ _ _ _ _ q
  have hchar : CharP (Module.End k A) p := Module.charP_end ⟨1, by
    rw [Ideal.torsionOf_eq_bot_iff_of_noZeroSMulDivisors]
    exact one_ne_zero⟩
  have key : ∀ j : ℕ, (mulLeft k q - mulRight k q : Module.End k A) ^ (p ^ j) =
      mulLeft k (q ^ (p ^ j)) - mulRight k (q ^ (p ^ j)) := by
    intro j
    rw [sub_pow_char_pow_of_commute (p := p) (n := j) (h := commute_mulLeft_right (R := k) q q), pow_mulLeft, pow_mulRight]
  have central : ∀ a : A, (mulLeft k a - mulRight k a : Module.End k A) = 0 ↔
      ∀ h, a * h = h * a := by
    intro a
    rw [LinearMap.ext_iff]
    simp [sub_eq_zero]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have hle : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    have h0 := pow_eq_zero_of_le hle hN
    rw [key] at h0
    exact (central _).1 h0
  · rintro ⟨j, hj⟩
    exact ⟨p ^ j, by rw [key]; exact (central _).2 hj⟩
