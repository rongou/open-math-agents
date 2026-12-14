import OMAStatements.S_mo_252465
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_252465.main := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  refine ⟨?_, ?_⟩
  · intro d a b hab h
    have ht : h ^ (Nat.totient n : ℤ) = 1 := by
      rw [zpow_natCast]; exact ZMod.pow_totient h
    rw [← zpow_mul]
    have : a * d = 1 - b * (Nat.totient n : ℤ) := by linarith
    rw [this, zpow_sub, zpow_one, mul_comm b, zpow_mul, ht, one_zpow, inv_one, mul_one]
  · intro d
    rw [← Int.isCoprime_iff_gcd_eq_one]
    constructor
    · rintro ⟨a, b, h⟩; exact ⟨a, b, h⟩
    · rintro ⟨a, b, h⟩; exact ⟨a, b, h⟩

