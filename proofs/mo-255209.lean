import OMAStatements.S_mo_255209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255209.main := by
  intro p hp h2
  have := Fact.mk hp
  have key := GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p
  have hodd : p % 4 = 1 ∨ p % 4 = 3 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    omega
  rcases hodd with h | h
  · have hc : ZMod.χ₄ (p : ZMod 4) = 1 := by
      simpa using ZMod.χ₄_nat_one_mod_four h
    rw [hc, key]
    constructor <;> constructor <;> intro H <;> omega
  · have hc : ZMod.χ₄ (p : ZMod 4) = -1 := by
      simpa using ZMod.χ₄_nat_three_mod_four h
    rw [hc, key]
    constructor <;> constructor <;> intro H <;> omega
