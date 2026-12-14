import OMAReductions.R_oeis_a376338_R1_H2_R3
import Mathlib

/-! Use the prime divisors of a square plus one in the even-exponent case. -/
-- Source: reductions/oeis-a376338.R1.H2.R3.lean

namespace OMA.R_oeis_a376338_R1_H2_R3_H1_R1

open OMA.S_oeis_a376338 Finset

private theorem restrict {prime height : ℕ} :
    ∀ d ∈ (prime ^ (2 * height) + 1).primeFactors, d = 2 ∨ d % 4 = 1 := by
  intro d mem
  have pr := Nat.prime_of_mem_primeFactors mem
  have dv := Nat.dvd_of_mem_primeFactors mem
  by_cases two : d = 2
  · exact Or.inl two
  right
  haveI : Fact d.Prime := ⟨pr⟩
  have van := (ZMod.natCast_eq_zero_iff _ d).2 dv
  push_cast at van
  rw [show 2 * height = height + height by omega, pow_add] at van
  have sq : IsSquare (-1 : ZMod d) :=
    ⟨(prime : ZMod d) ^ height, by linear_combination -van⟩
  have ne := ZMod.exists_sq_eq_neg_one_iff.mp sq
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two two)
  omega

def H1 : Prop := ∀ prime height : ℕ, prime.Prime → prime % 4 = 3 → 0 < height →
  (∀ d ∈ (prime ^ (2 * height) + 1).primeFactors, d = 2 ∨ d % 4 = 1) →
  IsTerm (prime ^ (2 * height)) → prime ^ (2 * height) = 49

def H2 : Prop := ∀ prime height : ℕ, prime.Prime → prime % 4 = 3 → 0 < height →
  ¬ IsTerm (prime ^ (2 * height + 1))

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R3.H1 := by
  intro even odd prime exponent pr res two term
  rcases Nat.even_or_odd exponent with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [show h + h = 2 * h by omega] at term ⊢
    exact even prime h pr res (by omega) restrict term
  · exact (odd prime h pr res (by omega) term).elim

end OMA.R_oeis_a376338_R1_H2_R3_H1_R1
