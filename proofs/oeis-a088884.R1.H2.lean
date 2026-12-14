import OMAReductions.R_oeis_a088884_R1
import Mathlib

-- Step oeis-a088884.R1.H2: hypothesis H2 of reduction oeis-a088884.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a088884


namespace OMA.AuxStep
open OMA.S_oeis_a088884

theorem rev_mod (p : ℕ) : concatRev p % 3 = (2 * p) % 3 := by
  have h1 : Nat.ofDigits 10 (Nat.digits 10 p).reverse ≡ (Nat.digits 10 p).reverse.sum [MOD 3] := by
    have := Nat.ofDigits_modEq 10 3 (Nat.digits 10 p).reverse
    have h2 : Nat.ofDigits (10 % 3) (Nat.digits 10 p).reverse = (Nat.digits 10 p).reverse.sum := by
      have : (10 % 3 : ℕ) = 1 := by norm_num
      rw [this, Nat.ofDigits_one]
    rw [h2] at this
    exact this
  have h3 : p ≡ (Nat.digits 10 p).sum [MOD 3] := Nat.modEq_three_digits_sum p
  rw [List.sum_reverse] at h1
  have h4 : 10 ^ (Nat.digits 10 p).length ≡ 1 [MOD 3] := by
    have : 10 ≡ 1 [MOD 3] := by decide
    simpa using this.pow (Nat.digits 10 p).length
  have h5 : concatRev p ≡ p * 1 + p [MOD 3] := by
    unfold concatRev
    exact (h4.mul_left p).add (h1.trans h3.symm)
  have : concatRev p % 3 = (p * 1 + p) % 3 := h5
  omega

theorem ge (p : ℕ) (hp : p.Prime) : 20 ≤ concatRev p := by
  unfold concatRev
  have h2 := hp.two_le
  have : 10 ≤ 10 ^ (Nat.digits 10 p).length := by
    have : 1 ≤ (Nat.digits 10 p).length := by
      rw [Nat.digits_def' (by norm_num) (by omega)]; simp
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) this
  have h6 := Nat.mul_le_mul h2 this
  omega

end OMA.AuxStep

open OMA.S_oeis_a088884 in
theorem OMA.solution : OMA.R_oeis_a088884_R1.H2 := by
  unfold OMA.R_oeis_a088884_R1.H2
  intro p hp
  have hm := OMA.AuxStep.rev_mod p
  have hg := OMA.AuxStep.ge p hp
  have h3 : concatRev p % 3 ≠ 0 ∨ p = 3 := by
    by_cases h : p = 3
    · exact Or.inr h
    · left
      have : ¬ 3 ∣ p := fun hd => h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd).symm
      omega
  rcases h3 with h3 | h3
  · have key : ¬ ((concatRev p - 2).Prime ∧ (concatRev p + 2).Prime) := by
      rintro ⟨hq, hq2⟩
      have : concatRev p % 3 = 2 ∨ concatRev p % 3 = 1 := by omega
      rcases this with h | h
      · have hd : 3 ∣ concatRev p - 2 := by omega
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 hd
        omega
      · have hd : 3 ∣ concatRev p + 2 := by omega
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq2).1 hd
        omega
    exact ⟨fun a b => key ⟨a, b⟩, fun a b => key ⟨b, a⟩⟩
  · subst h3
    have : concatRev 3 = 33 := by
      unfold concatRev; norm_num
    rw [this]
    constructor <;> intro h h' <;> revert h h' <;> norm_num
