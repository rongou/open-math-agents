import OMAReductions.R_oeis_a120121_R1
open Nat

/-- The decimal digits give 419904 = 2^6 * 3^8 inside the totient. -/
theorem OMA.solution : OMA.R_oeis_a120121_R1.H1 := by
  change 0 < (139968 : ℕ) ∧
    139968 = totient ((digits 10 139968).prod * (digits 10 139968).sum)
  refine ⟨by norm_num, ?_⟩
  have hd : digits 10 139968 = [8, 6, 9, 9, 3, 1] := by decide
  have hinput : (digits 10 139968).prod * (digits 10 139968).sum =
      (2 : ℕ) ^ (5 + 1) * 3 ^ (7 + 1) := by
    rw [hd]
    decide
  rw [hinput, totient_mul (by decide : (2 ^ (5 + 1)).Coprime (3 ^ (7 + 1))),
    totient_prime_pow_succ prime_two 5, totient_prime_pow_succ prime_three 7]
  norm_num
