import OMAReductions.R_oeis_a120122_R1
open Nat

-- Step oeis-a120122.R1.H1: hypothesis H1 of reduction oeis-a120122.R1

/-! digits of 139968 are 1,3,9,9,6,8: product 11664 = 2^4*3^6, sum 36; evaluate totients. -/

theorem OMA.solution : OMA.R_oeis_a120122_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  show 139968 = totient (digits 10 139968).prod * (digits 10 139968).sum
  have hd : digits 10 139968 = [8, 6, 9, 9, 3, 1] := by norm_num
  have ht : totient 11664 = 3888 := by
    have h : (11664 : ℕ) = 2 ^ 4 * 3 ^ 6 := by norm_num
    rw [h, totient_mul (by norm_num), totient_prime_pow (by norm_num) (by norm_num),
      totient_prime_pow (by norm_num) (by norm_num)]
    norm_num
  rw [hd]
  norm_num [ht]
