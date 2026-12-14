import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1

/-!
Justin Dehorty's witness for k = 16 is recorded in OEIS A375077.
We use the prime list from PR #44085, based on @Genbox's certificate.
The descending factorial divides the lcm built from Kummer's carry counts.
-/

open Finset

private def witness : ℕ := 20021368432952099

private def primes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 31,
  37, 41, 43, 47, 53, 59, 61, 67, 71, 101,
  107, 113, 137, 149, 151, 167, 311, 367, 379, 389,
  439, 449, 467, 1117, 1693, 1741, 1873, 2531, 2707, 3203,
  4973, 5081, 5273, 8209, 8297, 8521, 9199, 10663, 17959, 19433,
  23669, 34421, 35099, 40423, 51241, 83921, 101833, 116747, 182107, 233837,
  264827, 276343, 286553, 288199, 1214047, 1953233, 5478881, 16614043, 18334271, 20283077,
  28476247, 43049581, 111998779, 171687979}

private def carries (p : ℕ) : ℕ :=
  ((Ico 1 56).filter fun i => p ^ i ≤ witness % p ^ i + witness % p ^ i).card

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1.H1 := by
  intro k _ hk
  have initial := Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial (n := witness)
    (by omega : k + 1 ≤ 17))
  refine ⟨witness, initial.trans ?_⟩
  have covered : witness.descFactorial 17 ∣ primes.lcm (fun p => p ^ carries p) := by
    decide +kernel
  have prime : ∀ p ∈ primes, p.Prime := by norm_num [primes]
  refine covered.trans (lcm_dvd ?_)
  intro p hp
  have hpPrime := prime p hp
  have hlog : Nat.log p (witness + witness) < 56 :=
    (Nat.log_anti_left (by decide : 1 < 2) hpPrime.two_le).trans_lt (by decide +kernel)
  apply (hpPrime.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero witness)).2
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hpPrime hlog, carries]
