import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1
import Mathlib

-- Reduction Selfridge.selfridge_conjecture.R1.H2.R1.H1.R1
-- Credit: @Ho2ru

/-!
For cofactors k ≤ 1024, the possible prime factors come from the two gcds
of the base-two Fermat numerator and the adjacent Fibonacci numbers. Each
integer gcd factorization, prime factor test, and reduced residue is
checked by the kernel. Period reduction prevents evaluation at the large
candidate exponent or Fibonacci index. Above 1024 the two remaining
hypotheses separate the two possible signs of the Fibonacci test at p.
-/

namespace SelfridgeCofactor

theorem possible_prime_divisor {k p : ℕ}
    (hpow : 2 ^ (k - 1) ≡ 1 [MOD p])
    (hfib : p ∣ (p - 1).fib.gcd (k + 1).fib ∨
      p ∣ (p + 1).fib.gcd (k - 1).fib) :
    p ∣ (2 ^ (k - 1) - 1).gcd (k - 1).fib ∨
      p ∣ (2 ^ (k - 1) - 1).gcd (k + 1).fib := by
  have hp : p ∣ 2 ^ (k - 1) - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mp hpow.symm
  rcases hfib with h | h
  · exact Or.inr (Nat.dvd_gcd hp (h.trans (Nat.gcd_dvd_right _ _)))
  · exact Or.inl (Nat.dvd_gcd hp (h.trans (Nat.gcd_dvd_right _ _)))

theorem pow_index_mod {a n m T : ℕ}
    (h : a ^ T ≡ 1 [MOD m]) : a ^ n ≡ a ^ (n % T) [MOD m] := by
  have hpow : a ^ n = a ^ (n % T) * (a ^ T) ^ (n / T) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [hpow]
  simpa only [one_pow, mul_one] using (Nat.ModEq.refl (a ^ (n % T))).mul (h.pow (n / T))

private theorem fib_pair_period (m T n : ℕ)
    (hzero : T.fib ≡ 0 [MOD m]) (hone : (T + 1).fib ≡ 1 [MOD m]) :
    (T + n).fib ≡ n.fib [MOD m] ∧ (T + n + 1).fib ≡ (n + 1).fib [MOD m] := by
  induction n with
  | zero => simpa using And.intro hzero hone
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using ih.2
    · change (T + (n+1) + 1).fib ≡ (n+1+1).fib [MOD m]
      rw [show T + (n+1) + 1 = (T+n)+2 by omega, show n+1+1 = n+2 by omega]
      rw [Nat.fib_add_two (n := T+n), Nat.fib_add_two (n := n)]
      exact ih.1.add ih.2

theorem fib_index_mod {T m : ℕ}
    (hzero : T.fib ≡ 0 [MOD m]) (hone : (T+1).fib ≡ 1 [MOD m]) (n : ℕ) :
    n.fib ≡ (n % T).fib [MOD m] := by
  have hs (q : ℕ) : (n % T + T*q).fib ≡ (n%T).fib [MOD m] := by
    induction q with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using Nat.ModEq.refl ((n%T).fib)
    | succ q ih =>
      rw [show n % T + T*(q+1) = T+(n%T+T*q) by ring]
      exact (fib_pair_period m T _ hzero hone).1.trans ih
  simpa only [Nat.mod_add_div] using hs (n/T)

end SelfridgeCofactor

namespace SelfridgeCofactor

private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_191 : Nat.Prime 191 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_461 : Nat.Prime 461 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_499 : Nat.Prime 499 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_521 : Nat.Prime 521 := by norm_num
private theorem prime_523 : Nat.Prime 523 := by norm_num
private theorem prime_541 : Nat.Prime 541 := by norm_num
private theorem prime_547 : Nat.Prime 547 := by norm_num
private theorem prime_557 : Nat.Prime 557 := by norm_num
private theorem prime_563 : Nat.Prime 563 := by norm_num
private theorem prime_569 : Nat.Prime 569 := by norm_num
private theorem prime_571 : Nat.Prime 571 := by norm_num
private theorem prime_577 : Nat.Prime 577 := by norm_num
private theorem prime_587 : Nat.Prime 587 := by norm_num
private theorem prime_593 : Nat.Prime 593 := by norm_num
private theorem prime_599 : Nat.Prime 599 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_607 : Nat.Prime 607 := by norm_num
private theorem prime_613 : Nat.Prime 613 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_619 : Nat.Prime 619 := by norm_num
private theorem prime_631 : Nat.Prime 631 := by norm_num
private theorem prime_641 : Nat.Prime 641 := by norm_num
private theorem prime_643 : Nat.Prime 643 := by norm_num
private theorem prime_647 : Nat.Prime 647 := by norm_num
private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_659 : Nat.Prime 659 := by norm_num
private theorem prime_661 : Nat.Prime 661 := by norm_num
private theorem prime_673 : Nat.Prime 673 := by norm_num
private theorem prime_677 : Nat.Prime 677 := by norm_num
private theorem prime_683 : Nat.Prime 683 := by norm_num
private theorem prime_691 : Nat.Prime 691 := by norm_num
private theorem prime_701 : Nat.Prime 701 := by norm_num
private theorem prime_709 : Nat.Prime 709 := by norm_num
private theorem prime_719 : Nat.Prime 719 := by norm_num
private theorem prime_727 : Nat.Prime 727 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_739 : Nat.Prime 739 := by norm_num
private theorem prime_743 : Nat.Prime 743 := by norm_num
private theorem prime_751 : Nat.Prime 751 := by norm_num
private theorem prime_757 : Nat.Prime 757 := by norm_num
private theorem prime_761 : Nat.Prime 761 := by norm_num
private theorem prime_769 : Nat.Prime 769 := by norm_num
private theorem prime_773 : Nat.Prime 773 := by norm_num
private theorem prime_787 : Nat.Prime 787 := by norm_num
private theorem prime_797 : Nat.Prime 797 := by norm_num
private theorem prime_809 : Nat.Prime 809 := by norm_num
private theorem prime_811 : Nat.Prime 811 := by norm_num
private theorem prime_821 : Nat.Prime 821 := by norm_num
private theorem prime_823 : Nat.Prime 823 := by norm_num
private theorem prime_827 : Nat.Prime 827 := by norm_num
private theorem prime_829 : Nat.Prime 829 := by norm_num
private theorem prime_839 : Nat.Prime 839 := by norm_num
private theorem prime_853 : Nat.Prime 853 := by norm_num
private theorem prime_857 : Nat.Prime 857 := by norm_num
private theorem prime_859 : Nat.Prime 859 := by norm_num
private theorem prime_863 : Nat.Prime 863 := by norm_num
private theorem prime_877 : Nat.Prime 877 := by norm_num
private theorem prime_881 : Nat.Prime 881 := by norm_num
private theorem prime_883 : Nat.Prime 883 := by norm_num
private theorem prime_887 : Nat.Prime 887 := by norm_num
private theorem prime_907 : Nat.Prime 907 := by norm_num
private theorem prime_911 : Nat.Prime 911 := by norm_num
private theorem prime_919 : Nat.Prime 919 := by norm_num
private theorem prime_929 : Nat.Prime 929 := by norm_num
private theorem prime_937 : Nat.Prime 937 := by norm_num
private theorem prime_941 : Nat.Prime 941 := by norm_num
private theorem prime_947 : Nat.Prime 947 := by norm_num
private theorem prime_953 : Nat.Prime 953 := by norm_num
private theorem prime_967 : Nat.Prime 967 := by norm_num
private theorem prime_971 : Nat.Prime 971 := by norm_num
private theorem prime_977 : Nat.Prime 977 := by norm_num
private theorem prime_983 : Nat.Prime 983 := by norm_num
private theorem prime_991 : Nat.Prime 991 := by norm_num
private theorem prime_997 : Nat.Prime 997 := by norm_num
private theorem prime_1009 : Nat.Prime 1009 := by norm_num
private theorem prime_1013 : Nat.Prime 1013 := by norm_num
private theorem prime_1019 : Nat.Prime 1019 := by norm_num
private theorem prime_1021 : Nat.Prime 1021 := by norm_num
private theorem prime_1049 : Nat.Prime 1049 := by norm_num
private theorem prime_1069 : Nat.Prime 1069 := by norm_num
private theorem prime_1201 : Nat.Prime 1201 := by norm_num
private theorem prime_1249 : Nat.Prime 1249 := by norm_num
private theorem prime_1289 : Nat.Prime 1289 := by norm_num
private theorem prime_1321 : Nat.Prime 1321 := by norm_num
private theorem prime_1361 : Nat.Prime 1361 := by norm_num
private theorem prime_1471 : Nat.Prime 1471 := by norm_num
private theorem prime_1481 : Nat.Prime 1481 := by norm_num
private theorem prime_1579 : Nat.Prime 1579 := by norm_num
private theorem prime_1601 : Nat.Prime 1601 := by norm_num
private theorem prime_1721 : Nat.Prime 1721 := by norm_num
private theorem prime_1801 : Nat.Prime 1801 := by norm_num
private theorem prime_1999 : Nat.Prime 1999 := by norm_num
private theorem prime_2089 : Nat.Prime 2089 := by norm_num
private theorem prime_2251 : Nat.Prime 2251 := by norm_num
private theorem prime_2281 : Nat.Prime 2281 := by norm_num
private theorem prime_2441 : Nat.Prime 2441 := by norm_num
private theorem prime_2689 : Nat.Prime 2689 := by norm_num
private theorem prime_2731 : Nat.Prime 2731 := by norm_num
private theorem prime_2749 : Nat.Prime 2749 := by norm_num
private theorem prime_3049 : Nat.Prime 3049 := by norm_num
private theorem prime_3089 : Nat.Prime 3089 := by norm_num
private theorem prime_3121 : Nat.Prime 3121 := by norm_num
private theorem prime_3251 : Nat.Prime 3251 := by norm_num
private theorem prime_3529 : Nat.Prime 3529 := by norm_num
private theorem prime_4001 : Nat.Prime 4001 := by norm_num
private theorem prime_4049 : Nat.Prime 4049 := by norm_num
private theorem prime_4751 : Nat.Prime 4751 := by norm_num
private theorem prime_5981 : Nat.Prime 5981 := by norm_num
private theorem prime_8081 : Nat.Prime 8081 := by norm_num
private theorem prime_12641 : Nat.Prime 12641 := by norm_num

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_0 {k p : ℕ} (hlo : 0 ≤ k) (hhi : k ≤ 31)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (2:ℕ)) hkodd
  · have hfactor : (2^(3-1)-1).gcd (3-1).fib *
      (2^(3-1)-1).gcd (3+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*3) hlarge
  · exact (by decide +kernel : ¬ Odd (4:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (5:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (6:ℕ)) hkodd
  · have hfactor : (2^(7-1)-1).gcd (7-1).fib *
      (2^(7-1)-1).gcd (7+1).fib = 3^1 * (7^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*7) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*7) hlarge
  · exact (by decide +kernel : ¬ Odd (8:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (9:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (10:ℕ)) hkodd
  · have hfactor : (2^(11-1)-1).gcd (11-1).fib *
      (2^(11-1)-1).gcd (11+1).fib = 3^1 * (11^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*11) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*11) hlarge
  · exact (by decide +kernel : ¬ Odd (12:ℕ)) hkodd
  · have hfactor : (2^(13-1)-1).gcd (13-1).fib *
      (2^(13-1)-1).gcd (13+1).fib = 3^2 * (13^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*13) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*13) hlarge
  · exact (by decide +kernel : ¬ Odd (14:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (15:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (16:ℕ)) hkodd
  · have hfactor : (2^(17-1)-1).gcd (17-1).fib *
      (2^(17-1)-1).gcd (17+1).fib = 3^1 * (17^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*17) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 17*17) hlarge
  · exact (by decide +kernel : ¬ Odd (18:ℕ)) hkodd
  · have hfactor : (2^(19-1)-1).gcd (19-1).fib *
      (2^(19-1)-1).gcd (19+1).fib = 3^1 * (19^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*19) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*19) hlarge
  · exact (by decide +kernel : ¬ Odd (20:ℕ)) hkodd
  · have hfactor : (2^(21-1)-1).gcd (21-1).fib *
      (2^(21-1)-1).gcd (21+1).fib = 3^1 * (5^1 * (11^1 * (41^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*21) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*21) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*21) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 41*21) hlarge
  · exact (by decide +kernel : ¬ Odd (22:ℕ)) hkodd
  · have hfactor : (2^(23-1)-1).gcd (23-1).fib *
      (2^(23-1)-1).gcd (23+1).fib = 3^1 * (23^1 * (89^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*23) hlarge
    · have ep : p = 23 := (Nat.prime_dvd_prime_iff_eq hp prime_23).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 23*23) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 89*23) hlarge
  · exact (by decide +kernel : ¬ Odd (24:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (25:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (26:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (27:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (28:ℕ)) hkodd
  · have hfactor : (2^(29-1)-1).gcd (29-1).fib *
      (2^(29-1)-1).gcd (29+1).fib = 3^1 * (5^1 * (29^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*29) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*29) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 29*29) hlarge
  · exact (by decide +kernel : ¬ Odd (30:ℕ)) hkodd
  · have hfactor : (2^(31-1)-1).gcd (31-1).fib *
      (2^(31-1)-1).gcd (31+1).fib = 3^1 * (7^1 * (11^1 * (31^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*31) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*31) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*31) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 31*31) hlarge

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_32 {k p : ℕ} (hlo : 32 ≤ k) (hhi : k ≤ 63)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (32:ℕ)) hkodd
  · have hfactor : (2^(33-1)-1).gcd (33-1).fib *
      (2^(33-1)-1).gcd (33+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*33) hlarge
  · exact (by decide +kernel : ¬ Odd (34:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (35:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (36:ℕ)) hkodd
  · have hfactor : (2^(37-1)-1).gcd (37-1).fib *
      (2^(37-1)-1).gcd (37+1).fib = 3^3 * (19^1 * (37^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*37) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*37) hlarge
    · have ep : p = 37 := (Nat.prime_dvd_prime_iff_eq hp prime_37).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 37*37) hlarge
  · exact (by decide +kernel : ¬ Odd (38:ℕ)) hkodd
  · have hfactor : (2^(39-1)-1).gcd (39-1).fib *
      (2^(39-1)-1).gcd (39+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*39) hlarge
  · exact (by decide +kernel : ¬ Odd (40:ℕ)) hkodd
  · have hfactor : (2^(41-1)-1).gcd (41-1).fib *
      (2^(41-1)-1).gcd (41+1).fib = 3^1 * (5^1 * (11^1 * (41^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*41) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*41) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*41) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 41*41) hlarge
  · exact (by decide +kernel : ¬ Odd (42:ℕ)) hkodd
  · have hfactor : (2^(43-1)-1).gcd (43-1).fib *
      (2^(43-1)-1).gcd (43+1).fib = 3^1 * (43^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*43) hlarge
    · have ep : p = 43 := (Nat.prime_dvd_prime_iff_eq hp prime_43).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 43*43) hlarge
  · exact (by decide +kernel : ¬ Odd (44:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (45:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (46:ℕ)) hkodd
  · have hfactor : (2^(47-1)-1).gcd (47-1).fib *
      (2^(47-1)-1).gcd (47+1).fib = 3^1 * (47^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*47) hlarge
    · have ep : p = 47 := (Nat.prime_dvd_prime_iff_eq hp prime_47).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 47*47) hlarge
  · exact (by decide +kernel : ¬ Odd (48:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (49:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (50:ℕ)) hkodd
  · have hfactor : (2^(51-1)-1).gcd (51-1).fib *
      (2^(51-1)-1).gcd (51+1).fib = 3^1 * (11^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*51) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*51) hlarge
  · exact (by decide +kernel : ¬ Odd (52:ℕ)) hkodd
  · have hfactor : (2^(53-1)-1).gcd (53-1).fib *
      (2^(53-1)-1).gcd (53+1).fib = 3^1 * (53^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*53) hlarge
    · have ep : p = 53 := (Nat.prime_dvd_prime_iff_eq hp prime_53).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 53*53) hlarge
  · exact (by decide +kernel : ¬ Odd (54:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (55:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (56:ℕ)) hkodd
  · have hfactor : (2^(57-1)-1).gcd (57-1).fib *
      (2^(57-1)-1).gcd (57+1).fib = 3^1 * (29^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*57) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 29*57) hlarge
  · exact (by decide +kernel : ¬ Odd (58:ℕ)) hkodd
  · have hfactor : (2^(59-1)-1).gcd (59-1).fib *
      (2^(59-1)-1).gcd (59+1).fib = 3^1 * (59^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*59) hlarge
    · have ep : p = 59 := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 59*59) hlarge
  · exact (by decide +kernel : ¬ Odd (60:ℕ)) hkodd
  · have hfactor : (2^(61-1)-1).gcd (61-1).fib *
      (2^(61-1)-1).gcd (61+1).fib = 3^2 * (5^1 * (11^1 * (31^1 * (41^1 * (61^1))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*61) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*61) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*61) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 31*61) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 41*61) hlarge
    · have ep : p = 61 := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 61*61) hlarge
  · exact (by decide +kernel : ¬ Odd (62:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (63:ℕ)) hsq

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_64 {k p : ℕ} (hlo : 64 ≤ k) (hhi : k ≤ 95)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (64:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (65:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (66:ℕ)) hkodd
  · have hfactor : (2^(67-1)-1).gcd (67-1).fib *
      (2^(67-1)-1).gcd (67+1).fib = 3^1 * (67^1 * (89^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*67) hlarge
    · have ep : p = 67 := (Nat.prime_dvd_prime_iff_eq hp prime_67).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 67*67) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 89*67) hlarge
  · exact (by decide +kernel : ¬ Odd (68:ℕ)) hkodd
  · have hfactor : (2^(69-1)-1).gcd (69-1).fib *
      (2^(69-1)-1).gcd (69+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*69) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*69) hlarge
  · exact (by decide +kernel : ¬ Odd (70:ℕ)) hkodd
  · have hfactor : (2^(71-1)-1).gcd (71-1).fib *
      (2^(71-1)-1).gcd (71+1).fib = 3^1 * (11^1 * (71^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*71) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*71) hlarge
    · have ep : p = 71 := (Nat.prime_dvd_prime_iff_eq hp prime_71).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 71*71) hlarge
  · exact (by decide +kernel : ¬ Odd (72:ℕ)) hkodd
  · have hfactor : (2^(73-1)-1).gcd (73-1).fib *
      (2^(73-1)-1).gcd (73+1).fib = 3^3 * (7^1 * (17^1 * (19^1 * (73^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*73) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*73) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 17*73) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*73) hlarge
    · have ep : p = 73 := (Nat.prime_dvd_prime_iff_eq hp prime_73).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 73*73) hlarge
  · exact (by decide +kernel : ¬ Odd (74:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (75:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (76:ℕ)) hkodd
  · have hfactor : (2^(77-1)-1).gcd (77-1).fib *
      (2^(77-1)-1).gcd (77+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*77) hlarge
  · exact (by decide +kernel : ¬ Odd (78:ℕ)) hkodd
  · have hfactor : (2^(79-1)-1).gcd (79-1).fib *
      (2^(79-1)-1).gcd (79+1).fib = 3^1 * (7^1 * (79^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*79) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*79) hlarge
    · have ep : p = 79 := (Nat.prime_dvd_prime_iff_eq hp prime_79).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 79*79) hlarge
  · exact (by decide +kernel : ¬ Odd (80:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (81:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (82:ℕ)) hkodd
  · have hfactor : (2^(83-1)-1).gcd (83-1).fib *
      (2^(83-1)-1).gcd (83+1).fib = 3^1 * (83^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*83) hlarge
    · have ep : p = 83 := (Nat.prime_dvd_prime_iff_eq hp prime_83).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 83*83) hlarge
  · exact (by decide +kernel : ¬ Odd (84:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (85:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (86:ℕ)) hkodd
  · have hfactor : (2^(87-1)-1).gcd (87-1).fib *
      (2^(87-1)-1).gcd (87+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*87) hlarge
  · exact (by decide +kernel : ¬ Odd (88:ℕ)) hkodd
  · have hfactor : (2^(89-1)-1).gcd (89-1).fib *
      (2^(89-1)-1).gcd (89+1).fib = 3^1 * (5^1 * (17^1 * (89^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*89) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*89) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 17*89) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 89*89) hlarge
  · exact (by decide +kernel : ¬ Odd (90:ℕ)) hkodd
  · have hfactor : (2^(91-1)-1).gcd (91-1).fib *
      (2^(91-1)-1).gcd (91+1).fib = 3^1 * (11^1 * (19^1 * (31^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*91) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*91) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*91) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 31*91) hlarge
  · exact (by decide +kernel : ¬ Odd (92:ℕ)) hkodd
  · have hfactor : (2^(93-1)-1).gcd (93-1).fib *
      (2^(93-1)-1).gcd (93+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*93) hlarge
  · exact (by decide +kernel : ¬ Odd (94:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (95:ℕ)%5=0)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_96 {k p : ℕ} (hlo : 96 ≤ k) (hhi : k ≤ 127)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (96:ℕ)) hkodd
  · have hfactor : (2^(97-1)-1).gcd (97-1).fib *
      (2^(97-1)-1).gcd (97+1).fib = 3^2 * (7^1 * (13^1 * (97^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*97) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*97) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*97) hlarge
    · have ep : p = 97 := (Nat.prime_dvd_prime_iff_eq hp prime_97).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 97*97) hlarge
  · exact (by decide +kernel : ¬ Odd (98:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (99:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (100:ℕ)) hkodd
  · have hfactor : (2^(101-1)-1).gcd (101-1).fib *
      (2^(101-1)-1).gcd (101+1).fib = 3^1 * (5^2 * (11^1 * (41^1 * (101^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*101) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*101) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*101) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 41*101) hlarge
    · have ep : p = 101 := (Nat.prime_dvd_prime_iff_eq hp prime_101).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 101 101) hcop
  · exact (by decide +kernel : ¬ Odd (102:ℕ)) hkodd
  · have hfactor : (2^(103-1)-1).gcd (103-1).fib *
      (2^(103-1)-1).gcd (103+1).fib = 3^1 * (7^1 * (103^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*103) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*103) hlarge
    · have ep : p = 103 := (Nat.prime_dvd_prime_iff_eq hp prime_103).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 103 103) hcop
  · exact (by decide +kernel : ¬ Odd (104:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (105:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (106:ℕ)) hkodd
  · have hfactor : (2^(107-1)-1).gcd (107-1).fib *
      (2^(107-1)-1).gcd (107+1).fib = 3^1 * (107^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*107) hlarge
    · have ep : p = 107 := (Nat.prime_dvd_prime_iff_eq hp prime_107).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 107 107) hcop
  · exact (by decide +kernel : ¬ Odd (108:ℕ)) hkodd
  · have hfactor : (2^(109-1)-1).gcd (109-1).fib *
      (2^(109-1)-1).gcd (109+1).fib = 3^4 * (5^1 * (19^1 * (109^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*109) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*109) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*109) hlarge
    · have ep : p = 109 := (Nat.prime_dvd_prime_iff_eq hp prime_109).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 109 109) hcop
  · exact (by decide +kernel : ¬ Odd (110:ℕ)) hkodd
  · have hfactor : (2^(111-1)-1).gcd (111-1).fib *
      (2^(111-1)-1).gcd (111+1).fib = 3^1 * (11^2 * (89^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*111) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*111) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 89*111) hlarge
  · exact (by decide +kernel : ¬ Odd (112:ℕ)) hkodd
  · have hfactor : (2^(113-1)-1).gcd (113-1).fib *
      (2^(113-1)-1).gcd (113+1).fib = 3^1 * (29^1 * (113^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*113) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 29*113) hlarge
    · have ep : p = 113 := (Nat.prime_dvd_prime_iff_eq hp prime_113).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 113 113) hcop
  · exact (by decide +kernel : ¬ Odd (114:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (115:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (116:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (117:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (118:ℕ)) hkodd
  · have hfactor : (2^(119-1)-1).gcd (119-1).fib *
      (2^(119-1)-1).gcd (119+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*119) hlarge
  · exact (by decide +kernel : ¬ Odd (120:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (121:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (122:ℕ)) hkodd
  · have hfactor : (2^(123-1)-1).gcd (123-1).fib *
      (2^(123-1)-1).gcd (123+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*123) hlarge
  · exact (by decide +kernel : ¬ Odd (124:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (125:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (126:ℕ)) hkodd
  · have hfactor : (2^(127-1)-1).gcd (127-1).fib *
      (2^(127-1)-1).gcd (127+1).fib = 3^1 * (7^1 * (19^1 * (127^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*127) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*127) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*127) hlarge
    · have ep : p = 127 := (Nat.prime_dvd_prime_iff_eq hp prime_127).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 127 127) hcop

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_128 {k p : ℕ} (hlo : 128 ≤ k) (hhi : k ≤ 159)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (128:ℕ)) hkodd
  · have hfactor : (2^(129-1)-1).gcd (129-1).fib *
      (2^(129-1)-1).gcd (129+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*129) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*129) hlarge
  · exact (by decide +kernel : ¬ Odd (130:ℕ)) hkodd
  · have hfactor : (2^(131-1)-1).gcd (131-1).fib *
      (2^(131-1)-1).gcd (131+1).fib = 3^1 * (11^1 * (131^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*131) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*131) hlarge
    · have ep : p = 131 := (Nat.prime_dvd_prime_iff_eq hp prime_131).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 131 131) hcop
  · exact (by decide +kernel : ¬ Odd (132:ℕ)) hkodd
  · have hfactor : (2^(133-1)-1).gcd (133-1).fib *
      (2^(133-1)-1).gcd (133+1).fib = 3^2 * (89^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*133) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^18 ≡ 1 [MOD 133] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((89*133-1)%18) ≡ 1 [MOD 133] := by decide +kernel
      exact hfail ((pow_index_mod (n := 89*133-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (134:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (135:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (136:ℕ)) hkodd
  · have hfactor : (2^(137-1)-1).gcd (137-1).fib *
      (2^(137-1)-1).gcd (137+1).fib = 3^1 * (137^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*137) hlarge
    · have ep : p = 137 := (Nat.prime_dvd_prime_iff_eq hp prime_137).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 137 137) hcop
  · exact (by decide +kernel : ¬ Odd (138:ℕ)) hkodd
  · have hfactor : (2^(139-1)-1).gcd (139-1).fib *
      (2^(139-1)-1).gcd (139+1).fib = 3^1 * (139^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*139) hlarge
    · have ep : p = 139 := (Nat.prime_dvd_prime_iff_eq hp prime_139).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 139 139) hcop
  · exact (by decide +kernel : ¬ Odd (140:ℕ)) hkodd
  · have hfactor : (2^(141-1)-1).gcd (141-1).fib *
      (2^(141-1)-1).gcd (141+1).fib = 3^1 * (5^1 * (11^1 * (29^1 * (41^1 * (71^1 * (281^1)))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*141) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*141) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*141) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 29*141) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 41*141) hlarge
    · have ep : p = 71 := (Nat.prime_dvd_prime_iff_eq hp prime_71).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (71*141 ≡ 2 [MOD 5] ∨ 71*141 ≡ 3 [MOD 5])) hmod
    · have ep : p = 281 := (Nat.prime_dvd_prime_iff_eq hp prime_281).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (281*141 ≡ 2 [MOD 5] ∨ 281*141 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (142:ℕ)) hkodd
  · have hfactor : (2^(143-1)-1).gcd (143-1).fib *
      (2^(143-1)-1).gcd (143+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*143) hlarge
  · exact (by decide +kernel : ¬ Odd (144:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (145:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (146:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (147:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (148:ℕ)) hkodd
  · have hfactor : (2^(149-1)-1).gcd (149-1).fib *
      (2^(149-1)-1).gcd (149+1).fib = 3^1 * (5^1 * (149^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*149) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*149) hlarge
    · have ep : p = 149 := (Nat.prime_dvd_prime_iff_eq hp prime_149).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 149 149) hcop
  · exact (by decide +kernel : ¬ Odd (150:ℕ)) hkodd
  · have hfactor : (2^(151-1)-1).gcd (151-1).fib *
      (2^(151-1)-1).gcd (151+1).fib = 3^1 * (7^1 * (11^1 * (31^1 * (151^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*151) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*151) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*151) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 31*151) hlarge
    · have ep : p = 151 := (Nat.prime_dvd_prime_iff_eq hp prime_151).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 151 151) hcop
  · exact (by decide +kernel : ¬ Odd (152:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (153:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (154:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (155:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (156:ℕ)) hkodd
  · have hfactor : (2^(157-1)-1).gcd (157-1).fib *
      (2^(157-1)-1).gcd (157+1).fib = 3^2 * (79^1 * (157^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*157) hlarge
    · have ep : p = 79 := (Nat.prime_dvd_prime_iff_eq hp prime_79).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^52 ≡ 1 [MOD 157] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((79*157-1)%52) ≡ 1 [MOD 157] := by decide +kernel
      exact hfail ((pow_index_mod (n := 79*157-1) hpow).symm.trans hfermat)
    · have ep : p = 157 := (Nat.prime_dvd_prime_iff_eq hp prime_157).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 157 157) hcop
  · exact (by decide +kernel : ¬ Odd (158:ℕ)) hkodd
  · have hfactor : (2^(159-1)-1).gcd (159-1).fib *
      (2^(159-1)-1).gcd (159+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*159) hlarge

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_160 {k p : ℕ} (hlo : 160 ≤ k) (hhi : k ≤ 191)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (160:ℕ)) hkodd
  · have hfactor : (2^(161-1)-1).gcd (161-1).fib *
      (2^(161-1)-1).gcd (161+1).fib = 3^1 * (5^1 * (11^1 * (17^1 * (41^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*161) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*161) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*161) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 17*161) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 41*161) hlarge
  · exact (by decide +kernel : ¬ Odd (162:ℕ)) hkodd
  · have hfactor : (2^(163-1)-1).gcd (163-1).fib *
      (2^(163-1)-1).gcd (163+1).fib = 3^1 * (19^1 * (163^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*163) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*163) hlarge
    · have ep : p = 163 := (Nat.prime_dvd_prime_iff_eq hp prime_163).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 163 163) hcop
  · exact (by decide +kernel : ¬ Odd (164:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (165:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (166:ℕ)) hkodd
  · have hfactor : (2^(167-1)-1).gcd (167-1).fib *
      (2^(167-1)-1).gcd (167+1).fib = 3^1 * (167^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*167) hlarge
    · have ep : p = 167 := (Nat.prime_dvd_prime_iff_eq hp prime_167).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 167 167) hcop
  · exact (by decide +kernel : ¬ Odd (168:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (169:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (170:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (171:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (172:ℕ)) hkodd
  · have hfactor : (2^(173-1)-1).gcd (173-1).fib *
      (2^(173-1)-1).gcd (173+1).fib = 3^1 * (173^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*173) hlarge
    · have ep : p = 173 := (Nat.prime_dvd_prime_iff_eq hp prime_173).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 173 173) hcop
  · exact (by decide +kernel : ¬ Odd (174:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (175:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (176:ℕ)) hkodd
  · have hfactor : (2^(177-1)-1).gcd (177-1).fib *
      (2^(177-1)-1).gcd (177+1).fib = 3^1 * (89^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*177) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^58 ≡ 1 [MOD 177] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((89*177-1)%58) ≡ 1 [MOD 177] := by decide +kernel
      exact hfail ((pow_index_mod (n := 89*177-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (178:ℕ)) hkodd
  · have hfactor : (2^(179-1)-1).gcd (179-1).fib *
      (2^(179-1)-1).gcd (179+1).fib = 3^1 * (179^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*179) hlarge
    · have ep : p = 179 := (Nat.prime_dvd_prime_iff_eq hp prime_179).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 179 179) hcop
  · exact (by decide +kernel : ¬ Odd (180:ℕ)) hkodd
  · have hfactor : (2^(181-1)-1).gcd (181-1).fib *
      (2^(181-1)-1).gcd (181+1).fib = 3^3 * (5^1 * (11^1 * (13^1 * (19^1 * (31^1 * (41^1 * (61^1 * (181^1)))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*181) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*181) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*181) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*181) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*181) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 31*181) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 41*181) hlarge
    · have ep : p = 61 := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (61*181 ≡ 2 [MOD 5] ∨ 61*181 ≡ 3 [MOD 5])) hmod
    · have ep : p = 181 := (Nat.prime_dvd_prime_iff_eq hp prime_181).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 181 181) hcop
  · exact (by decide +kernel : ¬ Odd (182:ℕ)) hkodd
  · have hfactor : (2^(183-1)-1).gcd (183-1).fib *
      (2^(183-1)-1).gcd (183+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*183) hlarge
  · exact (by decide +kernel : ¬ Odd (184:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (185:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (186:ℕ)) hkodd
  · have hfactor : (2^(187-1)-1).gcd (187-1).fib *
      (2^(187-1)-1).gcd (187+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*187) hlarge
  · exact (by decide +kernel : ¬ Odd (188:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (189:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (190:ℕ)) hkodd
  · have hfactor : (2^(191-1)-1).gcd (191-1).fib *
      (2^(191-1)-1).gcd (191+1).fib = 3^1 * (11^1 * (191^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*191) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*191) hlarge
    · have ep : p = 191 := (Nat.prime_dvd_prime_iff_eq hp prime_191).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 191 191) hcop

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_192 {k p : ℕ} (hlo : 192 ≤ k) (hhi : k ≤ 223)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (192:ℕ)) hkodd
  · have hfactor : (2^(193-1)-1).gcd (193-1).fib *
      (2^(193-1)-1).gcd (193+1).fib = 3^2 * (7^1 * (193^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*193) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*193) hlarge
    · have ep : p = 193 := (Nat.prime_dvd_prime_iff_eq hp prime_193).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 193 193) hcop
  · exact (by decide +kernel : ¬ Odd (194:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (195:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (196:ℕ)) hkodd
  · have hfactor : (2^(197-1)-1).gcd (197-1).fib *
      (2^(197-1)-1).gcd (197+1).fib = 3^1 * (29^1 * (197^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*197) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 29*197) hlarge
    · have ep : p = 197 := (Nat.prime_dvd_prime_iff_eq hp prime_197).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 197 197) hcop
  · exact (by decide +kernel : ¬ Odd (198:ℕ)) hkodd
  · have hfactor : (2^(199-1)-1).gcd (199-1).fib *
      (2^(199-1)-1).gcd (199+1).fib = 3^1 * (7^1 * (19^1 * (89^1 * (199^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*199) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*199) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*199) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (89*199 ≡ 2 [MOD 5] ∨ 89*199 ≡ 3 [MOD 5])) hmod
    · have ep : p = 199 := (Nat.prime_dvd_prime_iff_eq hp prime_199).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 199 199) hcop
  · exact (by decide +kernel : ¬ Odd (200:ℕ)) hkodd
  · have hfactor : (2^(201-1)-1).gcd (201-1).fib *
      (2^(201-1)-1).gcd (201+1).fib = 3^1 * (5^2 * (11^1 * (41^1 * (101^1 * (401^1))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*201) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*201) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*201) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 41*201) hlarge
    · have ep : p = 101 := (Nat.prime_dvd_prime_iff_eq hp prime_101).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (101*201 ≡ 2 [MOD 5] ∨ 101*201 ≡ 3 [MOD 5])) hmod
    · have ep : p = 401 := (Nat.prime_dvd_prime_iff_eq hp prime_401).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (401*201 ≡ 2 [MOD 5] ∨ 401*201 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (202:ℕ)) hkodd
  · have hfactor : (2^(203-1)-1).gcd (203-1).fib *
      (2^(203-1)-1).gcd (203+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*203) hlarge
  · exact (by decide +kernel : ¬ Odd (204:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (205:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (206:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (207:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (208:ℕ)) hkodd
  · have hfactor : (2^(209-1)-1).gcd (209-1).fib *
      (2^(209-1)-1).gcd (209+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*209) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*209) hlarge
  · exact (by decide +kernel : ¬ Odd (210:ℕ)) hkodd
  · have hfactor : (2^(211-1)-1).gcd (211-1).fib *
      (2^(211-1)-1).gcd (211+1).fib = 3^1 * (11^1 * (31^1 * (71^1 * (211^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*211) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*211) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 31*211) hlarge
    · have ep : p = 71 := (Nat.prime_dvd_prime_iff_eq hp prime_71).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (71*211 ≡ 2 [MOD 5] ∨ 71*211 ≡ 3 [MOD 5])) hmod
    · have ep : p = 211 := (Nat.prime_dvd_prime_iff_eq hp prime_211).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 211 211) hcop
  · exact (by decide +kernel : ¬ Odd (212:ℕ)) hkodd
  · have hfactor : (2^(213-1)-1).gcd (213-1).fib *
      (2^(213-1)-1).gcd (213+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*213) hlarge
  · exact (by decide +kernel : ¬ Odd (214:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (215:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (216:ℕ)) hkodd
  · have hfactor : (2^(217-1)-1).gcd (217-1).fib *
      (2^(217-1)-1).gcd (217+1).fib = 3^4 * (7^1 * (17^1 * (19^1 * (109^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*217) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*217) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 17*217) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*217) hlarge
    · have ep : p = 109 := (Nat.prime_dvd_prime_iff_eq hp prime_109).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^15 ≡ 1 [MOD 217] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((109*217-1)%15) ≡ 1 [MOD 217] := by decide +kernel
      exact hfail ((pow_index_mod (n := 109*217-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (218:ℕ)) hkodd
  · have hfactor : (2^(219-1)-1).gcd (219-1).fib *
      (2^(219-1)-1).gcd (219+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*219) hlarge
  · exact (by decide +kernel : ¬ Odd (220:ℕ)) hkodd
  · have hfactor : (2^(221-1)-1).gcd (221-1).fib *
      (2^(221-1)-1).gcd (221+1).fib = 3^1 * (5^1 * (11^2 * (41^1 * (89^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*221) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*221) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*221) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 41*221) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (89*221 ≡ 2 [MOD 5] ∨ 89*221 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (222:ℕ)) hkodd
  · have hfactor : (2^(223-1)-1).gcd (223-1).fib *
      (2^(223-1)-1).gcd (223+1).fib = 3^1 * (7^1 * (223^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*223) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*223) hlarge
    · have ep : p = 223 := (Nat.prime_dvd_prime_iff_eq hp prime_223).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 223 223) hcop

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_224 {k p : ℕ} (hlo : 224 ≤ k) (hhi : k ≤ 255)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (224:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (225:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (226:ℕ)) hkodd
  · have hfactor : (2^(227-1)-1).gcd (227-1).fib *
      (2^(227-1)-1).gcd (227+1).fib = 3^1 * (227^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*227) hlarge
    · have ep : p = 227 := (Nat.prime_dvd_prime_iff_eq hp prime_227).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 227 227) hcop
  · exact (by decide +kernel : ¬ Odd (228:ℕ)) hkodd
  · have hfactor : (2^(229-1)-1).gcd (229-1).fib *
      (2^(229-1)-1).gcd (229+1).fib = 3^2 * (5^1 * (229^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*229) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*229) hlarge
    · have ep : p = 229 := (Nat.prime_dvd_prime_iff_eq hp prime_229).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 229 229) hcop
  · exact (by decide +kernel : ¬ Odd (230:ℕ)) hkodd
  · have hfactor : (2^(231-1)-1).gcd (231-1).fib *
      (2^(231-1)-1).gcd (231+1).fib = 3^1 * (11^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*231) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*231) hlarge
  · exact (by decide +kernel : ¬ Odd (232:ℕ)) hkodd
  · have hfactor : (2^(233-1)-1).gcd (233-1).fib *
      (2^(233-1)-1).gcd (233+1).fib = 3^1 * (17^1 * (59^1 * (233^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*233) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 17*233) hlarge
    · have ep : p = 59 := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (52:ℕ).fib ≡ 0 [MOD 233] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (52+1:ℕ).fib ≡ 1 [MOD 233] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((59*233+1)%52).fib ≡ 0 [MOD 233] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (59*233+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
    · have ep : p = 233 := (Nat.prime_dvd_prime_iff_eq hp prime_233).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 233 233) hcop
  · exact (by decide +kernel : ¬ Odd (234:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (235:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (236:ℕ)) hkodd
  · have hfactor : (2^(237-1)-1).gcd (237-1).fib *
      (2^(237-1)-1).gcd (237+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*237) hlarge
  · exact (by decide +kernel : ¬ Odd (238:ℕ)) hkodd
  · have hfactor : (2^(239-1)-1).gcd (239-1).fib *
      (2^(239-1)-1).gcd (239+1).fib = 3^1 * (239^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*239) hlarge
    · have ep : p = 239 := (Nat.prime_dvd_prime_iff_eq hp prime_239).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 239 239) hcop
  · exact (by decide +kernel : ¬ Odd (240:ℕ)) hkodd
  · have hfactor : (2^(241-1)-1).gcd (241-1).fib *
      (2^(241-1)-1).gcd (241+1).fib = 3^2 * (5^1 * (7^1 * (11^1 * (31^1 * (41^1 * (61^1 * (241^1))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*241) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*241) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*241) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*241) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 31*241) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 41*241) hlarge
    · have ep : p = 61 := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (61*241 ≡ 2 [MOD 5] ∨ 61*241 ≡ 3 [MOD 5])) hmod
    · have ep : p = 241 := (Nat.prime_dvd_prime_iff_eq hp prime_241).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 241 241) hcop
  · exact (by decide +kernel : ¬ Odd (242:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (243:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (244:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (245:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (246:ℕ)) hkodd
  · have hfactor : (2^(247-1)-1).gcd (247-1).fib *
      (2^(247-1)-1).gcd (247+1).fib = 3^1 * (7^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*247) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*247) hlarge
  · exact (by decide +kernel : ¬ Odd (248:ℕ)) hkodd
  · have hfactor : (2^(249-1)-1).gcd (249-1).fib *
      (2^(249-1)-1).gcd (249+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*249) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*249) hlarge
  · exact (by decide +kernel : ¬ Odd (250:ℕ)) hkodd
  · have hfactor : (2^(251-1)-1).gcd (251-1).fib *
      (2^(251-1)-1).gcd (251+1).fib = 3^1 * (11^1 * (251^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*251) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*251) hlarge
    · have ep : p = 251 := (Nat.prime_dvd_prime_iff_eq hp prime_251).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 251 251) hcop
  · exact (by decide +kernel : ¬ Odd (252:ℕ)) hkodd
  · have hfactor : (2^(253-1)-1).gcd (253-1).fib *
      (2^(253-1)-1).gcd (253+1).fib = 3^3 * (13^1 * (19^1 * (29^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*253) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*253) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*253) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 29*253) hlarge
  · exact (by decide +kernel : ¬ Odd (254:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (255:ℕ)%5=0)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_256 {k p : ℕ} (hlo : 256 ≤ k) (hhi : k ≤ 287)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (256:ℕ)) hkodd
  · have hfactor : (2^(257-1)-1).gcd (257-1).fib *
      (2^(257-1)-1).gcd (257+1).fib = 3^1 * (257^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*257) hlarge
    · have ep : p = 257 := (Nat.prime_dvd_prime_iff_eq hp prime_257).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 257 257) hcop
  · exact (by decide +kernel : ¬ Odd (258:ℕ)) hkodd
  · have hfactor : (2^(259-1)-1).gcd (259-1).fib *
      (2^(259-1)-1).gcd (259+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*259) hlarge
  · exact (by decide +kernel : ¬ Odd (260:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (261:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (262:ℕ)) hkodd
  · have hfactor : (2^(263-1)-1).gcd (263-1).fib *
      (2^(263-1)-1).gcd (263+1).fib = 3^1 * (263^1 * (1049^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*263) hlarge
    · have ep : p = 263 := (Nat.prime_dvd_prime_iff_eq hp prime_263).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 263 263) hcop
    · have ep : p = 1049 := (Nat.prime_dvd_prime_iff_eq hp prime_1049).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (176:ℕ).fib ≡ 0 [MOD 263] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (176+1:ℕ).fib ≡ 1 [MOD 263] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((1049*263+1)%176).fib ≡ 0 [MOD 263] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (1049*263+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
  · exact (by decide +kernel : ¬ Odd (264:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (265:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (266:ℕ)) hkodd
  · have hfactor : (2^(267-1)-1).gcd (267-1).fib *
      (2^(267-1)-1).gcd (267+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*267) hlarge
  · exact (by decide +kernel : ¬ Odd (268:ℕ)) hkodd
  · have hfactor : (2^(269-1)-1).gcd (269-1).fib *
      (2^(269-1)-1).gcd (269+1).fib = 3^1 * (5^1 * (269^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*269) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*269) hlarge
    · have ep : p = 269 := (Nat.prime_dvd_prime_iff_eq hp prime_269).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 269 269) hcop
  · exact (by decide +kernel : ¬ Odd (270:ℕ)) hkodd
  · have hfactor : (2^(271-1)-1).gcd (271-1).fib *
      (2^(271-1)-1).gcd (271+1).fib = 3^1 * (7^1 * (11^1 * (19^1 * (31^1 * (271^1 * (811^1)))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*271) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*271) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*271) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*271) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 31*271) hlarge
    · have ep : p = 271 := (Nat.prime_dvd_prime_iff_eq hp prime_271).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 271 271) hcop
    · have ep : p = 811 := (Nat.prime_dvd_prime_iff_eq hp prime_811).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (811*271 ≡ 2 [MOD 5] ∨ 811*271 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (272:ℕ)) hkodd
  · have hfactor : (2^(273-1)-1).gcd (273-1).fib *
      (2^(273-1)-1).gcd (273+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*273) hlarge
  · exact (by decide +kernel : ¬ Odd (274:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (275:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (276:ℕ)) hkodd
  · have hfactor : (2^(277-1)-1).gcd (277-1).fib *
      (2^(277-1)-1).gcd (277+1).fib = 3^2 * (139^1 * (277^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*277) hlarge
    · have ep : p = 139 := (Nat.prime_dvd_prime_iff_eq hp prime_139).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^92 ≡ 1 [MOD 277] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((139*277-1)%92) ≡ 1 [MOD 277] := by decide +kernel
      exact hfail ((pow_index_mod (n := 139*277-1) hpow).symm.trans hfermat)
    · have ep : p = 277 := (Nat.prime_dvd_prime_iff_eq hp prime_277).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 277 277) hcop
  · exact (by decide +kernel : ¬ Odd (278:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (279:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (280:ℕ)) hkodd
  · have hfactor : (2^(281-1)-1).gcd (281-1).fib *
      (2^(281-1)-1).gcd (281+1).fib = 3^1 * (5^1 * (11^1 * (29^1 * (41^1 * (71^1 * (281^1)))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*281) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*281) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*281) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 29*281) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*281 ≡ 2 [MOD 5] ∨ 41*281 ≡ 3 [MOD 5])) hmod
    · have ep : p = 71 := (Nat.prime_dvd_prime_iff_eq hp prime_71).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (71*281 ≡ 2 [MOD 5] ∨ 71*281 ≡ 3 [MOD 5])) hmod
    · have ep : p = 281 := (Nat.prime_dvd_prime_iff_eq hp prime_281).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 281 281) hcop
  · exact (by decide +kernel : ¬ Odd (282:ℕ)) hkodd
  · have hfactor : (2^(283-1)-1).gcd (283-1).fib *
      (2^(283-1)-1).gcd (283+1).fib = 3^1 * (283^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*283) hlarge
    · have ep : p = 283 := (Nat.prime_dvd_prime_iff_eq hp prime_283).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 283 283) hcop
  · exact (by decide +kernel : ¬ Odd (284:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (285:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (286:ℕ)) hkodd
  · have hfactor : (2^(287-1)-1).gcd (287-1).fib *
      (2^(287-1)-1).gcd (287+1).fib = 3^1 * (23^1 * (89^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*287) hlarge
    · have ep : p = 23 := (Nat.prime_dvd_prime_iff_eq hp prime_23).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 23*287) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^60 ≡ 1 [MOD 287] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((89*287-1)%60) ≡ 1 [MOD 287] := by decide +kernel
      exact hfail ((pow_index_mod (n := 89*287-1) hpow).symm.trans hfermat)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_288 {k p : ℕ} (hlo : 288 ≤ k) (hhi : k ≤ 319)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (288:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (289:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (290:ℕ)) hkodd
  · have hfactor : (2^(291-1)-1).gcd (291-1).fib *
      (2^(291-1)-1).gcd (291+1).fib = 3^1 * (11^1 * (59^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*291) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*291) hlarge
    · have ep : p = 59 := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (59*291 ≡ 2 [MOD 5] ∨ 59*291 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (292:ℕ)) hkodd
  · have hfactor : (2^(293-1)-1).gcd (293-1).fib *
      (2^(293-1)-1).gcd (293+1).fib = 3^1 * (293^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*293) hlarge
    · have ep : p = 293 := (Nat.prime_dvd_prime_iff_eq hp prime_293).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 293 293) hcop
  · exact (by decide +kernel : ¬ Odd (294:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (295:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (296:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (297:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (298:ℕ)) hkodd
  · have hfactor : (2^(299-1)-1).gcd (299-1).fib *
      (2^(299-1)-1).gcd (299+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*299) hlarge
  · exact (by decide +kernel : ¬ Odd (300:ℕ)) hkodd
  · have hfactor : (2^(301-1)-1).gcd (301-1).fib *
      (2^(301-1)-1).gcd (301+1).fib = 3^2 * (5^2 * (11^1 * (31^1 * (41^1 * (61^1 * (101^1 * (151^1 * (601^1)))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*301) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*301) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*301) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 31*301) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*301 ≡ 2 [MOD 5] ∨ 41*301 ≡ 3 [MOD 5])) hmod
    · have ep : p = 61 := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (61*301 ≡ 2 [MOD 5] ∨ 61*301 ≡ 3 [MOD 5])) hmod
    · have ep : p = 101 := (Nat.prime_dvd_prime_iff_eq hp prime_101).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (101*301 ≡ 2 [MOD 5] ∨ 101*301 ≡ 3 [MOD 5])) hmod
    · have ep : p = 151 := (Nat.prime_dvd_prime_iff_eq hp prime_151).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (151*301 ≡ 2 [MOD 5] ∨ 151*301 ≡ 3 [MOD 5])) hmod
    · have ep : p = 601 := (Nat.prime_dvd_prime_iff_eq hp prime_601).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (601*301 ≡ 2 [MOD 5] ∨ 601*301 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (302:ℕ)) hkodd
  · have hfactor : (2^(303-1)-1).gcd (303-1).fib *
      (2^(303-1)-1).gcd (303+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*303) hlarge
  · exact (by decide +kernel : ¬ Odd (304:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (305:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (306:ℕ)) hkodd
  · have hfactor : (2^(307-1)-1).gcd (307-1).fib *
      (2^(307-1)-1).gcd (307+1).fib = 3^1 * (19^1 * (307^1 * (919^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*307) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*307) hlarge
    · have ep : p = 307 := (Nat.prime_dvd_prime_iff_eq hp prime_307).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 307 307) hcop
    · have ep : p = 919 := (Nat.prime_dvd_prime_iff_eq hp prime_919).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (88:ℕ).fib ≡ 0 [MOD 307] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (88+1:ℕ).fib ≡ 1 [MOD 307] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((919*307+1)%88).fib ≡ 0 [MOD 307] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (919*307+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
  · exact (by decide +kernel : ¬ Odd (308:ℕ)) hkodd
  · have hfactor : (2^(309-1)-1).gcd (309-1).fib *
      (2^(309-1)-1).gcd (309+1).fib = 3^1 * (5^1 * (29^1 * (43^1 * (89^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*309) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*309) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 29*309) hlarge
    · have ep : p = 43 := (Nat.prime_dvd_prime_iff_eq hp prime_43).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^102 ≡ 1 [MOD 309] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((43*309-1)%102) ≡ 1 [MOD 309] := by decide +kernel
      exact hfail ((pow_index_mod (n := 43*309-1) hpow).symm.trans hfermat)
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (89*309 ≡ 2 [MOD 5] ∨ 89*309 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (310:ℕ)) hkodd
  · have hfactor : (2^(311-1)-1).gcd (311-1).fib *
      (2^(311-1)-1).gcd (311+1).fib = 3^1 * (11^1 * (311^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*311) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*311) hlarge
    · have ep : p = 311 := (Nat.prime_dvd_prime_iff_eq hp prime_311).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 311 311) hcop
  · exact (by decide +kernel : ¬ Odd (312:ℕ)) hkodd
  · have hfactor : (2^(313-1)-1).gcd (313-1).fib *
      (2^(313-1)-1).gcd (313+1).fib = 3^2 * (7^1 * (79^1 * (313^1 * (1249^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*313) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*313) hlarge
    · have ep : p = 79 := (Nat.prime_dvd_prime_iff_eq hp prime_79).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^156 ≡ 1 [MOD 313] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((79*313-1)%156) ≡ 1 [MOD 313] := by decide +kernel
      exact hfail ((pow_index_mod (n := 79*313-1) hpow).symm.trans hfermat)
    · have ep : p = 313 := (Nat.prime_dvd_prime_iff_eq hp prime_313).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 313 313) hcop
    · have ep : p = 1249 := (Nat.prime_dvd_prime_iff_eq hp prime_1249).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (628:ℕ).fib ≡ 0 [MOD 313] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (628+1:ℕ).fib ≡ 1 [MOD 313] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((1249*313+1)%628).fib ≡ 0 [MOD 313] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (1249*313+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
  · exact (by decide +kernel : ¬ Odd (314:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (315:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (316:ℕ)) hkodd
  · have hfactor : (2^(317-1)-1).gcd (317-1).fib *
      (2^(317-1)-1).gcd (317+1).fib = 3^1 * (317^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*317) hlarge
    · have ep : p = 317 := (Nat.prime_dvd_prime_iff_eq hp prime_317).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 317 317) hcop
  · exact (by decide +kernel : ¬ Odd (318:ℕ)) hkodd
  · have hfactor : (2^(319-1)-1).gcd (319-1).fib *
      (2^(319-1)-1).gcd (319+1).fib = 3^1 * (7^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*319) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*319) hlarge

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_320 {k p : ℕ} (hlo : 320 ≤ k) (hhi : k ≤ 351)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (320:ℕ)) hkodd
  · have hfactor : (2^(321-1)-1).gcd (321-1).fib *
      (2^(321-1)-1).gcd (321+1).fib = 3^1 * (5^1 * (11^1 * (41^1 * (641^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*321) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*321) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*321) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*321 ≡ 2 [MOD 5] ∨ 41*321 ≡ 3 [MOD 5])) hmod
    · have ep : p = 641 := (Nat.prime_dvd_prime_iff_eq hp prime_641).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (641*321 ≡ 2 [MOD 5] ∨ 641*321 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (322:ℕ)) hkodd
  · have hfactor : (2^(323-1)-1).gcd (323-1).fib *
      (2^(323-1)-1).gcd (323+1).fib = 3^1 * (1289^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*323) hlarge
    · have ep : p = 1289 := (Nat.prime_dvd_prime_iff_eq hp prime_1289).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^72 ≡ 1 [MOD 323] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((1289*323-1)%72) ≡ 1 [MOD 323] := by decide +kernel
      exact hfail ((pow_index_mod (n := 1289*323-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (324:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (325:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (326:ℕ)) hkodd
  · have hfactor : (2^(327-1)-1).gcd (327-1).fib *
      (2^(327-1)-1).gcd (327+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*327) hlarge
  · exact (by decide +kernel : ¬ Odd (328:ℕ)) hkodd
  · have hfactor : (2^(329-1)-1).gcd (329-1).fib *
      (2^(329-1)-1).gcd (329+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*329) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*329) hlarge
  · exact (by decide +kernel : ¬ Odd (330:ℕ)) hkodd
  · have hfactor : (2^(331-1)-1).gcd (331-1).fib *
      (2^(331-1)-1).gcd (331+1).fib = 3^1 * (11^2 * (31^1 * (89^1 * (331^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*331) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*331) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*331 ≡ 2 [MOD 5] ∨ 31*331 ≡ 3 [MOD 5])) hmod
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (89*331 ≡ 2 [MOD 5] ∨ 89*331 ≡ 3 [MOD 5])) hmod
    · have ep : p = 331 := (Nat.prime_dvd_prime_iff_eq hp prime_331).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 331 331) hcop
  · exact (by decide +kernel : ¬ Odd (332:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (333:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (334:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (335:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (336:ℕ)) hkodd
  · have hfactor : (2^(337-1)-1).gcd (337-1).fib *
      (2^(337-1)-1).gcd (337+1).fib = 3^2 * (7^2 * (13^1 * (29^1 * (337^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*337) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*337) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*337) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 29*337) hlarge
    · have ep : p = 337 := (Nat.prime_dvd_prime_iff_eq hp prime_337).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 337 337) hcop
  · exact (by decide +kernel : ¬ Odd (338:ℕ)) hkodd
  · have hfactor : (2^(339-1)-1).gcd (339-1).fib *
      (2^(339-1)-1).gcd (339+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*339) hlarge
  · exact (by decide +kernel : ¬ Odd (340:ℕ)) hkodd
  · have hfactor : (2^(341-1)-1).gcd (341-1).fib *
      (2^(341-1)-1).gcd (341+1).fib = 3^1 * (5^1 * (11^1 * (41^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*341) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*341) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*341) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*341 ≡ 2 [MOD 5] ∨ 41*341 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (342:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (343:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (344:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (345:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (346:ℕ)) hkodd
  · have hfactor : (2^(347-1)-1).gcd (347-1).fib *
      (2^(347-1)-1).gcd (347+1).fib = 3^1 * (347^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*347) hlarge
    · have ep : p = 347 := (Nat.prime_dvd_prime_iff_eq hp prime_347).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 347 347) hcop
  · exact (by decide +kernel : ¬ Odd (348:ℕ)) hkodd
  · have hfactor : (2^(349-1)-1).gcd (349-1).fib *
      (2^(349-1)-1).gcd (349+1).fib = 3^2 * (5^1 * (13^1 * (59^1 * (349^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*349) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*349) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*349) hlarge
    · have ep : p = 59 := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (59*349 ≡ 2 [MOD 5] ∨ 59*349 ≡ 3 [MOD 5])) hmod
    · have ep : p = 349 := (Nat.prime_dvd_prime_iff_eq hp prime_349).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 349 349) hcop
  · exact (by decide +kernel : ¬ Odd (350:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (351:ℕ)) hsq

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_352 {k p : ℕ} (hlo : 352 ≤ k) (hhi : k ≤ 383)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (352:ℕ)) hkodd
  · have hfactor : (2^(353-1)-1).gcd (353-1).fib *
      (2^(353-1)-1).gcd (353+1).fib = 3^1 * (89^1 * (353^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*353) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (236:ℕ).fib ≡ 0 [MOD 353] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (236+1:ℕ).fib ≡ 1 [MOD 353] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((89*353+1)%236).fib ≡ 0 [MOD 353] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (89*353+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
    · have ep : p = 353 := (Nat.prime_dvd_prime_iff_eq hp prime_353).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 353 353) hcop
  · exact (by decide +kernel : ¬ Odd (354:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (355:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (356:ℕ)) hkodd
  · have hfactor : (2^(357-1)-1).gcd (357-1).fib *
      (2^(357-1)-1).gcd (357+1).fib = 3^1 * (179^1 * (1069^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*357) hlarge
    · have ep : p = 179 := (Nat.prime_dvd_prime_iff_eq hp prime_179).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^24 ≡ 1 [MOD 357] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((179*357-1)%24) ≡ 1 [MOD 357] := by decide +kernel
      exact hfail ((pow_index_mod (n := 179*357-1) hpow).symm.trans hfermat)
    · have ep : p = 1069 := (Nat.prime_dvd_prime_iff_eq hp prime_1069).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^24 ≡ 1 [MOD 357] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((1069*357-1)%24) ≡ 1 [MOD 357] := by decide +kernel
      exact hfail ((pow_index_mod (n := 1069*357-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (358:ℕ)) hkodd
  · have hfactor : (2^(359-1)-1).gcd (359-1).fib *
      (2^(359-1)-1).gcd (359+1).fib = 3^1 * (359^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*359) hlarge
    · have ep : p = 359 := (Nat.prime_dvd_prime_iff_eq hp prime_359).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 359 359) hcop
  · exact (by decide +kernel : ¬ Odd (360:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (361:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (362:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (363:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (364:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (365:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (366:ℕ)) hkodd
  · have hfactor : (2^(367-1)-1).gcd (367-1).fib *
      (2^(367-1)-1).gcd (367+1).fib = 3^1 * (7^1 * (367^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*367) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*367) hlarge
    · have ep : p = 367 := (Nat.prime_dvd_prime_iff_eq hp prime_367).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 367 367) hcop
  · exact (by decide +kernel : ¬ Odd (368:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (369:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (370:ℕ)) hkodd
  · have hfactor : (2^(371-1)-1).gcd (371-1).fib *
      (2^(371-1)-1).gcd (371+1).fib = 3^1 * (11^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*371) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*371) hlarge
  · exact (by decide +kernel : ¬ Odd (372:ℕ)) hkodd
  · have hfactor : (2^(373-1)-1).gcd (373-1).fib *
      (2^(373-1)-1).gcd (373+1).fib = 3^2 * (373^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*373) hlarge
    · have ep : p = 373 := (Nat.prime_dvd_prime_iff_eq hp prime_373).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 373 373) hcop
  · exact (by decide +kernel : ¬ Odd (374:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (375:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (376:ℕ)) hkodd
  · have hfactor : (2^(377-1)-1).gcd (377-1).fib *
      (2^(377-1)-1).gcd (377+1).fib = 3^1 * (17^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*377) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 17*377) hlarge
  · exact (by decide +kernel : ¬ Odd (378:ℕ)) hkodd
  · have hfactor : (2^(379-1)-1).gcd (379-1).fib *
      (2^(379-1)-1).gcd (379+1).fib = 3^1 * (19^1 * (379^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*379) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*379) hlarge
    · have ep : p = 379 := (Nat.prime_dvd_prime_iff_eq hp prime_379).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 379 379) hcop
  · exact (by decide +kernel : ¬ Odd (380:ℕ)) hkodd
  · have hfactor : (2^(381-1)-1).gcd (381-1).fib *
      (2^(381-1)-1).gcd (381+1).fib = 3^1 * (5^1 * (11^1 * (41^1 * (191^1 * (761^1 * (2281^1)))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*381) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*381) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*381) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*381 ≡ 2 [MOD 5] ∨ 41*381 ≡ 3 [MOD 5])) hmod
    · have ep : p = 191 := (Nat.prime_dvd_prime_iff_eq hp prime_191).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (191*381 ≡ 2 [MOD 5] ∨ 191*381 ≡ 3 [MOD 5])) hmod
    · have ep : p = 761 := (Nat.prime_dvd_prime_iff_eq hp prime_761).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (761*381 ≡ 2 [MOD 5] ∨ 761*381 ≡ 3 [MOD 5])) hmod
    · have ep : p = 2281 := (Nat.prime_dvd_prime_iff_eq hp prime_2281).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (2281*381 ≡ 2 [MOD 5] ∨ 2281*381 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (382:ℕ)) hkodd
  · have hfactor : (2^(383-1)-1).gcd (383-1).fib *
      (2^(383-1)-1).gcd (383+1).fib = 3^1 * (383^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*383) hlarge
    · have ep : p = 383 := (Nat.prime_dvd_prime_iff_eq hp prime_383).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 383 383) hcop

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_384 {k p : ℕ} (hlo : 384 ≤ k) (hhi : k ≤ 415)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (384:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (385:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (386:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (387:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (388:ℕ)) hkodd
  · have hfactor : (2^(389-1)-1).gcd (389-1).fib *
      (2^(389-1)-1).gcd (389+1).fib = 3^1 * (5^1 * (389^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*389) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*389) hlarge
    · have ep : p = 389 := (Nat.prime_dvd_prime_iff_eq hp prime_389).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 389 389) hcop
  · exact (by decide +kernel : ¬ Odd (390:ℕ)) hkodd
  · have hfactor : (2^(391-1)-1).gcd (391-1).fib *
      (2^(391-1)-1).gcd (391+1).fib = 3^1 * (7^1 * (11^1 * (31^1 * (79^1 * (131^1 * (2731^1)))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*391) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*391) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*391) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*391 ≡ 2 [MOD 5] ∨ 31*391 ≡ 3 [MOD 5])) hmod
    · have ep : p = 79 := (Nat.prime_dvd_prime_iff_eq hp prime_79).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (79*391 ≡ 2 [MOD 5] ∨ 79*391 ≡ 3 [MOD 5])) hmod
    · have ep : p = 131 := (Nat.prime_dvd_prime_iff_eq hp prime_131).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (131*391 ≡ 2 [MOD 5] ∨ 131*391 ≡ 3 [MOD 5])) hmod
    · have ep : p = 2731 := (Nat.prime_dvd_prime_iff_eq hp prime_2731).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (2731*391 ≡ 2 [MOD 5] ∨ 2731*391 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (392:ℕ)) hkodd
  · have hfactor : (2^(393-1)-1).gcd (393-1).fib *
      (2^(393-1)-1).gcd (393+1).fib = 3^1 * (29^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*393) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^130 ≡ 1 [MOD 393] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((29*393-1)%130) ≡ 1 [MOD 393] := by decide +kernel
      exact hfail ((pow_index_mod (n := 29*393-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (394:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (395:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (396:ℕ)) hkodd
  · have hfactor : (2^(397-1)-1).gcd (397-1).fib *
      (2^(397-1)-1).gcd (397+1).fib = 3^3 * (19^1 * (89^1 * (199^1 * (397^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*397) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*397) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (796:ℕ).fib ≡ 0 [MOD 397] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (796+1:ℕ).fib ≡ 1 [MOD 397] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((89*397+1)%796).fib ≡ 0 [MOD 397] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (89*397+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
    · have ep : p = 199 := (Nat.prime_dvd_prime_iff_eq hp prime_199).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^44 ≡ 1 [MOD 397] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((199*397-1)%44) ≡ 1 [MOD 397] := by decide +kernel
      exact hfail ((pow_index_mod (n := 199*397-1) hpow).symm.trans hfermat)
    · have ep : p = 397 := (Nat.prime_dvd_prime_iff_eq hp prime_397).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 397 397) hcop
  · exact (by decide +kernel : ¬ Odd (398:ℕ)) hkodd
  · have hfactor : (2^(399-1)-1).gcd (399-1).fib *
      (2^(399-1)-1).gcd (399+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*399) hlarge
  · exact (by decide +kernel : ¬ Odd (400:ℕ)) hkodd
  · have hfactor : (2^(401-1)-1).gcd (401-1).fib *
      (2^(401-1)-1).gcd (401+1).fib = 3^1 * (5^2 * (11^1 * (41^1 * (101^1 * (401^1 * (1601^1)))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*401) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*401) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*401) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*401 ≡ 2 [MOD 5] ∨ 41*401 ≡ 3 [MOD 5])) hmod
    · have ep : p = 101 := (Nat.prime_dvd_prime_iff_eq hp prime_101).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (101*401 ≡ 2 [MOD 5] ∨ 101*401 ≡ 3 [MOD 5])) hmod
    · have ep : p = 401 := (Nat.prime_dvd_prime_iff_eq hp prime_401).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 401 401) hcop
    · have ep : p = 1601 := (Nat.prime_dvd_prime_iff_eq hp prime_1601).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (1601*401 ≡ 2 [MOD 5] ∨ 1601*401 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (402:ℕ)) hkodd
  · have hfactor : (2^(403-1)-1).gcd (403-1).fib *
      (2^(403-1)-1).gcd (403+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*403) hlarge
  · exact (by decide +kernel : ¬ Odd (404:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (405:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (406:ℕ)) hkodd
  · have hfactor : (2^(407-1)-1).gcd (407-1).fib *
      (2^(407-1)-1).gcd (407+1).fib = 3^1 * (59^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*407) hlarge
    · have ep : p = 59 := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^180 ≡ 1 [MOD 407] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((59*407-1)%180) ≡ 1 [MOD 407] := by decide +kernel
      exact hfail ((pow_index_mod (n := 59*407-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (408:ℕ)) hkodd
  · have hfactor : (2^(409-1)-1).gcd (409-1).fib *
      (2^(409-1)-1).gcd (409+1).fib = 3^2 * (5^1 * (7^1 * (409^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*409) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*409) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*409) hlarge
    · have ep : p = 409 := (Nat.prime_dvd_prime_iff_eq hp prime_409).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 409 409) hcop
  · exact (by decide +kernel : ¬ Odd (410:ℕ)) hkodd
  · have hfactor : (2^(411-1)-1).gcd (411-1).fib *
      (2^(411-1)-1).gcd (411+1).fib = 3^1 * (11^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*411) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*411) hlarge
  · exact (by decide +kernel : ¬ Odd (412:ℕ)) hkodd
  · have hfactor : (2^(413-1)-1).gcd (413-1).fib *
      (2^(413-1)-1).gcd (413+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*413) hlarge
  · exact (by decide +kernel : ¬ Odd (414:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (415:ℕ)%5=0)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_416 {k p : ℕ} (hlo : 416 ≤ k) (hhi : k ≤ 447)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (416:ℕ)) hkodd
  · have hfactor : (2^(417-1)-1).gcd (417-1).fib *
      (2^(417-1)-1).gcd (417+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*417) hlarge
  · exact (by decide +kernel : ¬ Odd (418:ℕ)) hkodd
  · have hfactor : (2^(419-1)-1).gcd (419-1).fib *
      (2^(419-1)-1).gcd (419+1).fib = 3^1 * (89^1 * (419^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*419) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (89*419 ≡ 2 [MOD 5] ∨ 89*419 ≡ 3 [MOD 5])) hmod
    · have ep : p = 419 := (Nat.prime_dvd_prime_iff_eq hp prime_419).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 419 419) hcop
  · exact (by decide +kernel : ¬ Odd (420:ℕ)) hkodd
  · have hfactor : (2^(421-1)-1).gcd (421-1).fib *
      (2^(421-1)-1).gcd (421+1).fib = 3^2 * (5^1 * (11^1 * (13^1 * (29^1 * (31^1 * (41^1 * (61^1 * (71^1 * (211^1 * (281^1 * (421^1))))))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*421) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*421) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*421) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*421) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (29*421 ≡ 2 [MOD 5] ∨ 29*421 ≡ 3 [MOD 5])) hmod
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*421 ≡ 2 [MOD 5] ∨ 31*421 ≡ 3 [MOD 5])) hmod
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*421 ≡ 2 [MOD 5] ∨ 41*421 ≡ 3 [MOD 5])) hmod
    · have ep : p = 61 := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (61*421 ≡ 2 [MOD 5] ∨ 61*421 ≡ 3 [MOD 5])) hmod
    · have ep : p = 71 := (Nat.prime_dvd_prime_iff_eq hp prime_71).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (71*421 ≡ 2 [MOD 5] ∨ 71*421 ≡ 3 [MOD 5])) hmod
    · have ep : p = 211 := (Nat.prime_dvd_prime_iff_eq hp prime_211).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (211*421 ≡ 2 [MOD 5] ∨ 211*421 ≡ 3 [MOD 5])) hmod
    · have ep : p = 281 := (Nat.prime_dvd_prime_iff_eq hp prime_281).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (281*421 ≡ 2 [MOD 5] ∨ 281*421 ≡ 3 [MOD 5])) hmod
    · have ep : p = 421 := (Nat.prime_dvd_prime_iff_eq hp prime_421).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 421 421) hcop
  · exact (by decide +kernel : ¬ Odd (422:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (423:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (424:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (425:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (426:ℕ)) hkodd
  · have hfactor : (2^(427-1)-1).gcd (427-1).fib *
      (2^(427-1)-1).gcd (427+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*427) hlarge
  · exact (by decide +kernel : ¬ Odd (428:ℕ)) hkodd
  · have hfactor : (2^(429-1)-1).gcd (429-1).fib *
      (2^(429-1)-1).gcd (429+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*429) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*429) hlarge
  · exact (by decide +kernel : ¬ Odd (430:ℕ)) hkodd
  · have hfactor : (2^(431-1)-1).gcd (431-1).fib *
      (2^(431-1)-1).gcd (431+1).fib = 3^1 * (11^1 * (431^1 * (1721^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*431) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*431) hlarge
    · have ep : p = 431 := (Nat.prime_dvd_prime_iff_eq hp prime_431).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 431 431) hcop
    · have ep : p = 1721 := (Nat.prime_dvd_prime_iff_eq hp prime_1721).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (1721*431 ≡ 2 [MOD 5] ∨ 1721*431 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (432:ℕ)) hkodd
  · have hfactor : (2^(433-1)-1).gcd (433-1).fib *
      (2^(433-1)-1).gcd (433+1).fib = 3^4 * (7^1 * (13^1 * (17^1 * (19^1 * (109^1 * (433^1)))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*433) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*433) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*433) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 17*433) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*433) hlarge
    · have ep : p = 109 := (Nat.prime_dvd_prime_iff_eq hp prime_109).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^72 ≡ 1 [MOD 433] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((109*433-1)%72) ≡ 1 [MOD 433] := by decide +kernel
      exact hfail ((pow_index_mod (n := 109*433-1) hpow).symm.trans hfermat)
    · have ep : p = 433 := (Nat.prime_dvd_prime_iff_eq hp prime_433).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 433 433) hcop
  · exact (by decide +kernel : ¬ Odd (434:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (435:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (436:ℕ)) hkodd
  · have hfactor : (2^(437-1)-1).gcd (437-1).fib *
      (2^(437-1)-1).gcd (437+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*437) hlarge
  · exact (by decide +kernel : ¬ Odd (438:ℕ)) hkodd
  · have hfactor : (2^(439-1)-1).gcd (439-1).fib *
      (2^(439-1)-1).gcd (439+1).fib = 3^1 * (7^1 * (439^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*439) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*439) hlarge
    · have ep : p = 439 := (Nat.prime_dvd_prime_iff_eq hp prime_439).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 439 439) hcop
  · exact (by decide +kernel : ¬ Odd (440:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (441:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (442:ℕ)) hkodd
  · have hfactor : (2^(443-1)-1).gcd (443-1).fib *
      (2^(443-1)-1).gcd (443+1).fib = 3^1 * (443^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*443) hlarge
    · have ep : p = 443 := (Nat.prime_dvd_prime_iff_eq hp prime_443).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 443 443) hcop
  · exact (by decide +kernel : ¬ Odd (444:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (445:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (446:ℕ)) hkodd
  · have hfactor : (2^(447-1)-1).gcd (447-1).fib *
      (2^(447-1)-1).gcd (447+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*447) hlarge

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_448 {k p : ℕ} (hlo : 448 ≤ k) (hhi : k ≤ 479)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (448:ℕ)) hkodd
  · have hfactor : (2^(449-1)-1).gcd (449-1).fib *
      (2^(449-1)-1).gcd (449+1).fib = 3^1 * (5^1 * (17^1 * (29^1 * (449^1 * (2689^1))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*449) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*449) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 17*449) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (29*449 ≡ 2 [MOD 5] ∨ 29*449 ≡ 3 [MOD 5])) hmod
    · have ep : p = 449 := (Nat.prime_dvd_prime_iff_eq hp prime_449).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 449 449) hcop
    · have ep : p = 2689 := (Nat.prime_dvd_prime_iff_eq hp prime_2689).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (2689*449 ≡ 2 [MOD 5] ∨ 2689*449 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (450:ℕ)) hkodd
  · have hfactor : (2^(451-1)-1).gcd (451-1).fib *
      (2^(451-1)-1).gcd (451+1).fib = 3^1 * (11^1 * (19^1 * (31^1 * (151^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*451) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*451) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*451) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*451 ≡ 2 [MOD 5] ∨ 31*451 ≡ 3 [MOD 5])) hmod
    · have ep : p = 151 := (Nat.prime_dvd_prime_iff_eq hp prime_151).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (151*451 ≡ 2 [MOD 5] ∨ 151*451 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (452:ℕ)) hkodd
  · have hfactor : (2^(453-1)-1).gcd (453-1).fib *
      (2^(453-1)-1).gcd (453+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*453) hlarge
  · exact (by decide +kernel : ¬ Odd (454:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (455:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (456:ℕ)) hkodd
  · have hfactor : (2^(457-1)-1).gcd (457-1).fib *
      (2^(457-1)-1).gcd (457+1).fib = 3^2 * (7^1 * (229^1 * (457^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*457) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*457) hlarge
    · have ep : p = 229 := (Nat.prime_dvd_prime_iff_eq hp prime_229).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (916:ℕ).fib ≡ 0 [MOD 457] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (916+1:ℕ).fib ≡ 1 [MOD 457] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((229*457+1)%916).fib ≡ 0 [MOD 457] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (229*457+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
    · have ep : p = 457 := (Nat.prime_dvd_prime_iff_eq hp prime_457).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 457 457) hcop
  · exact (by decide +kernel : ¬ Odd (458:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (459:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (460:ℕ)) hkodd
  · have hfactor : (2^(461-1)-1).gcd (461-1).fib *
      (2^(461-1)-1).gcd (461+1).fib = 3^1 * (5^1 * (11^1 * (41^1 * (461^1 * (5981^1))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*461) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*461) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*461) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*461 ≡ 2 [MOD 5] ∨ 41*461 ≡ 3 [MOD 5])) hmod
    · have ep : p = 461 := (Nat.prime_dvd_prime_iff_eq hp prime_461).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 461 461) hcop
    · have ep : p = 5981 := (Nat.prime_dvd_prime_iff_eq hp prime_5981).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (5981*461 ≡ 2 [MOD 5] ∨ 5981*461 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (462:ℕ)) hkodd
  · have hfactor : (2^(463-1)-1).gcd (463-1).fib *
      (2^(463-1)-1).gcd (463+1).fib = 3^1 * (7^1 * (89^1 * (463^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*463) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*463) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^231 ≡ 1 [MOD 463] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((89*463-1)%231) ≡ 1 [MOD 463] := by decide +kernel
      exact hfail ((pow_index_mod (n := 89*463-1) hpow).symm.trans hfermat)
    · have ep : p = 463 := (Nat.prime_dvd_prime_iff_eq hp prime_463).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 463 463) hcop
  · exact (by decide +kernel : ¬ Odd (464:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (465:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (466:ℕ)) hkodd
  · have hfactor : (2^(467-1)-1).gcd (467-1).fib *
      (2^(467-1)-1).gcd (467+1).fib = 3^1 * (467^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*467) hlarge
    · have ep : p = 467 := (Nat.prime_dvd_prime_iff_eq hp prime_467).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 467 467) hcop
  · exact (by decide +kernel : ¬ Odd (468:ℕ)) hkodd
  · have hfactor : (2^(469-1)-1).gcd (469-1).fib *
      (2^(469-1)-1).gcd (469+1).fib = 3^3 * (5^1 * (19^1 * (79^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*469) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*469) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*469) hlarge
    · have ep : p = 79 := (Nat.prime_dvd_prime_iff_eq hp prime_79).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (79*469 ≡ 2 [MOD 5] ∨ 79*469 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (470:ℕ)) hkodd
  · have hfactor : (2^(471-1)-1).gcd (471-1).fib *
      (2^(471-1)-1).gcd (471+1).fib = 3^1 * (11^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*471) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*471) hlarge
  · exact (by decide +kernel : ¬ Odd (472:ℕ)) hkodd
  · have hfactor : (2^(473-1)-1).gcd (473-1).fib *
      (2^(473-1)-1).gcd (473+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*473) hlarge
  · exact (by decide +kernel : ¬ Odd (474:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (475:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (476:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (477:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (478:ℕ)) hkodd
  · have hfactor : (2^(479-1)-1).gcd (479-1).fib *
      (2^(479-1)-1).gcd (479+1).fib = 3^1 * (479^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*479) hlarge
    · have ep : p = 479 := (Nat.prime_dvd_prime_iff_eq hp prime_479).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 479 479) hcop

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_480 {k p : ℕ} (hlo : 480 ≤ k) (hhi : k ≤ 511)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (480:ℕ)) hkodd
  · have hfactor : (2^(481-1)-1).gcd (481-1).fib *
      (2^(481-1)-1).gcd (481+1).fib = 3^2 * (5^1 * (7^1 * (11^1 * (31^1 * (41^1 * (61^1 * (241^1))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*481) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*481) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*481) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*481) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*481 ≡ 2 [MOD 5] ∨ 31*481 ≡ 3 [MOD 5])) hmod
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*481 ≡ 2 [MOD 5] ∨ 41*481 ≡ 3 [MOD 5])) hmod
    · have ep : p = 61 := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (61*481 ≡ 2 [MOD 5] ∨ 61*481 ≡ 3 [MOD 5])) hmod
    · have ep : p = 241 := (Nat.prime_dvd_prime_iff_eq hp prime_241).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (241*481 ≡ 2 [MOD 5] ∨ 241*481 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (482:ℕ)) hkodd
  · have hfactor : (2^(483-1)-1).gcd (483-1).fib *
      (2^(483-1)-1).gcd (483+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*483) hlarge
  · exact (by decide +kernel : ¬ Odd (484:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (485:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (486:ℕ)) hkodd
  · have hfactor : (2^(487-1)-1).gcd (487-1).fib *
      (2^(487-1)-1).gcd (487+1).fib = 3^1 * (7^1 * (19^1 * (487^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*487) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*487) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*487) hlarge
    · have ep : p = 487 := (Nat.prime_dvd_prime_iff_eq hp prime_487).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 487 487) hcop
  · exact (by decide +kernel : ¬ Odd (488:ℕ)) hkodd
  · have hfactor : (2^(489-1)-1).gcd (489-1).fib *
      (2^(489-1)-1).gcd (489+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*489) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*489) hlarge
  · exact (by decide +kernel : ¬ Odd (490:ℕ)) hkodd
  · have hfactor : (2^(491-1)-1).gcd (491-1).fib *
      (2^(491-1)-1).gcd (491+1).fib = 3^1 * (11^1 * (71^1 * (491^1 * (1471^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*491) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*491) hlarge
    · have ep : p = 71 := (Nat.prime_dvd_prime_iff_eq hp prime_71).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (71*491 ≡ 2 [MOD 5] ∨ 71*491 ≡ 3 [MOD 5])) hmod
    · have ep : p = 491 := (Nat.prime_dvd_prime_iff_eq hp prime_491).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 491 491) hcop
    · have ep : p = 1471 := (Nat.prime_dvd_prime_iff_eq hp prime_1471).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (1471*491 ≡ 2 [MOD 5] ∨ 1471*491 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (492:ℕ)) hkodd
  · have hfactor : (2^(493-1)-1).gcd (493-1).fib *
      (2^(493-1)-1).gcd (493+1).fib = 3^2 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*493) hlarge
  · exact (by decide +kernel : ¬ Odd (494:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (495:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (496:ℕ)) hkodd
  · have hfactor : (2^(497-1)-1).gcd (497-1).fib *
      (2^(497-1)-1).gcd (497+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*497) hlarge
  · exact (by decide +kernel : ¬ Odd (498:ℕ)) hkodd
  · have hfactor : (2^(499-1)-1).gcd (499-1).fib *
      (2^(499-1)-1).gcd (499+1).fib = 3^1 * (499^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*499) hlarge
    · have ep : p = 499 := (Nat.prime_dvd_prime_iff_eq hp prime_499).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 499 499) hcop
  · exact (by decide +kernel : ¬ Odd (500:ℕ)) hkodd
  · have hfactor : (2^(501-1)-1).gcd (501-1).fib *
      (2^(501-1)-1).gcd (501+1).fib = 3^1 * (5^3 * (11^1 * (41^1 * (101^1 * (251^1))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*501) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*501) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*501) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*501 ≡ 2 [MOD 5] ∨ 41*501 ≡ 3 [MOD 5])) hmod
    · have ep : p = 101 := (Nat.prime_dvd_prime_iff_eq hp prime_101).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (101*501 ≡ 2 [MOD 5] ∨ 101*501 ≡ 3 [MOD 5])) hmod
    · have ep : p = 251 := (Nat.prime_dvd_prime_iff_eq hp prime_251).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (251*501 ≡ 2 [MOD 5] ∨ 251*501 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (502:ℕ)) hkodd
  · have hfactor : (2^(503-1)-1).gcd (503-1).fib *
      (2^(503-1)-1).gcd (503+1).fib = 3^1 * (503^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*503) hlarge
    · have ep : p = 503 := (Nat.prime_dvd_prime_iff_eq hp prime_503).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 503 503) hcop
  · exact (by decide +kernel : ¬ Odd (504:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (505:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (506:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (507:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (508:ℕ)) hkodd
  · have hfactor : (2^(509-1)-1).gcd (509-1).fib *
      (2^(509-1)-1).gcd (509+1).fib = 3^1 * (5^1 * (509^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*509) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*509) hlarge
    · have ep : p = 509 := (Nat.prime_dvd_prime_iff_eq hp prime_509).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 509 509) hcop
  · exact (by decide +kernel : ¬ Odd (510:ℕ)) hkodd
  · have hfactor : (2^(511-1)-1).gcd (511-1).fib *
      (2^(511-1)-1).gcd (511+1).fib = 3^1 * (7^1 * (11^1 * (31^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*511) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*511) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*511) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*511 ≡ 2 [MOD 5] ∨ 31*511 ≡ 3 [MOD 5])) hmod

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_512 {k p : ℕ} (hlo : 512 ≤ k) (hhi : k ≤ 543)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (512:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (513:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (514:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (515:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (516:ℕ)) hkodd
  · have hfactor : (2^(517-1)-1).gcd (517-1).fib *
      (2^(517-1)-1).gcd (517+1).fib = 3^2 * (13^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*517) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*517) hlarge
  · exact (by decide +kernel : ¬ Odd (518:ℕ)) hkodd
  · have hfactor : (2^(519-1)-1).gcd (519-1).fib *
      (2^(519-1)-1).gcd (519+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*519) hlarge
  · exact (by decide +kernel : ¬ Odd (520:ℕ)) hkodd
  · have hfactor : (2^(521-1)-1).gcd (521-1).fib *
      (2^(521-1)-1).gcd (521+1).fib = 3^1 * (5^1 * (11^1 * (17^1 * (41^1 * (131^1 * (521^1)))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*521) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*521) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*521) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 17*521) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*521 ≡ 2 [MOD 5] ∨ 41*521 ≡ 3 [MOD 5])) hmod
    · have ep : p = 131 := (Nat.prime_dvd_prime_iff_eq hp prime_131).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (131*521 ≡ 2 [MOD 5] ∨ 131*521 ≡ 3 [MOD 5])) hmod
    · have ep : p = 521 := (Nat.prime_dvd_prime_iff_eq hp prime_521).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 521 521) hcop
  · exact (by decide +kernel : ¬ Odd (522:ℕ)) hkodd
  · have hfactor : (2^(523-1)-1).gcd (523-1).fib *
      (2^(523-1)-1).gcd (523+1).fib = 3^1 * (19^1 * (59^1 * (523^1 * (2089^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*523) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 19*523) hlarge
    · have ep : p = 59 := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^522 ≡ 1 [MOD 523] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((59*523-1)%522) ≡ 1 [MOD 523] := by decide +kernel
      exact hfail ((pow_index_mod (n := 59*523-1) hpow).symm.trans hfermat)
    · have ep : p = 523 := (Nat.prime_dvd_prime_iff_eq hp prime_523).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 523 523) hcop
    · have ep : p = 2089 := (Nat.prime_dvd_prime_iff_eq hp prime_2089).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (1048:ℕ).fib ≡ 0 [MOD 523] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (1048+1:ℕ).fib ≡ 1 [MOD 523] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((2089*523+1)%1048).fib ≡ 0 [MOD 523] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (2089*523+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
  · exact (by decide +kernel : ¬ Odd (524:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (525:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (526:ℕ)) hkodd
  · have hfactor : (2^(527-1)-1).gcd (527-1).fib *
      (2^(527-1)-1).gcd (527+1).fib = 3^1 * (1579^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*527) hlarge
    · have ep : p = 1579 := (Nat.prime_dvd_prime_iff_eq hp prime_1579).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^40 ≡ 1 [MOD 527] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((1579*527-1)%40) ≡ 1 [MOD 527] := by decide +kernel
      exact hfail ((pow_index_mod (n := 1579*527-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (528:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (529:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (530:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (531:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (532:ℕ)) hkodd
  · have hfactor : (2^(533-1)-1).gcd (533-1).fib *
      (2^(533-1)-1).gcd (533+1).fib = 3^1 * (29^1 * (113^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*533) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^60 ≡ 1 [MOD 533] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((29*533-1)%60) ≡ 1 [MOD 533] := by decide +kernel
      exact hfail ((pow_index_mod (n := 29*533-1) hpow).symm.trans hfermat)
    · have ep : p = 113 := (Nat.prime_dvd_prime_iff_eq hp prime_113).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (113*533 ≡ 2 [MOD 5] ∨ 113*533 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (534:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (535:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (536:ℕ)) hkodd
  · have hfactor : (2^(537-1)-1).gcd (537-1).fib *
      (2^(537-1)-1).gcd (537+1).fib = 3^1 * (269^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*537) hlarge
    · have ep : p = 269 := (Nat.prime_dvd_prime_iff_eq hp prime_269).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^178 ≡ 1 [MOD 537] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((269*537-1)%178) ≡ 1 [MOD 537] := by decide +kernel
      exact hfail ((pow_index_mod (n := 269*537-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (538:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (539:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (540:ℕ)) hkodd
  · have hfactor : (2^(541-1)-1).gcd (541-1).fib *
      (2^(541-1)-1).gcd (541+1).fib = 3^4 * (5^1 * (11^1 * (19^1 * (31^1 * (41^1 * (61^1 * (109^1 * (181^1 * (271^1 * (541^1 * (811^1))))))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*541) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*541) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*541) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (19*541 ≡ 2 [MOD 5] ∨ 19*541 ≡ 3 [MOD 5])) hmod
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*541 ≡ 2 [MOD 5] ∨ 31*541 ≡ 3 [MOD 5])) hmod
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*541 ≡ 2 [MOD 5] ∨ 41*541 ≡ 3 [MOD 5])) hmod
    · have ep : p = 61 := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (61*541 ≡ 2 [MOD 5] ∨ 61*541 ≡ 3 [MOD 5])) hmod
    · have ep : p = 109 := (Nat.prime_dvd_prime_iff_eq hp prime_109).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (109*541 ≡ 2 [MOD 5] ∨ 109*541 ≡ 3 [MOD 5])) hmod
    · have ep : p = 181 := (Nat.prime_dvd_prime_iff_eq hp prime_181).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (181*541 ≡ 2 [MOD 5] ∨ 181*541 ≡ 3 [MOD 5])) hmod
    · have ep : p = 271 := (Nat.prime_dvd_prime_iff_eq hp prime_271).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (271*541 ≡ 2 [MOD 5] ∨ 271*541 ≡ 3 [MOD 5])) hmod
    · have ep : p = 541 := (Nat.prime_dvd_prime_iff_eq hp prime_541).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 541 541) hcop
    · have ep : p = 811 := (Nat.prime_dvd_prime_iff_eq hp prime_811).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (811*541 ≡ 2 [MOD 5] ∨ 811*541 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (542:ℕ)) hkodd
  · have hfactor : (2^(543-1)-1).gcd (543-1).fib *
      (2^(543-1)-1).gcd (543+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*543) hlarge

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_544 {k p : ℕ} (hlo : 544 ≤ k) (hhi : k ≤ 575)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (544:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (545:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (546:ℕ)) hkodd
  · have hfactor : (2^(547-1)-1).gcd (547-1).fib *
      (2^(547-1)-1).gcd (547+1).fib = 3^1 * (79^1 * (547^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*547) hlarge
    · have ep : p = 79 := (Nat.prime_dvd_prime_iff_eq hp prime_79).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^546 ≡ 1 [MOD 547] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((79*547-1)%546) ≡ 1 [MOD 547] := by decide +kernel
      exact hfail ((pow_index_mod (n := 79*547-1) hpow).symm.trans hfermat)
    · have ep : p = 547 := (Nat.prime_dvd_prime_iff_eq hp prime_547).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 547 547) hcop
  · exact (by decide +kernel : ¬ Odd (548:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (549:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (550:ℕ)) hkodd
  · have hfactor : (2^(551-1)-1).gcd (551-1).fib *
      (2^(551-1)-1).gcd (551+1).fib = 3^1 * (11^2 * (23^1 * (89^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*551) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*551) hlarge
    · have ep : p = 23 := (Nat.prime_dvd_prime_iff_eq hp prime_23).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^252 ≡ 1 [MOD 551] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((23*551-1)%252) ≡ 1 [MOD 551] := by decide +kernel
      exact hfail ((pow_index_mod (n := 23*551-1) hpow).symm.trans hfermat)
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (89*551 ≡ 2 [MOD 5] ∨ 89*551 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (552:ℕ)) hkodd
  · have hfactor : (2^(553-1)-1).gcd (553-1).fib *
      (2^(553-1)-1).gcd (553+1).fib = 3^2 * (7^1 * (139^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*553) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*553) hlarge
    · have ep : p = 139 := (Nat.prime_dvd_prime_iff_eq hp prime_139).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^39 ≡ 1 [MOD 553] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((139*553-1)%39) ≡ 1 [MOD 553] := by decide +kernel
      exact hfail ((pow_index_mod (n := 139*553-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (554:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (555:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (556:ℕ)) hkodd
  · have hfactor : (2^(557-1)-1).gcd (557-1).fib *
      (2^(557-1)-1).gcd (557+1).fib = 3^1 * (557^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*557) hlarge
    · have ep : p = 557 := (Nat.prime_dvd_prime_iff_eq hp prime_557).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 557 557) hcop
  · exact (by decide +kernel : ¬ Odd (558:ℕ)) hkodd
  · have hfactor : (2^(559-1)-1).gcd (559-1).fib *
      (2^(559-1)-1).gcd (559+1).fib = 3^1 * (7^1 * (19^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*559) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*559) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (19*559 ≡ 2 [MOD 5] ∨ 19*559 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (560:ℕ)) hkodd
  · have hfactor : (2^(561-1)-1).gcd (561-1).fib *
      (2^(561-1)-1).gcd (561+1).fib = 3^1 * (5^1 * (11^1 * (29^1 * (41^1 * (71^1 * (281^1)))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*561) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*561) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*561) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (29*561 ≡ 2 [MOD 5] ∨ 29*561 ≡ 3 [MOD 5])) hmod
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*561 ≡ 2 [MOD 5] ∨ 41*561 ≡ 3 [MOD 5])) hmod
    · have ep : p = 71 := (Nat.prime_dvd_prime_iff_eq hp prime_71).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (71*561 ≡ 2 [MOD 5] ∨ 71*561 ≡ 3 [MOD 5])) hmod
    · have ep : p = 281 := (Nat.prime_dvd_prime_iff_eq hp prime_281).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (281*561 ≡ 2 [MOD 5] ∨ 281*561 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (562:ℕ)) hkodd
  · have hfactor : (2^(563-1)-1).gcd (563-1).fib *
      (2^(563-1)-1).gcd (563+1).fib = 3^1 * (563^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*563) hlarge
    · have ep : p = 563 := (Nat.prime_dvd_prime_iff_eq hp prime_563).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 563 563) hcop
  · exact (by decide +kernel : ¬ Odd (564:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (565:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (566:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (567:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (568:ℕ)) hkodd
  · have hfactor : (2^(569-1)-1).gcd (569-1).fib *
      (2^(569-1)-1).gcd (569+1).fib = 3^1 * (5^1 * (569^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*569) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*569) hlarge
    · have ep : p = 569 := (Nat.prime_dvd_prime_iff_eq hp prime_569).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 569 569) hcop
  · exact (by decide +kernel : ¬ Odd (570:ℕ)) hkodd
  · have hfactor : (2^(571-1)-1).gcd (571-1).fib *
      (2^(571-1)-1).gcd (571+1).fib = 3^1 * (11^1 * (31^1 * (191^1 * (571^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*571) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*571) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*571 ≡ 2 [MOD 5] ∨ 31*571 ≡ 3 [MOD 5])) hmod
    · have ep : p = 191 := (Nat.prime_dvd_prime_iff_eq hp prime_191).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (191*571 ≡ 2 [MOD 5] ∨ 191*571 ≡ 3 [MOD 5])) hmod
    · have ep : p = 571 := (Nat.prime_dvd_prime_iff_eq hp prime_571).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 571 571) hcop
  · exact (by decide +kernel : ¬ Odd (572:ℕ)) hkodd
  · have hfactor : (2^(573-1)-1).gcd (573-1).fib *
      (2^(573-1)-1).gcd (573+1).fib = 3^1 * (89^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*573) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^190 ≡ 1 [MOD 573] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((89*573-1)%190) ≡ 1 [MOD 573] := by decide +kernel
      exact hfail ((pow_index_mod (n := 89*573-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (574:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (575:ℕ)%5=0)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_576 {k p : ℕ} (hlo : 576 ≤ k) (hhi : k ≤ 607)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (576:ℕ)) hkodd
  · have hfactor : (2^(577-1)-1).gcd (577-1).fib *
      (2^(577-1)-1).gcd (577+1).fib = 3^3 * (7^1 * (17^1 * (19^1 * (577^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*577) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*577) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 17*577) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^144 ≡ 1 [MOD 577] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((19*577-1)%144) ≡ 1 [MOD 577] := by decide +kernel
      exact hfail ((pow_index_mod (n := 19*577-1) hpow).symm.trans hfermat)
    · have ep : p = 577 := (Nat.prime_dvd_prime_iff_eq hp prime_577).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 577 577) hcop
  · exact (by decide +kernel : ¬ Odd (578:ℕ)) hkodd
  · have hfactor : (2^(579-1)-1).gcd (579-1).fib *
      (2^(579-1)-1).gcd (579+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*579) hlarge
  · exact (by decide +kernel : ¬ Odd (580:ℕ)) hkodd
  · have hfactor : (2^(581-1)-1).gcd (581-1).fib *
      (2^(581-1)-1).gcd (581+1).fib = 3^1 * (5^1 * (11^1 * (41^1 * (59^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*581) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*581) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*581) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*581 ≡ 2 [MOD 5] ∨ 41*581 ≡ 3 [MOD 5])) hmod
    · have ep : p = 59 := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (59*581 ≡ 2 [MOD 5] ∨ 59*581 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (582:ℕ)) hkodd
  · have hfactor : (2^(583-1)-1).gcd (583-1).fib *
      (2^(583-1)-1).gcd (583+1).fib = 3^1 * (7^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*583) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*583) hlarge
  · exact (by decide +kernel : ¬ Odd (584:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (585:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (586:ℕ)) hkodd
  · have hfactor : (2^(587-1)-1).gcd (587-1).fib *
      (2^(587-1)-1).gcd (587+1).fib = 3^1 * (587^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*587) hlarge
    · have ep : p = 587 := (Nat.prime_dvd_prime_iff_eq hp prime_587).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 587 587) hcop
  · exact (by decide +kernel : ¬ Odd (588:ℕ)) hkodd
  · have hfactor : (2^(589-1)-1).gcd (589-1).fib *
      (2^(589-1)-1).gcd (589+1).fib = 3^2 * (5^1 * (13^1 * (29^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*589) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*589) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*589) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (29*589 ≡ 2 [MOD 5] ∨ 29*589 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (590:ℕ)) hkodd
  · have hfactor : (2^(591-1)-1).gcd (591-1).fib *
      (2^(591-1)-1).gcd (591+1).fib = 3^1 * (11^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*591) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*591) hlarge
  · exact (by decide +kernel : ¬ Odd (592:ℕ)) hkodd
  · have hfactor : (2^(593-1)-1).gcd (593-1).fib *
      (2^(593-1)-1).gcd (593+1).fib = 3^1 * (17^1 * (149^1 * (593^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*593) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (17*593 ≡ 2 [MOD 5] ∨ 17*593 ≡ 3 [MOD 5])) hmod
    · have ep : p = 149 := (Nat.prime_dvd_prime_iff_eq hp prime_149).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (1188:ℕ).fib ≡ 0 [MOD 593] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (1188+1:ℕ).fib ≡ 1 [MOD 593] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((149*593+1)%1188).fib ≡ 0 [MOD 593] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (149*593+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
    · have ep : p = 593 := (Nat.prime_dvd_prime_iff_eq hp prime_593).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 593 593) hcop
  · exact (by decide +kernel : ¬ Odd (594:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (595:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (596:ℕ)) hkodd
  · have hfactor : (2^(597-1)-1).gcd (597-1).fib *
      (2^(597-1)-1).gcd (597+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*597) hlarge
  · exact (by decide +kernel : ¬ Odd (598:ℕ)) hkodd
  · have hfactor : (2^(599-1)-1).gcd (599-1).fib *
      (2^(599-1)-1).gcd (599+1).fib = 3^1 * (599^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*599) hlarge
    · have ep : p = 599 := (Nat.prime_dvd_prime_iff_eq hp prime_599).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 599 599) hcop
  · exact (by decide +kernel : ¬ Odd (600:ℕ)) hkodd
  · have hfactor : (2^(601-1)-1).gcd (601-1).fib *
      (2^(601-1)-1).gcd (601+1).fib = 3^2 * (5^2 * (7^1 * (11^1 * (13^1 * (31^1 * (41^1 * (61^1 * (101^1 * (151^1 * (241^1 * (401^1 * (601^1 * (1201^1))))))))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*601) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*601) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*601) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*601) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*601) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*601 ≡ 2 [MOD 5] ∨ 31*601 ≡ 3 [MOD 5])) hmod
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*601 ≡ 2 [MOD 5] ∨ 41*601 ≡ 3 [MOD 5])) hmod
    · have ep : p = 61 := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (61*601 ≡ 2 [MOD 5] ∨ 61*601 ≡ 3 [MOD 5])) hmod
    · have ep : p = 101 := (Nat.prime_dvd_prime_iff_eq hp prime_101).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (101*601 ≡ 2 [MOD 5] ∨ 101*601 ≡ 3 [MOD 5])) hmod
    · have ep : p = 151 := (Nat.prime_dvd_prime_iff_eq hp prime_151).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (151*601 ≡ 2 [MOD 5] ∨ 151*601 ≡ 3 [MOD 5])) hmod
    · have ep : p = 241 := (Nat.prime_dvd_prime_iff_eq hp prime_241).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (241*601 ≡ 2 [MOD 5] ∨ 241*601 ≡ 3 [MOD 5])) hmod
    · have ep : p = 401 := (Nat.prime_dvd_prime_iff_eq hp prime_401).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (401*601 ≡ 2 [MOD 5] ∨ 401*601 ≡ 3 [MOD 5])) hmod
    · have ep : p = 601 := (Nat.prime_dvd_prime_iff_eq hp prime_601).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 601 601) hcop
    · have ep : p = 1201 := (Nat.prime_dvd_prime_iff_eq hp prime_1201).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (1201*601 ≡ 2 [MOD 5] ∨ 1201*601 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (602:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (603:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (604:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (605:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (606:ℕ)) hkodd
  · have hfactor : (2^(607-1)-1).gcd (607-1).fib *
      (2^(607-1)-1).gcd (607+1).fib = 3^1 * (7^1 * (607^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*607) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*607) hlarge
    · have ep : p = 607 := (Nat.prime_dvd_prime_iff_eq hp prime_607).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 607 607) hcop

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_608 {k p : ℕ} (hlo : 608 ≤ k) (hhi : k ≤ 639)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (608:ℕ)) hkodd
  · have hfactor : (2^(609-1)-1).gcd (609-1).fib *
      (2^(609-1)-1).gcd (609+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*609) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*609) hlarge
  · exact (by decide +kernel : ¬ Odd (610:ℕ)) hkodd
  · have hfactor : (2^(611-1)-1).gcd (611-1).fib *
      (2^(611-1)-1).gcd (611+1).fib = 3^1 * (11^1 * (2441^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*611) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*611) hlarge
    · have ep : p = 2441 := (Nat.prime_dvd_prime_iff_eq hp prime_2441).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (2441*611 ≡ 2 [MOD 5] ∨ 2441*611 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (612:ℕ)) hkodd
  · have hfactor : (2^(613-1)-1).gcd (613-1).fib *
      (2^(613-1)-1).gcd (613+1).fib = 3^3 * (19^1 * (409^1 * (613^1 * (919^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*613) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^612 ≡ 1 [MOD 613] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((19*613-1)%612) ≡ 1 [MOD 613] := by decide +kernel
      exact hfail ((pow_index_mod (n := 19*613-1) hpow).symm.trans hfermat)
    · have ep : p = 409 := (Nat.prime_dvd_prime_iff_eq hp prime_409).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^612 ≡ 1 [MOD 613] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((409*613-1)%612) ≡ 1 [MOD 613] := by decide +kernel
      exact hfail ((pow_index_mod (n := 409*613-1) hpow).symm.trans hfermat)
    · have ep : p = 613 := (Nat.prime_dvd_prime_iff_eq hp prime_613).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 613 613) hcop
    · have ep : p = 919 := (Nat.prime_dvd_prime_iff_eq hp prime_919).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^612 ≡ 1 [MOD 613] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((919*613-1)%612) ≡ 1 [MOD 613] := by decide +kernel
      exact hfail ((pow_index_mod (n := 919*613-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (614:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (615:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (616:ℕ)) hkodd
  · have hfactor : (2^(617-1)-1).gcd (617-1).fib *
      (2^(617-1)-1).gcd (617+1).fib = 3^1 * (29^1 * (43^1 * (89^1 * (617^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*617) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^154 ≡ 1 [MOD 617] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((29*617-1)%154) ≡ 1 [MOD 617] := by decide +kernel
      exact hfail ((pow_index_mod (n := 29*617-1) hpow).symm.trans hfermat)
    · have ep : p = 43 := (Nat.prime_dvd_prime_iff_eq hp prime_43).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (43*617 ≡ 2 [MOD 5] ∨ 43*617 ≡ 3 [MOD 5])) hmod
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^154 ≡ 1 [MOD 617] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((89*617-1)%154) ≡ 1 [MOD 617] := by decide +kernel
      exact hfail ((pow_index_mod (n := 89*617-1) hpow).symm.trans hfermat)
    · have ep : p = 617 := (Nat.prime_dvd_prime_iff_eq hp prime_617).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 617 617) hcop
  · exact (by decide +kernel : ¬ Odd (618:ℕ)) hkodd
  · have hfactor : (2^(619-1)-1).gcd (619-1).fib *
      (2^(619-1)-1).gcd (619+1).fib = 3^1 * (619^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*619) hlarge
    · have ep : p = 619 := (Nat.prime_dvd_prime_iff_eq hp prime_619).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 619 619) hcop
  · exact (by decide +kernel : ¬ Odd (620:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (621:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (622:ℕ)) hkodd
  · have hfactor : (2^(623-1)-1).gcd (623-1).fib *
      (2^(623-1)-1).gcd (623+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*623) hlarge
  · exact (by decide +kernel : ¬ Odd (624:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (625:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (626:ℕ)) hkodd
  · have hfactor : (2^(627-1)-1).gcd (627-1).fib *
      (2^(627-1)-1).gcd (627+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*627) hlarge
  · exact (by decide +kernel : ¬ Odd (628:ℕ)) hkodd
  · have hfactor : (2^(629-1)-1).gcd (629-1).fib *
      (2^(629-1)-1).gcd (629+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*629) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*629) hlarge
  · exact (by decide +kernel : ¬ Odd (630:ℕ)) hkodd
  · have hfactor : (2^(631-1)-1).gcd (631-1).fib *
      (2^(631-1)-1).gcd (631+1).fib = 3^1 * (7^1 * (11^1 * (19^1 * (31^1 * (71^1 * (211^1 * (631^1))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*631) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*631) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*631) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (19*631 ≡ 2 [MOD 5] ∨ 19*631 ≡ 3 [MOD 5])) hmod
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*631 ≡ 2 [MOD 5] ∨ 31*631 ≡ 3 [MOD 5])) hmod
    · have ep : p = 71 := (Nat.prime_dvd_prime_iff_eq hp prime_71).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (71*631 ≡ 2 [MOD 5] ∨ 71*631 ≡ 3 [MOD 5])) hmod
    · have ep : p = 211 := (Nat.prime_dvd_prime_iff_eq hp prime_211).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (211*631 ≡ 2 [MOD 5] ∨ 211*631 ≡ 3 [MOD 5])) hmod
    · have ep : p = 631 := (Nat.prime_dvd_prime_iff_eq hp prime_631).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 631 631) hcop
  · exact (by decide +kernel : ¬ Odd (632:ℕ)) hkodd
  · have hfactor : (2^(633-1)-1).gcd (633-1).fib *
      (2^(633-1)-1).gcd (633+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*633) hlarge
  · exact (by decide +kernel : ¬ Odd (634:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (635:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (636:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (637:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (638:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (639:ℕ)) hsq

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_640 {k p : ℕ} (hlo : 640 ≤ k) (hhi : k ≤ 671)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (640:ℕ)) hkodd
  · have hfactor : (2^(641-1)-1).gcd (641-1).fib *
      (2^(641-1)-1).gcd (641+1).fib = 3^1 * (5^1 * (11^1 * (41^1 * (641^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*641) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*641) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*641) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*641 ≡ 2 [MOD 5] ∨ 41*641 ≡ 3 [MOD 5])) hmod
    · have ep : p = 641 := (Nat.prime_dvd_prime_iff_eq hp prime_641).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 641 641) hcop
  · exact (by decide +kernel : ¬ Odd (642:ℕ)) hkodd
  · have hfactor : (2^(643-1)-1).gcd (643-1).fib *
      (2^(643-1)-1).gcd (643+1).fib = 3^1 * (643^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*643) hlarge
    · have ep : p = 643 := (Nat.prime_dvd_prime_iff_eq hp prime_643).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 643 643) hcop
  · exact (by decide +kernel : ¬ Odd (644:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (645:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (646:ℕ)) hkodd
  · have hfactor : (2^(647-1)-1).gcd (647-1).fib *
      (2^(647-1)-1).gcd (647+1).fib = 3^1 * (647^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*647) hlarge
    · have ep : p = 647 := (Nat.prime_dvd_prime_iff_eq hp prime_647).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 647 647) hcop
  · exact (by decide +kernel : ¬ Odd (648:ℕ)) hkodd
  · have hfactor : (2^(649-1)-1).gcd (649-1).fib *
      (2^(649-1)-1).gcd (649+1).fib = 3^5 * (5^1 * (7^1 * (17^1 * (19^1 * (109^1))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*649) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*649) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*649) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^290 ≡ 1 [MOD 649] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((17*649-1)%290) ≡ 1 [MOD 649] := by decide +kernel
      exact hfail ((pow_index_mod (n := 17*649-1) hpow).symm.trans hfermat)
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (19*649 ≡ 2 [MOD 5] ∨ 19*649 ≡ 3 [MOD 5])) hmod
    · have ep : p = 109 := (Nat.prime_dvd_prime_iff_eq hp prime_109).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (109*649 ≡ 2 [MOD 5] ∨ 109*649 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (650:ℕ)) hkodd
  · have hfactor : (2^(651-1)-1).gcd (651-1).fib *
      (2^(651-1)-1).gcd (651+1).fib = 3^1 * (11^1 * (131^1 * (3251^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*651) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*651) hlarge
    · have ep : p = 131 := (Nat.prime_dvd_prime_iff_eq hp prime_131).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (131*651 ≡ 2 [MOD 5] ∨ 131*651 ≡ 3 [MOD 5])) hmod
    · have ep : p = 3251 := (Nat.prime_dvd_prime_iff_eq hp prime_3251).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (3251*651 ≡ 2 [MOD 5] ∨ 3251*651 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (652:ℕ)) hkodd
  · have hfactor : (2^(653-1)-1).gcd (653-1).fib *
      (2^(653-1)-1).gcd (653+1).fib = 3^1 * (653^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*653) hlarge
    · have ep : p = 653 := (Nat.prime_dvd_prime_iff_eq hp prime_653).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 653 653) hcop
  · exact (by decide +kernel : ¬ Odd (654:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (655:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (656:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (657:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (658:ℕ)) hkodd
  · have hfactor : (2^(659-1)-1).gcd (659-1).fib *
      (2^(659-1)-1).gcd (659+1).fib = 3^1 * (43^1 * (659^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*659) hlarge
    · have ep : p = 43 := (Nat.prime_dvd_prime_iff_eq hp prime_43).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^658 ≡ 1 [MOD 659] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((43*659-1)%658) ≡ 1 [MOD 659] := by decide +kernel
      exact hfail ((pow_index_mod (n := 43*659-1) hpow).symm.trans hfermat)
    · have ep : p = 659 := (Nat.prime_dvd_prime_iff_eq hp prime_659).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 659 659) hcop
  · exact (by decide +kernel : ¬ Odd (660:ℕ)) hkodd
  · have hfactor : (2^(661-1)-1).gcd (661-1).fib *
      (2^(661-1)-1).gcd (661+1).fib = 3^2 * (5^1 * (11^2 * (31^1 * (41^1 * (61^1 * (89^1 * (331^1 * (661^1 * (1321^1))))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*661) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*661) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*661) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*661 ≡ 2 [MOD 5] ∨ 31*661 ≡ 3 [MOD 5])) hmod
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*661 ≡ 2 [MOD 5] ∨ 41*661 ≡ 3 [MOD 5])) hmod
    · have ep : p = 61 := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (61*661 ≡ 2 [MOD 5] ∨ 61*661 ≡ 3 [MOD 5])) hmod
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (89*661 ≡ 2 [MOD 5] ∨ 89*661 ≡ 3 [MOD 5])) hmod
    · have ep : p = 331 := (Nat.prime_dvd_prime_iff_eq hp prime_331).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (331*661 ≡ 2 [MOD 5] ∨ 331*661 ≡ 3 [MOD 5])) hmod
    · have ep : p = 661 := (Nat.prime_dvd_prime_iff_eq hp prime_661).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 661 661) hcop
    · have ep : p = 1321 := (Nat.prime_dvd_prime_iff_eq hp prime_1321).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (1321*661 ≡ 2 [MOD 5] ∨ 1321*661 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (662:ℕ)) hkodd
  · have hfactor : (2^(663-1)-1).gcd (663-1).fib *
      (2^(663-1)-1).gcd (663+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*663) hlarge
  · exact (by decide +kernel : ¬ Odd (664:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (665:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (666:ℕ)) hkodd
  · have hfactor : (2^(667-1)-1).gcd (667-1).fib *
      (2^(667-1)-1).gcd (667+1).fib = 3^1 * (19^1 * (73^1 * (1999^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*667) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^308 ≡ 1 [MOD 667] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((19*667-1)%308) ≡ 1 [MOD 667] := by decide +kernel
      exact hfail ((pow_index_mod (n := 19*667-1) hpow).symm.trans hfermat)
    · have ep : p = 73 := (Nat.prime_dvd_prime_iff_eq hp prime_73).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (73*667 ≡ 2 [MOD 5] ∨ 73*667 ≡ 3 [MOD 5])) hmod
    · have ep : p = 1999 := (Nat.prime_dvd_prime_iff_eq hp prime_1999).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (336:ℕ).fib ≡ 0 [MOD 667] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (336+1:ℕ).fib ≡ 1 [MOD 667] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((1999*667+1)%336).fib ≡ 0 [MOD 667] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (1999*667+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
  · exact (by decide +kernel : ¬ Odd (668:ℕ)) hkodd
  · have hfactor : (2^(669-1)-1).gcd (669-1).fib *
      (2^(669-1)-1).gcd (669+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*669) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*669) hlarge
  · exact (by decide +kernel : ¬ Odd (670:ℕ)) hkodd
  · have hfactor : (2^(671-1)-1).gcd (671-1).fib *
      (2^(671-1)-1).gcd (671+1).fib = 3^1 * (11^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*671) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*671) hlarge

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_672 {k p : ℕ} (hlo : 672 ≤ k) (hhi : k ≤ 703)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (672:ℕ)) hkodd
  · have hfactor : (2^(673-1)-1).gcd (673-1).fib *
      (2^(673-1)-1).gcd (673+1).fib = 3^2 * (7^2 * (13^1 * (29^1 * (449^1 * (673^1))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*673) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*673) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*673) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^48 ≡ 1 [MOD 673] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((29*673-1)%48) ≡ 1 [MOD 673] := by decide +kernel
      exact hfail ((pow_index_mod (n := 29*673-1) hpow).symm.trans hfermat)
    · have ep : p = 449 := (Nat.prime_dvd_prime_iff_eq hp prime_449).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^48 ≡ 1 [MOD 673] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((449*673-1)%48) ≡ 1 [MOD 673] := by decide +kernel
      exact hfail ((pow_index_mod (n := 449*673-1) hpow).symm.trans hfermat)
    · have ep : p = 673 := (Nat.prime_dvd_prime_iff_eq hp prime_673).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 673 673) hcop
  · exact (by decide +kernel : ¬ Odd (674:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (675:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (676:ℕ)) hkodd
  · have hfactor : (2^(677-1)-1).gcd (677-1).fib *
      (2^(677-1)-1).gcd (677+1).fib = 3^1 * (677^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*677) hlarge
    · have ep : p = 677 := (Nat.prime_dvd_prime_iff_eq hp prime_677).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 677 677) hcop
  · exact (by decide +kernel : ¬ Odd (678:ℕ)) hkodd
  · have hfactor : (2^(679-1)-1).gcd (679-1).fib *
      (2^(679-1)-1).gcd (679+1).fib = 3^1 * (7^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*679) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*679) hlarge
  · exact (by decide +kernel : ¬ Odd (680:ℕ)) hkodd
  · have hfactor : (2^(681-1)-1).gcd (681-1).fib *
      (2^(681-1)-1).gcd (681+1).fib = 3^1 * (5^1 * (11^1 * (41^1 * (1361^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*681) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*681) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*681) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*681 ≡ 2 [MOD 5] ∨ 41*681 ≡ 3 [MOD 5])) hmod
    · have ep : p = 1361 := (Nat.prime_dvd_prime_iff_eq hp prime_1361).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (1361*681 ≡ 2 [MOD 5] ∨ 1361*681 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (682:ℕ)) hkodd
  · have hfactor : (2^(683-1)-1).gcd (683-1).fib *
      (2^(683-1)-1).gcd (683+1).fib = 3^1 * (89^1 * (683^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*683) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (1368:ℕ).fib ≡ 0 [MOD 683] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (1368+1:ℕ).fib ≡ 1 [MOD 683] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((89*683+1)%1368).fib ≡ 0 [MOD 683] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (89*683+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
    · have ep : p = 683 := (Nat.prime_dvd_prime_iff_eq hp prime_683).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 683 683) hcop
  · exact (by decide +kernel : ¬ Odd (684:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (685:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (686:ℕ)) hkodd
  · have hfactor : (2^(687-1)-1).gcd (687-1).fib *
      (2^(687-1)-1).gcd (687+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*687) hlarge
  · exact (by decide +kernel : ¬ Odd (688:ℕ)) hkodd
  · have hfactor : (2^(689-1)-1).gcd (689-1).fib *
      (2^(689-1)-1).gcd (689+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*689) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*689) hlarge
  · exact (by decide +kernel : ¬ Odd (690:ℕ)) hkodd
  · have hfactor : (2^(691-1)-1).gcd (691-1).fib *
      (2^(691-1)-1).gcd (691+1).fib = 3^1 * (11^1 * (31^1 * (139^1 * (691^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*691) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*691) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*691 ≡ 2 [MOD 5] ∨ 31*691 ≡ 3 [MOD 5])) hmod
    · have ep : p = 139 := (Nat.prime_dvd_prime_iff_eq hp prime_139).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (139*691 ≡ 2 [MOD 5] ∨ 139*691 ≡ 3 [MOD 5])) hmod
    · have ep : p = 691 := (Nat.prime_dvd_prime_iff_eq hp prime_691).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 691 691) hcop
  · exact (by decide +kernel : ¬ Odd (692:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (693:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (694:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (695:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (696:ℕ)) hkodd
  · have hfactor : (2^(697-1)-1).gcd (697-1).fib *
      (2^(697-1)-1).gcd (697+1).fib = 3^2 * (7^1 * (59^1 * (349^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*697) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*697) hlarge
    · have ep : p = 59 := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^40 ≡ 1 [MOD 697] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((59*697-1)%40) ≡ 1 [MOD 697] := by decide +kernel
      exact hfail ((pow_index_mod (n := 59*697-1) hpow).symm.trans hfermat)
    · have ep : p = 349 := (Nat.prime_dvd_prime_iff_eq hp prime_349).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^40 ≡ 1 [MOD 697] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((349*697-1)%40) ≡ 1 [MOD 697] := by decide +kernel
      exact hfail ((pow_index_mod (n := 349*697-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (698:ℕ)) hkodd
  · have hfactor : (2^(699-1)-1).gcd (699-1).fib *
      (2^(699-1)-1).gcd (699+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*699) hlarge
  · exact (by decide +kernel : ¬ Odd (700:ℕ)) hkodd
  · have hfactor : (2^(701-1)-1).gcd (701-1).fib *
      (2^(701-1)-1).gcd (701+1).fib = 3^1 * (5^2 * (11^1 * (29^1 * (41^1 * (71^1 * (101^1 * (281^1 * (701^1)))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*701) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*701) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*701) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (29*701 ≡ 2 [MOD 5] ∨ 29*701 ≡ 3 [MOD 5])) hmod
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*701 ≡ 2 [MOD 5] ∨ 41*701 ≡ 3 [MOD 5])) hmod
    · have ep : p = 71 := (Nat.prime_dvd_prime_iff_eq hp prime_71).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (71*701 ≡ 2 [MOD 5] ∨ 71*701 ≡ 3 [MOD 5])) hmod
    · have ep : p = 101 := (Nat.prime_dvd_prime_iff_eq hp prime_101).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (101*701 ≡ 2 [MOD 5] ∨ 101*701 ≡ 3 [MOD 5])) hmod
    · have ep : p = 281 := (Nat.prime_dvd_prime_iff_eq hp prime_281).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (281*701 ≡ 2 [MOD 5] ∨ 281*701 ≡ 3 [MOD 5])) hmod
    · have ep : p = 701 := (Nat.prime_dvd_prime_iff_eq hp prime_701).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 701 701) hcop
  · exact (by decide +kernel : ¬ Odd (702:ℕ)) hkodd
  · have hfactor : (2^(703-1)-1).gcd (703-1).fib *
      (2^(703-1)-1).gcd (703+1).fib = 3^1 * (7^1 * (19^1 * (79^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*703) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*703) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 19 703) hcop
    · have ep : p = 79 := (Nat.prime_dvd_prime_iff_eq hp prime_79).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^36 ≡ 1 [MOD 703] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((79*703-1)%36) ≡ 1 [MOD 703] := by decide +kernel
      exact hfail ((pow_index_mod (n := 79*703-1) hpow).symm.trans hfermat)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_704 {k p : ℕ} (hlo : 704 ≤ k) (hhi : k ≤ 735)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (704:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (705:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (706:ℕ)) hkodd
  · have hfactor : (2^(707-1)-1).gcd (707-1).fib *
      (2^(707-1)-1).gcd (707+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*707) hlarge
  · exact (by decide +kernel : ¬ Odd (708:ℕ)) hkodd
  · have hfactor : (2^(709-1)-1).gcd (709-1).fib *
      (2^(709-1)-1).gcd (709+1).fib = 3^2 * (5^1 * (709^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*709) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*709) hlarge
    · have ep : p = 709 := (Nat.prime_dvd_prime_iff_eq hp prime_709).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 709 709) hcop
  · exact (by decide +kernel : ¬ Odd (710:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (711:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (712:ℕ)) hkodd
  · have hfactor : (2^(713-1)-1).gcd (713-1).fib *
      (2^(713-1)-1).gcd (713+1).fib = 3^1 * (179^1 * (1069^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*713) hlarge
    · have ep : p = 179 := (Nat.prime_dvd_prime_iff_eq hp prime_179).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^55 ≡ 1 [MOD 713] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((179*713-1)%55) ≡ 1 [MOD 713] := by decide +kernel
      exact hfail ((pow_index_mod (n := 179*713-1) hpow).symm.trans hfermat)
    · have ep : p = 1069 := (Nat.prime_dvd_prime_iff_eq hp prime_1069).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^55 ≡ 1 [MOD 713] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((1069*713-1)%55) ≡ 1 [MOD 713] := by decide +kernel
      exact hfail ((pow_index_mod (n := 1069*713-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (714:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (715:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (716:ℕ)) hkodd
  · have hfactor : (2^(717-1)-1).gcd (717-1).fib *
      (2^(717-1)-1).gcd (717+1).fib = 3^1 * (359^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*717) hlarge
    · have ep : p = 359 := (Nat.prime_dvd_prime_iff_eq hp prime_359).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^238 ≡ 1 [MOD 717] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((359*717-1)%238) ≡ 1 [MOD 717] := by decide +kernel
      exact hfail ((pow_index_mod (n := 359*717-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (718:ℕ)) hkodd
  · have hfactor : (2^(719-1)-1).gcd (719-1).fib *
      (2^(719-1)-1).gcd (719+1).fib = 3^1 * (719^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*719) hlarge
    · have ep : p = 719 := (Nat.prime_dvd_prime_iff_eq hp prime_719).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 719 719) hcop
  · exact (by decide +kernel : ¬ Odd (720:ℕ)) hkodd
  · have hfactor : (2^(721-1)-1).gcd (721-1).fib *
      (2^(721-1)-1).gcd (721+1).fib = 3^3 * (5^1 * (7^1 * (11^1 * (17^1 * (19^1 * (31^1 * (37^1 * (41^1 * (61^1 * (181^1 * (241^1))))))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*721) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*721) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*721) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*721) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^51 ≡ 1 [MOD 721] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((17*721-1)%51) ≡ 1 [MOD 721] := by decide +kernel
      exact hfail ((pow_index_mod (n := 17*721-1) hpow).symm.trans hfermat)
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (19*721 ≡ 2 [MOD 5] ∨ 19*721 ≡ 3 [MOD 5])) hmod
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*721 ≡ 2 [MOD 5] ∨ 31*721 ≡ 3 [MOD 5])) hmod
    · have ep : p = 37 := (Nat.prime_dvd_prime_iff_eq hp prime_37).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^51 ≡ 1 [MOD 721] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((37*721-1)%51) ≡ 1 [MOD 721] := by decide +kernel
      exact hfail ((pow_index_mod (n := 37*721-1) hpow).symm.trans hfermat)
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*721 ≡ 2 [MOD 5] ∨ 41*721 ≡ 3 [MOD 5])) hmod
    · have ep : p = 61 := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (61*721 ≡ 2 [MOD 5] ∨ 61*721 ≡ 3 [MOD 5])) hmod
    · have ep : p = 181 := (Nat.prime_dvd_prime_iff_eq hp prime_181).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (181*721 ≡ 2 [MOD 5] ∨ 181*721 ≡ 3 [MOD 5])) hmod
    · have ep : p = 241 := (Nat.prime_dvd_prime_iff_eq hp prime_241).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (241*721 ≡ 2 [MOD 5] ∨ 241*721 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (722:ℕ)) hkodd
  · have hfactor : (2^(723-1)-1).gcd (723-1).fib *
      (2^(723-1)-1).gcd (723+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*723) hlarge
  · exact (by decide +kernel : ¬ Odd (724:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (725:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (726:ℕ)) hkodd
  · have hfactor : (2^(727-1)-1).gcd (727-1).fib *
      (2^(727-1)-1).gcd (727+1).fib = 3^1 * (7^1 * (89^1 * (727^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*727) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*727) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^121 ≡ 1 [MOD 727] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((89*727-1)%121) ≡ 1 [MOD 727] := by decide +kernel
      exact hfail ((pow_index_mod (n := 89*727-1) hpow).symm.trans hfermat)
    · have ep : p = 727 := (Nat.prime_dvd_prime_iff_eq hp prime_727).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 727 727) hcop
  · exact (by decide +kernel : ¬ Odd (728:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (729:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (730:ℕ)) hkodd
  · have hfactor : (2^(731-1)-1).gcd (731-1).fib *
      (2^(731-1)-1).gcd (731+1).fib = 3^1 * (11^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*731) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*731) hlarge
  · exact (by decide +kernel : ¬ Odd (732:ℕ)) hkodd
  · have hfactor : (2^(733-1)-1).gcd (733-1).fib *
      (2^(733-1)-1).gcd (733+1).fib = 3^2 * (733^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*733) hlarge
    · have ep : p = 733 := (Nat.prime_dvd_prime_iff_eq hp prime_733).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 733 733) hcop
  · exact (by decide +kernel : ¬ Odd (734:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (735:ℕ)%5=0)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_736 {k p : ℕ} (hlo : 736 ≤ k) (hhi : k ≤ 767)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (736:ℕ)) hkodd
  · have hfactor : (2^(737-1)-1).gcd (737-1).fib *
      (2^(737-1)-1).gcd (737+1).fib = 3^1 * (17^1 * (47^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*737) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (17*737 ≡ 2 [MOD 5] ∨ 17*737 ≡ 3 [MOD 5])) hmod
    · have ep : p = 47 := (Nat.prime_dvd_prime_iff_eq hp prime_47).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (47*737 ≡ 2 [MOD 5] ∨ 47*737 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (738:ℕ)) hkodd
  · have hfactor : (2^(739-1)-1).gcd (739-1).fib *
      (2^(739-1)-1).gcd (739+1).fib = 3^1 * (19^1 * (73^1 * (739^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*739) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (19*739 ≡ 2 [MOD 5] ∨ 19*739 ≡ 3 [MOD 5])) hmod
    · have ep : p = 73 := (Nat.prime_dvd_prime_iff_eq hp prime_73).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^246 ≡ 1 [MOD 739] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((73*739-1)%246) ≡ 1 [MOD 739] := by decide +kernel
      exact hfail ((pow_index_mod (n := 73*739-1) hpow).symm.trans hfermat)
    · have ep : p = 739 := (Nat.prime_dvd_prime_iff_eq hp prime_739).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 739 739) hcop
  · exact (by decide +kernel : ¬ Odd (740:ℕ)) hkodd
  · have hfactor : (2^(741-1)-1).gcd (741-1).fib *
      (2^(741-1)-1).gcd (741+1).fib = 3^1 * (5^1 * (11^1 * (41^1 * (149^1 * (1481^1))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*741) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*741) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*741) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*741 ≡ 2 [MOD 5] ∨ 41*741 ≡ 3 [MOD 5])) hmod
    · have ep : p = 149 := (Nat.prime_dvd_prime_iff_eq hp prime_149).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (149*741 ≡ 2 [MOD 5] ∨ 149*741 ≡ 3 [MOD 5])) hmod
    · have ep : p = 1481 := (Nat.prime_dvd_prime_iff_eq hp prime_1481).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (1481*741 ≡ 2 [MOD 5] ∨ 1481*741 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (742:ℕ)) hkodd
  · have hfactor : (2^(743-1)-1).gcd (743-1).fib *
      (2^(743-1)-1).gcd (743+1).fib = 3^1 * (743^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*743) hlarge
    · have ep : p = 743 := (Nat.prime_dvd_prime_iff_eq hp prime_743).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 743 743) hcop
  · exact (by decide +kernel : ¬ Odd (744:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (745:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (746:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (747:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (748:ℕ)) hkodd
  · have hfactor : (2^(749-1)-1).gcd (749-1).fib *
      (2^(749-1)-1).gcd (749+1).fib = 3^1 * (5^1 * (89^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*749) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*749) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (89*749 ≡ 2 [MOD 5] ∨ 89*749 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (750:ℕ)) hkodd
  · have hfactor : (2^(751-1)-1).gcd (751-1).fib *
      (2^(751-1)-1).gcd (751+1).fib = 3^1 * (7^1 * (11^1 * (31^1 * (151^1 * (251^1 * (751^1 * (2251^1))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*751) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*751) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*751) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*751 ≡ 2 [MOD 5] ∨ 31*751 ≡ 3 [MOD 5])) hmod
    · have ep : p = 151 := (Nat.prime_dvd_prime_iff_eq hp prime_151).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (151*751 ≡ 2 [MOD 5] ∨ 151*751 ≡ 3 [MOD 5])) hmod
    · have ep : p = 251 := (Nat.prime_dvd_prime_iff_eq hp prime_251).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (251*751 ≡ 2 [MOD 5] ∨ 251*751 ≡ 3 [MOD 5])) hmod
    · have ep : p = 751 := (Nat.prime_dvd_prime_iff_eq hp prime_751).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 751 751) hcop
    · have ep : p = 2251 := (Nat.prime_dvd_prime_iff_eq hp prime_2251).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (2251*751 ≡ 2 [MOD 5] ∨ 2251*751 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (752:ℕ)) hkodd
  · have hfactor : (2^(753-1)-1).gcd (753-1).fib *
      (2^(753-1)-1).gcd (753+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*753) hlarge
  · exact (by decide +kernel : ¬ Odd (754:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (755:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (756:ℕ)) hkodd
  · have hfactor : (2^(757-1)-1).gcd (757-1).fib *
      (2^(757-1)-1).gcd (757+1).fib = 3^4 * (13^1 * (19^1 * (29^1 * (109^1 * (379^1 * (757^1)))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*757) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*757) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^756 ≡ 1 [MOD 757] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((19*757-1)%756) ≡ 1 [MOD 757] := by decide +kernel
      exact hfail ((pow_index_mod (n := 19*757-1) hpow).symm.trans hfermat)
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^756 ≡ 1 [MOD 757] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((29*757-1)%756) ≡ 1 [MOD 757] := by decide +kernel
      exact hfail ((pow_index_mod (n := 29*757-1) hpow).symm.trans hfermat)
    · have ep : p = 109 := (Nat.prime_dvd_prime_iff_eq hp prime_109).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^756 ≡ 1 [MOD 757] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((109*757-1)%756) ≡ 1 [MOD 757] := by decide +kernel
      exact hfail ((pow_index_mod (n := 109*757-1) hpow).symm.trans hfermat)
    · have ep : p = 379 := (Nat.prime_dvd_prime_iff_eq hp prime_379).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^756 ≡ 1 [MOD 757] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((379*757-1)%756) ≡ 1 [MOD 757] := by decide +kernel
      exact hfail ((pow_index_mod (n := 379*757-1) hpow).symm.trans hfermat)
    · have ep : p = 757 := (Nat.prime_dvd_prime_iff_eq hp prime_757).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 757 757) hcop
  · exact (by decide +kernel : ¬ Odd (758:ℕ)) hkodd
  · have hfactor : (2^(759-1)-1).gcd (759-1).fib *
      (2^(759-1)-1).gcd (759+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*759) hlarge
  · exact (by decide +kernel : ¬ Odd (760:ℕ)) hkodd
  · have hfactor : (2^(761-1)-1).gcd (761-1).fib *
      (2^(761-1)-1).gcd (761+1).fib = 3^1 * (5^1 * (11^1 * (41^1 * (191^1 * (761^1 * (2281^1)))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*761) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*761) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*761) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*761 ≡ 2 [MOD 5] ∨ 41*761 ≡ 3 [MOD 5])) hmod
    · have ep : p = 191 := (Nat.prime_dvd_prime_iff_eq hp prime_191).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (191*761 ≡ 2 [MOD 5] ∨ 191*761 ≡ 3 [MOD 5])) hmod
    · have ep : p = 761 := (Nat.prime_dvd_prime_iff_eq hp prime_761).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 761 761) hcop
    · have ep : p = 2281 := (Nat.prime_dvd_prime_iff_eq hp prime_2281).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (2281*761 ≡ 2 [MOD 5] ∨ 2281*761 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (762:ℕ)) hkodd
  · have hfactor : (2^(763-1)-1).gcd (763-1).fib *
      (2^(763-1)-1).gcd (763+1).fib = 3^1 * (3049^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*763) hlarge
    · have ep : p = 3049 := (Nat.prime_dvd_prime_iff_eq hp prime_3049).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^36 ≡ 1 [MOD 763] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((3049*763-1)%36) ≡ 1 [MOD 763] := by decide +kernel
      exact hfail ((pow_index_mod (n := 3049*763-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (764:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (765:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (766:ℕ)) hkodd
  · have hfactor : (2^(767-1)-1).gcd (767-1).fib *
      (2^(767-1)-1).gcd (767+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*767) hlarge

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_768 {k p : ℕ} (hlo : 768 ≤ k) (hhi : k ≤ 799)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (768:ℕ)) hkodd
  · have hfactor : (2^(769-1)-1).gcd (769-1).fib *
      (2^(769-1)-1).gcd (769+1).fib = 3^2 * (5^1 * (7^1 * (13^1 * (769^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*769) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*769) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*769) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 13*769) hlarge
    · have ep : p = 769 := (Nat.prime_dvd_prime_iff_eq hp prime_769).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 769 769) hcop
  · exact (by decide +kernel : ¬ Odd (770:ℕ)) hkodd
  · have hfactor : (2^(771-1)-1).gcd (771-1).fib *
      (2^(771-1)-1).gcd (771+1).fib = 3^1 * (11^2 * (71^1 * (89^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*771) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*771) hlarge
    · have ep : p = 71 := (Nat.prime_dvd_prime_iff_eq hp prime_71).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (71*771 ≡ 2 [MOD 5] ∨ 71*771 ≡ 3 [MOD 5])) hmod
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (89*771 ≡ 2 [MOD 5] ∨ 89*771 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (772:ℕ)) hkodd
  · have hfactor : (2^(773-1)-1).gcd (773-1).fib *
      (2^(773-1)-1).gcd (773+1).fib = 3^1 * (773^1 * (3089^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*773) hlarge
    · have ep : p = 773 := (Nat.prime_dvd_prime_iff_eq hp prime_773).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 773 773) hcop
    · have ep : p = 3089 := (Nat.prime_dvd_prime_iff_eq hp prime_3089).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (1548:ℕ).fib ≡ 0 [MOD 773] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (1548+1:ℕ).fib ≡ 1 [MOD 773] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((3089*773+1)%1548).fib ≡ 0 [MOD 773] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (3089*773+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
  · exact (by decide +kernel : ¬ Odd (774:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (775:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (776:ℕ)) hkodd
  · have hfactor : (2^(777-1)-1).gcd (777-1).fib *
      (2^(777-1)-1).gcd (777+1).fib = 3^1 * (389^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*777) hlarge
    · have ep : p = 389 := (Nat.prime_dvd_prime_iff_eq hp prime_389).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^36 ≡ 1 [MOD 777] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((389*777-1)%36) ≡ 1 [MOD 777] := by decide +kernel
      exact hfail ((pow_index_mod (n := 389*777-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (778:ℕ)) hkodd
  · have hfactor : (2^(779-1)-1).gcd (779-1).fib *
      (2^(779-1)-1).gcd (779+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*779) hlarge
  · exact (by decide +kernel : ¬ Odd (780:ℕ)) hkodd
  · have hfactor : (2^(781-1)-1).gcd (781-1).fib *
      (2^(781-1)-1).gcd (781+1).fib = 3^2 * (5^1 * (11^1 * (31^1 * (41^1 * (61^1 * (79^1 * (131^1 * (521^1 * (2731^1 * (3121^1)))))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*781) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*781) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*781) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*781 ≡ 2 [MOD 5] ∨ 31*781 ≡ 3 [MOD 5])) hmod
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*781 ≡ 2 [MOD 5] ∨ 41*781 ≡ 3 [MOD 5])) hmod
    · have ep : p = 61 := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (61*781 ≡ 2 [MOD 5] ∨ 61*781 ≡ 3 [MOD 5])) hmod
    · have ep : p = 79 := (Nat.prime_dvd_prime_iff_eq hp prime_79).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (79*781 ≡ 2 [MOD 5] ∨ 79*781 ≡ 3 [MOD 5])) hmod
    · have ep : p = 131 := (Nat.prime_dvd_prime_iff_eq hp prime_131).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (131*781 ≡ 2 [MOD 5] ∨ 131*781 ≡ 3 [MOD 5])) hmod
    · have ep : p = 521 := (Nat.prime_dvd_prime_iff_eq hp prime_521).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (521*781 ≡ 2 [MOD 5] ∨ 521*781 ≡ 3 [MOD 5])) hmod
    · have ep : p = 2731 := (Nat.prime_dvd_prime_iff_eq hp prime_2731).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (2731*781 ≡ 2 [MOD 5] ∨ 2731*781 ≡ 3 [MOD 5])) hmod
    · have ep : p = 3121 := (Nat.prime_dvd_prime_iff_eq hp prime_3121).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (3121*781 ≡ 2 [MOD 5] ∨ 3121*781 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (782:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (783:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (784:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (785:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (786:ℕ)) hkodd
  · have hfactor : (2^(787-1)-1).gcd (787-1).fib *
      (2^(787-1)-1).gcd (787+1).fib = 3^1 * (787^1 * (1049^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*787) hlarge
    · have ep : p = 787 := (Nat.prime_dvd_prime_iff_eq hp prime_787).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 787 787) hcop
    · have ep : p = 1049 := (Nat.prime_dvd_prime_iff_eq hp prime_1049).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^786 ≡ 1 [MOD 787] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((1049*787-1)%786) ≡ 1 [MOD 787] := by decide +kernel
      exact hfail ((pow_index_mod (n := 1049*787-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (788:ℕ)) hkodd
  · have hfactor : (2^(789-1)-1).gcd (789-1).fib *
      (2^(789-1)-1).gcd (789+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*789) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*789) hlarge
  · exact (by decide +kernel : ¬ Odd (790:ℕ)) hkodd
  · have hfactor : (2^(791-1)-1).gcd (791-1).fib *
      (2^(791-1)-1).gcd (791+1).fib = 3^1 * (11^1 * (12641^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*791) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*791) hlarge
    · have ep : p = 12641 := (Nat.prime_dvd_prime_iff_eq hp prime_12641).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (12641*791 ≡ 2 [MOD 5] ∨ 12641*791 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (792:ℕ)) hkodd
  · have hfactor : (2^(793-1)-1).gcd (793-1).fib *
      (2^(793-1)-1).gcd (793+1).fib = 3^3 * (7^1 * (17^1 * (19^1 * (23^1 * (89^1 * (199^1)))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*793) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*793) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (17*793 ≡ 2 [MOD 5] ∨ 17*793 ≡ 3 [MOD 5])) hmod
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^60 ≡ 1 [MOD 793] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((19*793-1)%60) ≡ 1 [MOD 793] := by decide +kernel
      exact hfail ((pow_index_mod (n := 19*793-1) hpow).symm.trans hfermat)
    · have ep : p = 23 := (Nat.prime_dvd_prime_iff_eq hp prime_23).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (23*793 ≡ 2 [MOD 5] ∨ 23*793 ≡ 3 [MOD 5])) hmod
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^60 ≡ 1 [MOD 793] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((89*793-1)%60) ≡ 1 [MOD 793] := by decide +kernel
      exact hfail ((pow_index_mod (n := 89*793-1) hpow).symm.trans hfermat)
    · have ep : p = 199 := (Nat.prime_dvd_prime_iff_eq hp prime_199).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^60 ≡ 1 [MOD 793] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((199*793-1)%60) ≡ 1 [MOD 793] := by decide +kernel
      exact hfail ((pow_index_mod (n := 199*793-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (794:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (795:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (796:ℕ)) hkodd
  · have hfactor : (2^(797-1)-1).gcd (797-1).fib *
      (2^(797-1)-1).gcd (797+1).fib = 3^1 * (797^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*797) hlarge
    · have ep : p = 797 := (Nat.prime_dvd_prime_iff_eq hp prime_797).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 797 797) hcop
  · exact (by decide +kernel : ¬ Odd (798:ℕ)) hkodd
  · have hfactor : (2^(799-1)-1).gcd (799-1).fib *
      (2^(799-1)-1).gcd (799+1).fib = 3^1 * (7^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*799) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*799) hlarge

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_800 {k p : ℕ} (hlo : 800 ≤ k) (hhi : k ≤ 831)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (800:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (801:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (802:ℕ)) hkodd
  · have hfactor : (2^(803-1)-1).gcd (803-1).fib *
      (2^(803-1)-1).gcd (803+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*803) hlarge
  · exact (by decide +kernel : ¬ Odd (804:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (805:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (806:ℕ)) hkodd
  · have hfactor : (2^(807-1)-1).gcd (807-1).fib *
      (2^(807-1)-1).gcd (807+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*807) hlarge
  · exact (by decide +kernel : ¬ Odd (808:ℕ)) hkodd
  · have hfactor : (2^(809-1)-1).gcd (809-1).fib *
      (2^(809-1)-1).gcd (809+1).fib = 3^1 * (5^1 * (17^1 * (809^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*809) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*809) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^404 ≡ 1 [MOD 809] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((17*809-1)%404) ≡ 1 [MOD 809] := by decide +kernel
      exact hfail ((pow_index_mod (n := 17*809-1) hpow).symm.trans hfermat)
    · have ep : p = 809 := (Nat.prime_dvd_prime_iff_eq hp prime_809).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 809 809) hcop
  · exact (by decide +kernel : ¬ Odd (810:ℕ)) hkodd
  · have hfactor : (2^(811-1)-1).gcd (811-1).fib *
      (2^(811-1)-1).gcd (811+1).fib = 3^1 * (11^1 * (19^1 * (31^1 * (271^1 * (811^1))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*811) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*811) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (19*811 ≡ 2 [MOD 5] ∨ 19*811 ≡ 3 [MOD 5])) hmod
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*811 ≡ 2 [MOD 5] ∨ 31*811 ≡ 3 [MOD 5])) hmod
    · have ep : p = 271 := (Nat.prime_dvd_prime_iff_eq hp prime_271).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (271*811 ≡ 2 [MOD 5] ∨ 271*811 ≡ 3 [MOD 5])) hmod
    · have ep : p = 811 := (Nat.prime_dvd_prime_iff_eq hp prime_811).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 811 811) hcop
  · exact (by decide +kernel : ¬ Odd (812:ℕ)) hkodd
  · have hfactor : (2^(813-1)-1).gcd (813-1).fib *
      (2^(813-1)-1).gcd (813+1).fib = 3^1 * (29^2 * (59^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*813) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^270 ≡ 1 [MOD 813] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((29*813-1)%270) ≡ 1 [MOD 813] := by decide +kernel
      exact hfail ((pow_index_mod (n := 29*813-1) hpow).symm.trans hfermat)
    · have ep : p = 59 := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^270 ≡ 1 [MOD 813] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((59*813-1)%270) ≡ 1 [MOD 813] := by decide +kernel
      exact hfail ((pow_index_mod (n := 59*813-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (814:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (815:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (816:ℕ)) hkodd
  · have hfactor : (2^(817-1)-1).gcd (817-1).fib *
      (2^(817-1)-1).gcd (817+1).fib = 3^2 * (7^1 * (409^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*817) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*817) hlarge
    · have ep : p = 409 := (Nat.prime_dvd_prime_iff_eq hp prime_409).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (792:ℕ).fib ≡ 0 [MOD 817] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (792+1:ℕ).fib ≡ 1 [MOD 817] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((409*817+1)%792).fib ≡ 0 [MOD 817] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (409*817+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
  · exact (by decide +kernel : ¬ Odd (818:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (819:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (820:ℕ)) hkodd
  · have hfactor : (2^(821-1)-1).gcd (821-1).fib *
      (2^(821-1)-1).gcd (821+1).fib = 3^1 * (5^1 * (11^1 * (41^2 * (821^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*821) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*821) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*821) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*821 ≡ 2 [MOD 5] ∨ 41*821 ≡ 3 [MOD 5])) hmod
    · have ep : p = 821 := (Nat.prime_dvd_prime_iff_eq hp prime_821).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 821 821) hcop
  · exact (by decide +kernel : ¬ Odd (822:ℕ)) hkodd
  · have hfactor : (2^(823-1)-1).gcd (823-1).fib *
      (2^(823-1)-1).gcd (823+1).fib = 3^1 * (7^1 * (823^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*823) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*823) hlarge
    · have ep : p = 823 := (Nat.prime_dvd_prime_iff_eq hp prime_823).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 823 823) hcop
  · exact (by decide +kernel : ¬ Odd (824:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (825:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (826:ℕ)) hkodd
  · have hfactor : (2^(827-1)-1).gcd (827-1).fib *
      (2^(827-1)-1).gcd (827+1).fib = 3^1 * (827^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*827) hlarge
    · have ep : p = 827 := (Nat.prime_dvd_prime_iff_eq hp prime_827).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 827 827) hcop
  · exact (by decide +kernel : ¬ Odd (828:ℕ)) hkodd
  · have hfactor : (2^(829-1)-1).gcd (829-1).fib *
      (2^(829-1)-1).gcd (829+1).fib = 3^3 * (5^1 * (19^1 * (139^1 * (829^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*829) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*829) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (19*829 ≡ 2 [MOD 5] ∨ 19*829 ≡ 3 [MOD 5])) hmod
    · have ep : p = 139 := (Nat.prime_dvd_prime_iff_eq hp prime_139).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (139*829 ≡ 2 [MOD 5] ∨ 139*829 ≡ 3 [MOD 5])) hmod
    · have ep : p = 829 := (Nat.prime_dvd_prime_iff_eq hp prime_829).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 829 829) hcop
  · exact (by decide +kernel : ¬ Odd (830:ℕ)) hkodd
  · have hfactor : (2^(831-1)-1).gcd (831-1).fib *
      (2^(831-1)-1).gcd (831+1).fib = 3^1 * (11^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*831) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*831) hlarge

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_832 {k p : ℕ} (hlo : 832 ≤ k) (hhi : k ≤ 863)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (832:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (833:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (834:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (835:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (836:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (837:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (838:ℕ)) hkodd
  · have hfactor : (2^(839-1)-1).gcd (839-1).fib *
      (2^(839-1)-1).gcd (839+1).fib = 3^1 * (839^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*839) hlarge
    · have ep : p = 839 := (Nat.prime_dvd_prime_iff_eq hp prime_839).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 839 839) hcop
  · exact (by decide +kernel : ¬ Odd (840:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (841:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (842:ℕ)) hkodd
  · have hfactor : (2^(843-1)-1).gcd (843-1).fib *
      (2^(843-1)-1).gcd (843+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*843) hlarge
  · exact (by decide +kernel : ¬ Odd (844:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (845:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (846:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (847:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (848:ℕ)) hkodd
  · have hfactor : (2^(849-1)-1).gcd (849-1).fib *
      (2^(849-1)-1).gcd (849+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*849) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*849) hlarge
  · exact (by decide +kernel : ¬ Odd (850:ℕ)) hkodd
  · have hfactor : (2^(851-1)-1).gcd (851-1).fib *
      (2^(851-1)-1).gcd (851+1).fib = 3^1 * (11^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*851) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*851) hlarge
  · exact (by decide +kernel : ¬ Odd (852:ℕ)) hkodd
  · have hfactor : (2^(853-1)-1).gcd (853-1).fib *
      (2^(853-1)-1).gcd (853+1).fib = 3^2 * (13^1 * (569^1 * (853^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*853) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (13*853 ≡ 2 [MOD 5] ∨ 13*853 ≡ 3 [MOD 5])) hmod
    · have ep : p = 569 := (Nat.prime_dvd_prime_iff_eq hp prime_569).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^852 ≡ 1 [MOD 853] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((569*853-1)%852) ≡ 1 [MOD 853] := by decide +kernel
      exact hfail ((pow_index_mod (n := 569*853-1) hpow).symm.trans hfermat)
    · have ep : p = 853 := (Nat.prime_dvd_prime_iff_eq hp prime_853).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 853 853) hcop
  · exact (by decide +kernel : ¬ Odd (854:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (855:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (856:ℕ)) hkodd
  · have hfactor : (2^(857-1)-1).gcd (857-1).fib *
      (2^(857-1)-1).gcd (857+1).fib = 3^1 * (857^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*857) hlarge
    · have ep : p = 857 := (Nat.prime_dvd_prime_iff_eq hp prime_857).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 857 857) hcop
  · exact (by decide +kernel : ¬ Odd (858:ℕ)) hkodd
  · have hfactor : (2^(859-1)-1).gcd (859-1).fib *
      (2^(859-1)-1).gcd (859+1).fib = 3^1 * (79^1 * (89^1 * (859^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*859) hlarge
    · have ep : p = 79 := (Nat.prime_dvd_prime_iff_eq hp prime_79).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (79*859 ≡ 2 [MOD 5] ∨ 79*859 ≡ 3 [MOD 5])) hmod
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (89*859 ≡ 2 [MOD 5] ∨ 89*859 ≡ 3 [MOD 5])) hmod
    · have ep : p = 859 := (Nat.prime_dvd_prime_iff_eq hp prime_859).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 859 859) hcop
  · exact (by decide +kernel : ¬ Odd (860:ℕ)) hkodd
  · have hfactor : (2^(861-1)-1).gcd (861-1).fib *
      (2^(861-1)-1).gcd (861+1).fib = 3^1 * (5^1 * (11^1 * (41^1 * (431^1 * (1721^1))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*861) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*861) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*861) hlarge
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 41 861) hcop
    · have ep : p = 431 := (Nat.prime_dvd_prime_iff_eq hp prime_431).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (431*861 ≡ 2 [MOD 5] ∨ 431*861 ≡ 3 [MOD 5])) hmod
    · have ep : p = 1721 := (Nat.prime_dvd_prime_iff_eq hp prime_1721).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (1721*861 ≡ 2 [MOD 5] ∨ 1721*861 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (862:ℕ)) hkodd
  · have hfactor : (2^(863-1)-1).gcd (863-1).fib *
      (2^(863-1)-1).gcd (863+1).fib = 3^1 * (863^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*863) hlarge
    · have ep : p = 863 := (Nat.prime_dvd_prime_iff_eq hp prime_863).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 863 863) hcop

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_864 {k p : ℕ} (hlo : 864 ≤ k) (hhi : k ≤ 895)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (864:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (865:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (866:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (867:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (868:ℕ)) hkodd
  · have hfactor : (2^(869-1)-1).gcd (869-1).fib *
      (2^(869-1)-1).gcd (869+1).fib = 3^1 * (5^1 * (29^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*869) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*869) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (29*869 ≡ 2 [MOD 5] ∨ 29*869 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (870:ℕ)) hkodd
  · have hfactor : (2^(871-1)-1).gcd (871-1).fib *
      (2^(871-1)-1).gcd (871+1).fib = 3^1 * (7^1 * (11^1 * (31^1 * (59^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*871) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*871) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*871) hlarge
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*871 ≡ 2 [MOD 5] ∨ 31*871 ≡ 3 [MOD 5])) hmod
    · have ep : p = 59 := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (59*871 ≡ 2 [MOD 5] ∨ 59*871 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (872:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (873:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (874:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (875:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (876:ℕ)) hkodd
  · have hfactor : (2^(877-1)-1).gcd (877-1).fib *
      (2^(877-1)-1).gcd (877+1).fib = 3^2 * (439^1 * (877^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*877) hlarge
    · have ep : p = 439 := (Nat.prime_dvd_prime_iff_eq hp prime_439).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^876 ≡ 1 [MOD 877] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((439*877-1)%876) ≡ 1 [MOD 877] := by decide +kernel
      exact hfail ((pow_index_mod (n := 439*877-1) hpow).symm.trans hfermat)
    · have ep : p = 877 := (Nat.prime_dvd_prime_iff_eq hp prime_877).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 877 877) hcop
  · exact (by decide +kernel : ¬ Odd (878:ℕ)) hkodd
  · have hfactor : (2^(879-1)-1).gcd (879-1).fib *
      (2^(879-1)-1).gcd (879+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*879) hlarge
  · exact (by decide +kernel : ¬ Odd (880:ℕ)) hkodd
  · have hfactor : (2^(881-1)-1).gcd (881-1).fib *
      (2^(881-1)-1).gcd (881+1).fib = 3^1 * (5^1 * (11^2 * (17^1 * (41^1 * (89^1 * (881^1)))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*881) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*881) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*881) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^55 ≡ 1 [MOD 881] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((17*881-1)%55) ≡ 1 [MOD 881] := by decide +kernel
      exact hfail ((pow_index_mod (n := 17*881-1) hpow).symm.trans hfermat)
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*881 ≡ 2 [MOD 5] ∨ 41*881 ≡ 3 [MOD 5])) hmod
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (89*881 ≡ 2 [MOD 5] ∨ 89*881 ≡ 3 [MOD 5])) hmod
    · have ep : p = 881 := (Nat.prime_dvd_prime_iff_eq hp prime_881).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 881 881) hcop
  · exact (by decide +kernel : ¬ Odd (882:ℕ)) hkodd
  · have hfactor : (2^(883-1)-1).gcd (883-1).fib *
      (2^(883-1)-1).gcd (883+1).fib = 3^1 * (19^1 * (883^1 * (3529^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*883) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^882 ≡ 1 [MOD 883] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((19*883-1)%882) ≡ 1 [MOD 883] := by decide +kernel
      exact hfail ((pow_index_mod (n := 19*883-1) hpow).symm.trans hfermat)
    · have ep : p = 883 := (Nat.prime_dvd_prime_iff_eq hp prime_883).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 883 883) hcop
    · have ep : p = 3529 := (Nat.prime_dvd_prime_iff_eq hp prime_3529).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (1768:ℕ).fib ≡ 0 [MOD 883] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (1768+1:ℕ).fib ≡ 1 [MOD 883] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((3529*883+1)%1768).fib ≡ 0 [MOD 883] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (3529*883+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
  · exact (by decide +kernel : ¬ Odd (884:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (885:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (886:ℕ)) hkodd
  · have hfactor : (2^(887-1)-1).gcd (887-1).fib *
      (2^(887-1)-1).gcd (887+1).fib = 3^1 * (887^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*887) hlarge
    · have ep : p = 887 := (Nat.prime_dvd_prime_iff_eq hp prime_887).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 887 887) hcop
  · exact (by decide +kernel : ¬ Odd (888:ℕ)) hkodd
  · have hfactor : (2^(889-1)-1).gcd (889-1).fib *
      (2^(889-1)-1).gcd (889+1).fib = 3^2 * (5^1 * (7^1 * (149^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*889) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*889) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*889) hlarge
    · have ep : p = 149 := (Nat.prime_dvd_prime_iff_eq hp prime_149).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (149*889 ≡ 2 [MOD 5] ∨ 149*889 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (890:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (891:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (892:ℕ)) hkodd
  · have hfactor : (2^(893-1)-1).gcd (893-1).fib *
      (2^(893-1)-1).gcd (893+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*893) hlarge
  · exact (by decide +kernel : ¬ Odd (894:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (895:ℕ)%5=0)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_896 {k p : ℕ} (hlo : 896 ≤ k) (hhi : k ≤ 927)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (896:ℕ)) hkodd
  · have hfactor : (2^(897-1)-1).gcd (897-1).fib *
      (2^(897-1)-1).gcd (897+1).fib = 3^1 * (29^1 * (127^1 * (449^1 * (2689^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*897) hlarge
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^132 ≡ 1 [MOD 897] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((29*897-1)%132) ≡ 1 [MOD 897] := by decide +kernel
      exact hfail ((pow_index_mod (n := 29*897-1) hpow).symm.trans hfermat)
    · have ep : p = 127 := (Nat.prime_dvd_prime_iff_eq hp prime_127).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (127*897 ≡ 2 [MOD 5] ∨ 127*897 ≡ 3 [MOD 5])) hmod
    · have ep : p = 449 := (Nat.prime_dvd_prime_iff_eq hp prime_449).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^132 ≡ 1 [MOD 897] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((449*897-1)%132) ≡ 1 [MOD 897] := by decide +kernel
      exact hfail ((pow_index_mod (n := 449*897-1) hpow).symm.trans hfermat)
    · have ep : p = 2689 := (Nat.prime_dvd_prime_iff_eq hp prime_2689).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^132 ≡ 1 [MOD 897] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((2689*897-1)%132) ≡ 1 [MOD 897] := by decide +kernel
      exact hfail ((pow_index_mod (n := 2689*897-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (898:ℕ)) hkodd
  · have hfactor : (2^(899-1)-1).gcd (899-1).fib *
      (2^(899-1)-1).gcd (899+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*899) hlarge
  · exact (by decide +kernel : ¬ Odd (900:ℕ)) hkodd
  · have hfactor : (2^(901-1)-1).gcd (901-1).fib *
      (2^(901-1)-1).gcd (901+1).fib = 3^3 * (5^2 * (11^1 * (19^1 * (31^1 * (41^1 * (61^1 * (101^1 * (151^1 * (181^1 * (601^1 * (1801^1))))))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*901) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*901) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 11*901) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (19*901 ≡ 2 [MOD 5] ∨ 19*901 ≡ 3 [MOD 5])) hmod
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*901 ≡ 2 [MOD 5] ∨ 31*901 ≡ 3 [MOD 5])) hmod
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*901 ≡ 2 [MOD 5] ∨ 41*901 ≡ 3 [MOD 5])) hmod
    · have ep : p = 61 := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (61*901 ≡ 2 [MOD 5] ∨ 61*901 ≡ 3 [MOD 5])) hmod
    · have ep : p = 101 := (Nat.prime_dvd_prime_iff_eq hp prime_101).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (101*901 ≡ 2 [MOD 5] ∨ 101*901 ≡ 3 [MOD 5])) hmod
    · have ep : p = 151 := (Nat.prime_dvd_prime_iff_eq hp prime_151).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (151*901 ≡ 2 [MOD 5] ∨ 151*901 ≡ 3 [MOD 5])) hmod
    · have ep : p = 181 := (Nat.prime_dvd_prime_iff_eq hp prime_181).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (181*901 ≡ 2 [MOD 5] ∨ 181*901 ≡ 3 [MOD 5])) hmod
    · have ep : p = 601 := (Nat.prime_dvd_prime_iff_eq hp prime_601).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (601*901 ≡ 2 [MOD 5] ∨ 601*901 ≡ 3 [MOD 5])) hmod
    · have ep : p = 1801 := (Nat.prime_dvd_prime_iff_eq hp prime_1801).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (1801*901 ≡ 2 [MOD 5] ∨ 1801*901 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (902:ℕ)) hkodd
  · have hfactor : (2^(903-1)-1).gcd (903-1).fib *
      (2^(903-1)-1).gcd (903+1).fib = 3^1 * (89^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*903) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^42 ≡ 1 [MOD 903] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((89*903-1)%42) ≡ 1 [MOD 903] := by decide +kernel
      exact hfail ((pow_index_mod (n := 89*903-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (904:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (905:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (906:ℕ)) hkodd
  · have hfactor : (2^(907-1)-1).gcd (907-1).fib *
      (2^(907-1)-1).gcd (907+1).fib = 3^1 * (907^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*907) hlarge
    · have ep : p = 907 := (Nat.prime_dvd_prime_iff_eq hp prime_907).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 907 907) hcop
  · exact (by decide +kernel : ¬ Odd (908:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (909:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (910:ℕ)) hkodd
  · have hfactor : (2^(911-1)-1).gcd (911-1).fib *
      (2^(911-1)-1).gcd (911+1).fib = 3^1 * (11^1 * (71^1 * (131^1 * (911^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*911) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (11*911 ≡ 2 [MOD 5] ∨ 11*911 ≡ 3 [MOD 5])) hmod
    · have ep : p = 71 := (Nat.prime_dvd_prime_iff_eq hp prime_71).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (71*911 ≡ 2 [MOD 5] ∨ 71*911 ≡ 3 [MOD 5])) hmod
    · have ep : p = 131 := (Nat.prime_dvd_prime_iff_eq hp prime_131).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (131*911 ≡ 2 [MOD 5] ∨ 131*911 ≡ 3 [MOD 5])) hmod
    · have ep : p = 911 := (Nat.prime_dvd_prime_iff_eq hp prime_911).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 911 911) hcop
  · exact (by decide +kernel : ¬ Odd (912:ℕ)) hkodd
  · have hfactor : (2^(913-1)-1).gcd (913-1).fib *
      (2^(913-1)-1).gcd (913+1).fib = 3^2 * (7^1 * (229^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*913) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*913) hlarge
    · have ep : p = 229 := (Nat.prime_dvd_prime_iff_eq hp prime_229).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^410 ≡ 1 [MOD 913] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((229*913-1)%410) ≡ 1 [MOD 913] := by decide +kernel
      exact hfail ((pow_index_mod (n := 229*913-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (914:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (915:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (916:ℕ)) hkodd
  · have hfactor : (2^(917-1)-1).gcd (917-1).fib *
      (2^(917-1)-1).gcd (917+1).fib = 3^1 * (2749^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*917) hlarge
    · have ep : p = 2749 := (Nat.prime_dvd_prime_iff_eq hp prime_2749).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^390 ≡ 1 [MOD 917] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((2749*917-1)%390) ≡ 1 [MOD 917] := by decide +kernel
      exact hfail ((pow_index_mod (n := 2749*917-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (918:ℕ)) hkodd
  · have hfactor : (2^(919-1)-1).gcd (919-1).fib *
      (2^(919-1)-1).gcd (919+1).fib = 3^1 * (7^1 * (19^1 * (919^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*919) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*919) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (19*919 ≡ 2 [MOD 5] ∨ 19*919 ≡ 3 [MOD 5])) hmod
    · have ep : p = 919 := (Nat.prime_dvd_prime_iff_eq hp prime_919).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 919 919) hcop
  · exact (by decide +kernel : ¬ Odd (920:ℕ)) hkodd
  · have hfactor : (2^(921-1)-1).gcd (921-1).fib *
      (2^(921-1)-1).gcd (921+1).fib = 3^1 * (5^1 * (11^1 * (41^1 * (461^1 * (5981^1))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*921) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*921) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (11*921 ≡ 2 [MOD 5] ∨ 11*921 ≡ 3 [MOD 5])) hmod
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*921 ≡ 2 [MOD 5] ∨ 41*921 ≡ 3 [MOD 5])) hmod
    · have ep : p = 461 := (Nat.prime_dvd_prime_iff_eq hp prime_461).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (461*921 ≡ 2 [MOD 5] ∨ 461*921 ≡ 3 [MOD 5])) hmod
    · have ep : p = 5981 := (Nat.prime_dvd_prime_iff_eq hp prime_5981).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (5981*921 ≡ 2 [MOD 5] ∨ 5981*921 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (922:ℕ)) hkodd
  · have hfactor : (2^(923-1)-1).gcd (923-1).fib *
      (2^(923-1)-1).gcd (923+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*923) hlarge
  · exact (by decide +kernel : ¬ Odd (924:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (925:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (926:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (927:ℕ)) hsq

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_928 {k p : ℕ} (hlo : 928 ≤ k) (hhi : k ≤ 959)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (928:ℕ)) hkodd
  · have hfactor : (2^(929-1)-1).gcd (929-1).fib *
      (2^(929-1)-1).gcd (929+1).fib = 3^1 * (5^1 * (59^1 * (929^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*929) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*929) hlarge
    · have ep : p = 59 := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (59*929 ≡ 2 [MOD 5] ∨ 59*929 ≡ 3 [MOD 5])) hmod
    · have ep : p = 929 := (Nat.prime_dvd_prime_iff_eq hp prime_929).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 929 929) hcop
  · exact (by decide +kernel : ¬ Odd (930:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (931:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (932:ℕ)) hkodd
  · have hfactor : (2^(933-1)-1).gcd (933-1).fib *
      (2^(933-1)-1).gcd (933+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*933) hlarge
  · exact (by decide +kernel : ¬ Odd (934:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (935:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (936:ℕ)) hkodd
  · have hfactor : (2^(937-1)-1).gcd (937-1).fib *
      (2^(937-1)-1).gcd (937+1).fib = 3^3 * (7^1 * (13^1 * (17^1 * (19^1 * (79^1 * (937^1 * (1249^1))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*937) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*937) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (13*937 ≡ 2 [MOD 5] ∨ 13*937 ≡ 3 [MOD 5])) hmod
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (17*937 ≡ 2 [MOD 5] ∨ 17*937 ≡ 3 [MOD 5])) hmod
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^117 ≡ 1 [MOD 937] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((19*937-1)%117) ≡ 1 [MOD 937] := by decide +kernel
      exact hfail ((pow_index_mod (n := 19*937-1) hpow).symm.trans hfermat)
    · have ep : p = 79 := (Nat.prime_dvd_prime_iff_eq hp prime_79).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^117 ≡ 1 [MOD 937] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((79*937-1)%117) ≡ 1 [MOD 937] := by decide +kernel
      exact hfail ((pow_index_mod (n := 79*937-1) hpow).symm.trans hfermat)
    · have ep : p = 937 := (Nat.prime_dvd_prime_iff_eq hp prime_937).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 937 937) hcop
    · have ep : p = 1249 := (Nat.prime_dvd_prime_iff_eq hp prime_1249).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^117 ≡ 1 [MOD 937] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((1249*937-1)%117) ≡ 1 [MOD 937] := by decide +kernel
      exact hfail ((pow_index_mod (n := 1249*937-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (938:ℕ)) hkodd
  · have hfactor : (2^(939-1)-1).gcd (939-1).fib *
      (2^(939-1)-1).gcd (939+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*939) hlarge
  · exact (by decide +kernel : ¬ Odd (940:ℕ)) hkodd
  · have hfactor : (2^(941-1)-1).gcd (941-1).fib *
      (2^(941-1)-1).gcd (941+1).fib = 3^1 * (5^1 * (11^1 * (41^1 * (941^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*941) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*941) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (11*941 ≡ 2 [MOD 5] ∨ 11*941 ≡ 3 [MOD 5])) hmod
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*941 ≡ 2 [MOD 5] ∨ 41*941 ≡ 3 [MOD 5])) hmod
    · have ep : p = 941 := (Nat.prime_dvd_prime_iff_eq hp prime_941).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 941 941) hcop
  · exact (by decide +kernel : ¬ Odd (942:ℕ)) hkodd
  · have hfactor : (2^(943-1)-1).gcd (943-1).fib *
      (2^(943-1)-1).gcd (943+1).fib = 3^1 * (7^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*943) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*943) hlarge
  · exact (by decide +kernel : ¬ Odd (944:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (945:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (946:ℕ)) hkodd
  · have hfactor : (2^(947-1)-1).gcd (947-1).fib *
      (2^(947-1)-1).gcd (947+1).fib = 3^1 * (89^1 * (947^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*947) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^946 ≡ 1 [MOD 947] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((89*947-1)%946) ≡ 1 [MOD 947] := by decide +kernel
      exact hfail ((pow_index_mod (n := 89*947-1) hpow).symm.trans hfermat)
    · have ep : p = 947 := (Nat.prime_dvd_prime_iff_eq hp prime_947).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 947 947) hcop
  · exact (by decide +kernel : ¬ Odd (948:ℕ)) hkodd
  · have hfactor : (2^(949-1)-1).gcd (949-1).fib *
      (2^(949-1)-1).gcd (949+1).fib = 3^2 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*949) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*949) hlarge
  · exact (by decide +kernel : ¬ Odd (950:ℕ)) hkodd
  · have hfactor : (2^(951-1)-1).gcd (951-1).fib *
      (2^(951-1)-1).gcd (951+1).fib = 3^1 * (11^1 * (191^1 * (4751^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*951) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (11*951 ≡ 2 [MOD 5] ∨ 11*951 ≡ 3 [MOD 5])) hmod
    · have ep : p = 191 := (Nat.prime_dvd_prime_iff_eq hp prime_191).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (191*951 ≡ 2 [MOD 5] ∨ 191*951 ≡ 3 [MOD 5])) hmod
    · have ep : p = 4751 := (Nat.prime_dvd_prime_iff_eq hp prime_4751).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (4751*951 ≡ 2 [MOD 5] ∨ 4751*951 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (952:ℕ)) hkodd
  · have hfactor : (2^(953-1)-1).gcd (953-1).fib *
      (2^(953-1)-1).gcd (953+1).fib = 3^1 * (17^1 * (29^1 * (239^1 * (953^1)))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*953) hlarge
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (17*953 ≡ 2 [MOD 5] ∨ 17*953 ≡ 3 [MOD 5])) hmod
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^68 ≡ 1 [MOD 953] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((29*953-1)%68) ≡ 1 [MOD 953] := by decide +kernel
      exact hfail ((pow_index_mod (n := 29*953-1) hpow).symm.trans hfermat)
    · have ep : p = 239 := (Nat.prime_dvd_prime_iff_eq hp prime_239).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^68 ≡ 1 [MOD 953] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((239*953-1)%68) ≡ 1 [MOD 953] := by decide +kernel
      exact hfail ((pow_index_mod (n := 239*953-1) hpow).symm.trans hfermat)
    · have ep : p = 953 := (Nat.prime_dvd_prime_iff_eq hp prime_953).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 953 953) hcop
  · exact (by decide +kernel : ¬ Odd (954:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (955:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (956:ℕ)) hkodd
  · have hfactor : (2^(957-1)-1).gcd (957-1).fib *
      (2^(957-1)-1).gcd (957+1).fib = 3^1 * (479^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*957) hlarge
    · have ep : p = 479 := (Nat.prime_dvd_prime_iff_eq hp prime_479).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^140 ≡ 1 [MOD 957] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((479*957-1)%140) ≡ 1 [MOD 957] := by decide +kernel
      exact hfail ((pow_index_mod (n := 479*957-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (958:ℕ)) hkodd
  · have hfactor : (2^(959-1)-1).gcd (959-1).fib *
      (2^(959-1)-1).gcd (959+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*959) hlarge

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_960 {k p : ℕ} (hlo : 960 ≤ k) (hhi : k ≤ 991)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (960:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (961:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (962:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (963:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (964:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (965:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (966:ℕ)) hkodd
  · have hfactor : (2^(967-1)-1).gcd (967-1).fib *
      (2^(967-1)-1).gcd (967+1).fib = 3^1 * (7^1 * (43^1 * (139^1 * (967^1 * (1289^1))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*967) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*967) hlarge
    · have ep : p = 43 := (Nat.prime_dvd_prime_iff_eq hp prime_43).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (43*967 ≡ 2 [MOD 5] ∨ 43*967 ≡ 3 [MOD 5])) hmod
    · have ep : p = 139 := (Nat.prime_dvd_prime_iff_eq hp prime_139).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^483 ≡ 1 [MOD 967] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((139*967-1)%483) ≡ 1 [MOD 967] := by decide +kernel
      exact hfail ((pow_index_mod (n := 139*967-1) hpow).symm.trans hfermat)
    · have ep : p = 967 := (Nat.prime_dvd_prime_iff_eq hp prime_967).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 967 967) hcop
    · have ep : p = 1289 := (Nat.prime_dvd_prime_iff_eq hp prime_1289).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^483 ≡ 1 [MOD 967] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((1289*967-1)%483) ≡ 1 [MOD 967] := by decide +kernel
      exact hfail ((pow_index_mod (n := 1289*967-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (968:ℕ)) hkodd
  · have hfactor : (2^(969-1)-1).gcd (969-1).fib *
      (2^(969-1)-1).gcd (969+1).fib = 3^1 * (5^1 * (89^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*969) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*969) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (89*969 ≡ 2 [MOD 5] ∨ 89*969 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (970:ℕ)) hkodd
  · have hfactor : (2^(971-1)-1).gcd (971-1).fib *
      (2^(971-1)-1).gcd (971+1).fib = 3^1 * (11^1 * (971^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*971) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (11*971 ≡ 2 [MOD 5] ∨ 11*971 ≡ 3 [MOD 5])) hmod
    · have ep : p = 971 := (Nat.prime_dvd_prime_iff_eq hp prime_971).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 971 971) hcop
  · exact (by decide +kernel : ¬ Odd (972:ℕ)) hkodd
  · have hfactor : (2^(973-1)-1).gcd (973-1).fib *
      (2^(973-1)-1).gcd (973+1).fib = 3^6 * (19^1 * (109^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*973) hlarge
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^138 ≡ 1 [MOD 973] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((19*973-1)%138) ≡ 1 [MOD 973] := by decide +kernel
      exact hfail ((pow_index_mod (n := 19*973-1) hpow).symm.trans hfermat)
    · have ep : p = 109 := (Nat.prime_dvd_prime_iff_eq hp prime_109).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^138 ≡ 1 [MOD 973] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((109*973-1)%138) ≡ 1 [MOD 973] := by decide +kernel
      exact hfail ((pow_index_mod (n := 109*973-1) hpow).symm.trans hfermat)
  · exact (by decide +kernel : ¬ Odd (974:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (975:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (976:ℕ)) hkodd
  · have hfactor : (2^(977-1)-1).gcd (977-1).fib *
      (2^(977-1)-1).gcd (977+1).fib = 3^1 * (977^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*977) hlarge
    · have ep : p = 977 := (Nat.prime_dvd_prime_iff_eq hp prime_977).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 977 977) hcop
  · exact (by decide +kernel : ¬ Odd (978:ℕ)) hkodd
  · have hfactor : (2^(979-1)-1).gcd (979-1).fib *
      (2^(979-1)-1).gcd (979+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*979) hlarge
  · exact (by decide +kernel : ¬ Odd (980:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (981:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (982:ℕ)) hkodd
  · have hfactor : (2^(983-1)-1).gcd (983-1).fib *
      (2^(983-1)-1).gcd (983+1).fib = 3^1 * (983^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*983) hlarge
    · have ep : p = 983 := (Nat.prime_dvd_prime_iff_eq hp prime_983).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 983 983) hcop
  · exact (by decide +kernel : ¬ Odd (984:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (985:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (986:ℕ)) hkodd
  · have hfactor : (2^(987-1)-1).gcd (987-1).fib *
      (2^(987-1)-1).gcd (987+1).fib = 3^1 * (59^1 * (233^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*987) hlarge
    · have ep : p = 59 := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^138 ≡ 1 [MOD 987] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((59*987-1)%138) ≡ 1 [MOD 987] := by decide +kernel
      exact hfail ((pow_index_mod (n := 59*987-1) hpow).symm.trans hfermat)
    · have ep : p = 233 := (Nat.prime_dvd_prime_iff_eq hp prime_233).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (233*987 ≡ 2 [MOD 5] ∨ 233*987 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (988:ℕ)) hkodd
  · have hfactor : (2^(989-1)-1).gcd (989-1).fib *
      (2^(989-1)-1).gcd (989+1).fib = 3^1 * (5^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*989) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*989) hlarge
  · exact (by decide +kernel : ¬ Odd (990:ℕ)) hkodd
  · have hfactor : (2^(991-1)-1).gcd (991-1).fib *
      (2^(991-1)-1).gcd (991+1).fib = 3^1 * (7^1 * (11^2 * (19^1 * (31^1 * (89^1 * (199^1 * (331^1 * (991^1)))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*991) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*991) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (11*991 ≡ 2 [MOD 5] ∨ 11*991 ≡ 3 [MOD 5])) hmod
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (19*991 ≡ 2 [MOD 5] ∨ 19*991 ≡ 3 [MOD 5])) hmod
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*991 ≡ 2 [MOD 5] ∨ 31*991 ≡ 3 [MOD 5])) hmod
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (89*991 ≡ 2 [MOD 5] ∨ 89*991 ≡ 3 [MOD 5])) hmod
    · have ep : p = 199 := (Nat.prime_dvd_prime_iff_eq hp prime_199).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (199*991 ≡ 2 [MOD 5] ∨ 199*991 ≡ 3 [MOD 5])) hmod
    · have ep : p = 331 := (Nat.prime_dvd_prime_iff_eq hp prime_331).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (331*991 ≡ 2 [MOD 5] ∨ 331*991 ≡ 3 [MOD 5])) hmod
    · have ep : p = 991 := (Nat.prime_dvd_prime_iff_eq hp prime_991).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 991 991) hcop

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem cases_992 {k p : ℕ} (hlo : 992 ≤ k) (hhi : k ≤ 1024)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  interval_cases k
  · exact (by decide +kernel : ¬ Odd (992:ℕ)) hkodd
  · have hfactor : (2^(993-1)-1).gcd (993-1).fib *
      (2^(993-1)-1).gcd (993+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*993) hlarge
  · exact (by decide +kernel : ¬ Odd (994:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (995:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (996:ℕ)) hkodd
  · have hfactor : (2^(997-1)-1).gcd (997-1).fib *
      (2^(997-1)-1).gcd (997+1).fib = 3^2 * (499^1 * (997^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*997) hlarge
    · have ep : p = 499 := (Nat.prime_dvd_prime_iff_eq hp prime_499).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^332 ≡ 1 [MOD 997] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((499*997-1)%332) ≡ 1 [MOD 997] := by decide +kernel
      exact hfail ((pow_index_mod (n := 499*997-1) hpow).symm.trans hfermat)
    · have ep : p = 997 := (Nat.prime_dvd_prime_iff_eq hp prime_997).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 997 997) hcop
  · exact (by decide +kernel : ¬ Odd (998:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (999:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (1000:ℕ)) hkodd
  · have hfactor : (2^(1001-1)-1).gcd (1001-1).fib *
      (2^(1001-1)-1).gcd (1001+1).fib = 3^1 * (5^3 * (11^1 * (41^1 * (101^1 * (251^1 * (401^1 * (4001^1))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*1001) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*1001) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 11 1001) hcop
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*1001 ≡ 2 [MOD 5] ∨ 41*1001 ≡ 3 [MOD 5])) hmod
    · have ep : p = 101 := (Nat.prime_dvd_prime_iff_eq hp prime_101).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (101*1001 ≡ 2 [MOD 5] ∨ 101*1001 ≡ 3 [MOD 5])) hmod
    · have ep : p = 251 := (Nat.prime_dvd_prime_iff_eq hp prime_251).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (251*1001 ≡ 2 [MOD 5] ∨ 251*1001 ≡ 3 [MOD 5])) hmod
    · have ep : p = 401 := (Nat.prime_dvd_prime_iff_eq hp prime_401).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (401*1001 ≡ 2 [MOD 5] ∨ 401*1001 ≡ 3 [MOD 5])) hmod
    · have ep : p = 4001 := (Nat.prime_dvd_prime_iff_eq hp prime_4001).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (4001*1001 ≡ 2 [MOD 5] ∨ 4001*1001 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (1002:ℕ)) hkodd
  · have hfactor : (2^(1003-1)-1).gcd (1003-1).fib *
      (2^(1003-1)-1).gcd (1003+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*1003) hlarge
  · exact (by decide +kernel : ¬ Odd (1004:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (1005:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (1006:ℕ)) hkodd
  · have hfactor : (2^(1007-1)-1).gcd (1007-1).fib *
      (2^(1007-1)-1).gcd (1007+1).fib = 3^1 := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    exact (by decide +kernel : ¬ 10000 < 3*1007) hlarge
  · exact (by decide +kernel : ¬ Odd (1008:ℕ)) hkodd
  · have hfactor : (2^(1009-1)-1).gcd (1009-1).fib *
      (2^(1009-1)-1).gcd (1009+1).fib = 3^3 * (5^1 * (7^2 * (13^1 * (17^1 * (19^1 * (29^1 * (1009^1))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*1009) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*1009) hlarge
    · have ep : p = 7 := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 7*1009) hlarge
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^504 ≡ 1 [MOD 1009] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((13*1009-1)%504) ≡ 1 [MOD 1009] := by decide +kernel
      exact hfail ((pow_index_mod (n := 13*1009-1) hpow).symm.trans hfermat)
    · have ep : p = 17 := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^504 ≡ 1 [MOD 1009] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((17*1009-1)%504) ≡ 1 [MOD 1009] := by decide +kernel
      exact hfail ((pow_index_mod (n := 17*1009-1) hpow).symm.trans hfermat)
    · have ep : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (19*1009 ≡ 2 [MOD 5] ∨ 19*1009 ≡ 3 [MOD 5])) hmod
    · have ep : p = 29 := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (29*1009 ≡ 2 [MOD 5] ∨ 29*1009 ≡ 3 [MOD 5])) hmod
    · have ep : p = 1009 := (Nat.prime_dvd_prime_iff_eq hp prime_1009).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 1009 1009) hcop
  · exact (by decide +kernel : ¬ Odd (1010:ℕ)) hkodd
  · have hfactor : (2^(1011-1)-1).gcd (1011-1).fib *
      (2^(1011-1)-1).gcd (1011+1).fib = 3^1 * (11^1 * (8081^1)) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*1011) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (11*1011 ≡ 2 [MOD 5] ∨ 11*1011 ≡ 3 [MOD 5])) hmod
    · have ep : p = 8081 := (Nat.prime_dvd_prime_iff_eq hp prime_8081).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (8081*1011 ≡ 2 [MOD 5] ∨ 8081*1011 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (1012:ℕ)) hkodd
  · have hfactor : (2^(1013-1)-1).gcd (1013-1).fib *
      (2^(1013-1)-1).gcd (1013+1).fib = 3^1 * (89^1 * (1013^1 * (4049^1))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*1013) hlarge
    · have ep : p = 89 := (Nat.prime_dvd_prime_iff_eq hp prime_89).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^92 ≡ 1 [MOD 1013] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((89*1013-1)%92) ≡ 1 [MOD 1013] := by decide +kernel
      exact hfail ((pow_index_mod (n := 89*1013-1) hpow).symm.trans hfermat)
    · have ep : p = 1013 := (Nat.prime_dvd_prime_iff_eq hp prime_1013).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 1013 1013) hcop
    · have ep : p = 4049 := (Nat.prime_dvd_prime_iff_eq hp prime_4049).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hzero : (2028:ℕ).fib ≡ 0 [MOD 1013] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hone : (2028+1:ℕ).fib ≡ 1 [MOD 1013] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      have hfail : ¬ ((4049*1013+1)%2028).fib ≡ 0 [MOD 1013] := by
        simp only [Nat.fib_eq_fastFib]
        decide +kernel
      exact hfail ((fib_index_mod hzero hone (4049*1013+1)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hfib))
  · exact (by decide +kernel : ¬ Odd (1014:ℕ)) hkodd
  · exact hk5 (by decide +kernel : (1015:ℕ)%5=0)
  · exact (by decide +kernel : ¬ Odd (1016:ℕ)) hkodd
  · exact (by decide +kernel : ¬ Squarefree (1017:ℕ)) hsq
  · exact (by decide +kernel : ¬ Odd (1018:ℕ)) hkodd
  · have hfactor : (2^(1019-1)-1).gcd (1019-1).fib *
      (2^(1019-1)-1).gcd (1019+1).fib = 3^1 * (1019^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*1019) hlarge
    · have ep : p = 1019 := (Nat.prime_dvd_prime_iff_eq hp prime_1019).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 1019 1019) hcop
  · exact (by decide +kernel : ¬ Odd (1020:ℕ)) hkodd
  · have hfactor : (2^(1021-1)-1).gcd (1021-1).fib *
      (2^(1021-1)-1).gcd (1021+1).fib = 3^2 * (5^1 * (11^1 * (13^1 * (31^1 * (41^1 * (61^1 * (409^1 * (1021^1)))))))) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*1021) hlarge
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 5*1021) hlarge
    · have ep : p = 11 := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (11*1021 ≡ 2 [MOD 5] ∨ 11*1021 ≡ 3 [MOD 5])) hmod
    · have ep : p = 13 := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow h)
      subst p
      have hpow : (2:ℕ)^340 ≡ 1 [MOD 1021] := by decide +kernel
      have hfail : ¬ (2:ℕ)^((13*1021-1)%340) ≡ 1 [MOD 1021] := by decide +kernel
      exact hfail ((pow_index_mod (n := 13*1021-1) hpow).symm.trans hfermat)
    · have ep : p = 31 := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (31*1021 ≡ 2 [MOD 5] ∨ 31*1021 ≡ 3 [MOD 5])) hmod
    · have ep : p = 41 := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (41*1021 ≡ 2 [MOD 5] ∨ 41*1021 ≡ 3 [MOD 5])) hmod
    · have ep : p = 61 := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (61*1021 ≡ 2 [MOD 5] ∨ 61*1021 ≡ 3 [MOD 5])) hmod
    · have ep : p = 409 := (Nat.prime_dvd_prime_iff_eq hp prime_409).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (409*1021 ≡ 2 [MOD 5] ∨ 409*1021 ≡ 3 [MOD 5])) hmod
    · have ep : p = 1021 := (Nat.prime_dvd_prime_iff_eq hp prime_1021).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ Nat.Coprime 1021 1021) hcop
  · exact (by decide +kernel : ¬ Odd (1022:ℕ)) hkodd
  · have hfactor : (2^(1023-1)-1).gcd (1023-1).fib *
      (2^(1023-1)-1).gcd (1023+1).fib = 3^1 * (127^1) := by
      simp only [Nat.fib_eq_fastFib]
      decide +kernel
    have hdiv := hprime_divisor.elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    rw [hfactor] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with h | h
    · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ 10000 < 3*1023) hlarge
    · have ep : p = 127 := (Nat.prime_dvd_prime_iff_eq hp prime_127).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide +kernel : ¬ (127*1023 ≡ 2 [MOD 5] ∨ 127*1023 ≡ 3 [MOD 5])) hmod
  · exact (by decide +kernel : ¬ Odd (1024:ℕ)) hkodd

theorem excluded_cofactor {k p : ℕ} (hkbound : k ≤ 1024)
    (hkgt : 1 < k) (hkodd : Odd k) (hk5 : k%5 ≠ 0) (hsq : Squarefree k)
    (hp : p.Prime) (hcop : p.Coprime k) (hlarge : 10000 < p*k)
    (hmod : p*k ≡ 2 [MOD 5] ∨ p*k ≡ 3 [MOD 5])
    (hprime_divisor : p ∣ (2^(k-1)-1).gcd (k-1).fib ∨ p ∣ (2^(k-1)-1).gcd (k+1).fib)
    (hfermat : 2^(p*k-1) ≡ 1 [MOD k]) (hfib : k ∣ (p*k+1).fib) : False := by
  by_cases b0 : k ≤ 31
  · exact cases_0 (by omega) b0 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b32 : k ≤ 63
  · exact cases_32 (by omega) b32 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b64 : k ≤ 95
  · exact cases_64 (by omega) b64 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b96 : k ≤ 127
  · exact cases_96 (by omega) b96 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b128 : k ≤ 159
  · exact cases_128 (by omega) b128 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b160 : k ≤ 191
  · exact cases_160 (by omega) b160 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b192 : k ≤ 223
  · exact cases_192 (by omega) b192 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b224 : k ≤ 255
  · exact cases_224 (by omega) b224 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b256 : k ≤ 287
  · exact cases_256 (by omega) b256 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b288 : k ≤ 319
  · exact cases_288 (by omega) b288 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b320 : k ≤ 351
  · exact cases_320 (by omega) b320 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b352 : k ≤ 383
  · exact cases_352 (by omega) b352 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b384 : k ≤ 415
  · exact cases_384 (by omega) b384 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b416 : k ≤ 447
  · exact cases_416 (by omega) b416 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b448 : k ≤ 479
  · exact cases_448 (by omega) b448 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b480 : k ≤ 511
  · exact cases_480 (by omega) b480 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b512 : k ≤ 543
  · exact cases_512 (by omega) b512 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b544 : k ≤ 575
  · exact cases_544 (by omega) b544 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b576 : k ≤ 607
  · exact cases_576 (by omega) b576 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b608 : k ≤ 639
  · exact cases_608 (by omega) b608 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b640 : k ≤ 671
  · exact cases_640 (by omega) b640 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b672 : k ≤ 703
  · exact cases_672 (by omega) b672 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b704 : k ≤ 735
  · exact cases_704 (by omega) b704 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b736 : k ≤ 767
  · exact cases_736 (by omega) b736 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b768 : k ≤ 799
  · exact cases_768 (by omega) b768 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b800 : k ≤ 831
  · exact cases_800 (by omega) b800 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b832 : k ≤ 863
  · exact cases_832 (by omega) b832 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b864 : k ≤ 895
  · exact cases_864 (by omega) b864 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b896 : k ≤ 927
  · exact cases_896 (by omega) b896 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b928 : k ≤ 959
  · exact cases_928 (by omega) b928 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  by_cases b960 : k ≤ 991
  · exact cases_960 (by omega) b960 hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib
  exact cases_992 (by omega) hkbound hkgt hkodd hk5 hsq hp hcop hlarge hmod hprime_divisor hfermat hfib

end SelfridgeCofactor

namespace OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1

/-- Cofactors above 1024 whose prime-factor Fibonacci test uses p−1. -/
def H1 : Prop :=
  ∀ k p : ℕ, 1024 < k → Squarefree k → p.Prime → p.Coprime k →
    10000 < p * k → Odd (p * k) → (p * k ≡ 2 [MOD 5] ∨ p * k ≡ 3 [MOD 5]) →
    2 ^ (k - 1) ≡ 1 [MOD p] →
    p ∣ (p - 1).fib.gcd (k + 1).fib →
    2 ^ (p * k - 1) ≡ 1 [MOD k] → ¬ k ∣ (p * k + 1).fib

/-- Cofactors above 1024 whose prime-factor Fibonacci test uses p+1. -/
def H2 : Prop :=
  ∀ k p : ℕ, 1024 < k → Squarefree k → p.Prime → p.Coprime k →
    10000 < p * k → Odd (p * k) → (p * k ≡ 2 [MOD 5] ∨ p * k ≡ 3 [MOD 5]) →
    2 ^ (k - 1) ≡ 1 [MOD p] →
    p ∣ (p + 1).fib.gcd (k - 1).fib →
    2 ^ (p * k - 1) ≡ 1 [MOD k] → ¬ k ∣ (p * k + 1).fib

theorem main : H1 → H2 → OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1.H1 := by
  intro hminus hplus k p hk hsq hp hcop hlarge hodd hmod hpow hpfib hfermat
  by_cases hsmall : k ≤ 1024
  · intro hfib
    have hkodd : Odd k := by
      have hnodd := Nat.odd_iff.mp hodd
      apply Nat.odd_iff.mpr
      by_contra hne
      have hz : k % 2 = 0 := by omega
      simp [Nat.mul_mod, hz] at hnodd
    have hk5 : k % 5 ≠ 0 := by
      intro hzero
      have hnzero : (p*k)%5=0 := by rw [Nat.mul_mod, hzero, mul_zero, Nat.zero_mod]
      norm_num [Nat.ModEq, hnzero] at hmod
    exact SelfridgeCofactor.excluded_cofactor hsmall hk hkodd hk5 hsq hp hcop hlarge hmod
      (SelfridgeCofactor.possible_prime_divisor hpow hpfib) hfermat hfib
  · have htail : 1024 < k := lt_of_not_ge hsmall
    rcases hpfib with h | h
    · exact hminus k p htail hsq hp hcop hlarge hodd hmod hpow h hfermat
    · exact hplus k p htail hsq hp hcop hlarge hodd hmod hpow h hfermat

end OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1
