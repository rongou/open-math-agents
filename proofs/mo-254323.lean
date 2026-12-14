import OMAStatements.S_mo_254323
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-!
At n = 253 the divisor count is a multiple of 3, while the totient is not.
Witness from the MathOverflow discussion. This uses the certificate strategy
and mod-3 argument of @SeonIkJeon in pull request #209552.
-/

namespace OMA.MersenneTotient

/-- Certify primality from a list containing the prime divisors of `p - 1`. -/
theorem lucas (p : ℕ) (a : ZMod p) (L : List ℕ) (n : ℕ) (hL : ∀ q ∈ L, q.Prime)
    (hp : p - 1 ∣ L.prod ^ n) (h1 : a ^ (p - 1) = 1) (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1) :
    p.Prime :=
  lucas_primality p a h1 fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).1 (hq.dvd_of_dvd_pow (hd.trans hp))
    exact (Nat.prime_dvd_prime_iff_eq hq (hL r hr)).1 hqr ▸ h2 r hr

theorem largePrimes :
    Nat.Prime 4103188409 ∧ Nat.Prime 199957736328435366769577 ∧
      Nat.Prime 44667711762797798403039426178361 := by
  have p1 : Nat.Prime 148125737 := lucas _ 3 [2, 11, 29, 58043] 3 ?_ ?_ ?_ ?_
  have p2 : Nat.Prime 1042649473 := lucas _ 5 [2, 3, 19, 142907] 7 ?_ ?_ ?_ ?_
  have p3 : Nat.Prime 4103188409 := lucas _ 3 [2, 11, 17, 23, 37, 293] 3 ?_ ?_ ?_ ?_
  have p4 : Nat.Prime 187810636613 := lucas _ 2 [2, 19, 463, 5337349] 2 ?_ ?_ ?_ ?_
  refine ⟨p3, lucas _ 3 [2, 11, 23, 37, 14216929, 187810636613] 3 (by simp [p4]; norm_num) ?_ ?_ ?_,
    lucas _ 21 [2, 5, 11, 23, 251, 307, 370879, 148125737, 1042649473] 3
      (by simp [p1, p2]; norm_num) ?_ ?_ ?_⟩
  all_goals
    first
    | (reduce_mod_char; done)
    | (norm_num [List.prod_cons, List.prod_nil]; done)
    | (simp; done)
    | (intro q hq; fin_cases hq <;> norm_num <;> reduce_mod_char <;> decide)

theorem totientMulPrime (p m : ℕ) (hp : p.Prime) (h : ¬ p ∣ m) :
    (p * m).totient = (p - 1) * m.totient := by
  rw [Nat.totient_mul (hp.coprime_iff_not_dvd.2 h), Nat.totient_prime hp]

end OMA.MersenneTotient

open OMA.MersenneTotient in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254323.main) := by
  intro claim
  obtain ⟨p3, p5, p6⟩ := largePrimes
  let m : ℕ := 47 * (89 * (178481 * (4103188409 *
    (199957736328435366769577 * 44667711762797798403039426178361))))
  have e : 2 ^ 253 - 1 = 23 ^ 2 * m := by norm_num [m]
  have c : Nat.Coprime (23 ^ 2) m := by norm_num [m, Nat.Coprime]
  have p23 : Nat.Prime 23 := by norm_num
  have d : (23 ^ 2).divisors.card = 3 := by rw [Nat.divisors_prime_pow p23]; rfl
  have h := claim 253 (by norm_num)
  rw [e, c.card_divisors_mul, Nat.totient_mul c, d, Nat.totient_prime_pow_succ p23 1] at h
  dsimp only [m] at h
  rw [totientMulPrime 47 _ (by norm_num) (by norm_num),
    totientMulPrime 89 _ (by norm_num) (by norm_num),
    totientMulPrime 178481 _ (by norm_num) (by norm_num),
    totientMulPrime _ _ p3 (by norm_num), totientMulPrime _ _ p5 (by norm_num),
    Nat.totient_prime p6] at h
  have h3 : 3 ∣ _ := (Dvd.intro _ rfl).trans h
  norm_num at h3
