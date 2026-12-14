import OMAStatements.S_oeis_a246915
import Mathlib

/-!
A counterexample to the divisibility conjecture in OEIS A246915.
Credit: @PigeonLabs

The search started from 2^4 * 109 * 151 * 9043 * 9679. Its divisor sum
is prime to 3. For an odd prime q the equation 2*q + sigma(2*q) = 5*q + 3
recovers q = 4609952433353. The previous integer gives the same outer sum.
The verification below is independent of the search.
-/

namespace A246915Cert

open OMA.S_oeis_a246915

/-- Repeated squaring with a fixed recursion depth and an exact base case. -/
private def residue (a n : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a ^ e % n
  | j + 1, e => ((residue a n j (e / 2)) ^ 2 * a ^ (e % 2)) % n

private lemma residue_spec (a n j e : ℕ) : residue a n j e = a ^ e % n := by
  induction j generalizing e with
  | zero => rfl
  | succ j ih =>
    rw [residue, ih, ← Nat.mod_mul_mod ((a ^ (e / 2) % n) ^ 2) (a ^ (e % 2)) n,
      ← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add,
      show e / 2 * 2 + e % 2 = e by omega]

/-- Lucas test with the complete list of prime factors of n - 1. -/
private lemma lucas (n a : ℕ) (fs : List ℕ)
    (hn : 1 < n) (hprod : fs.prod = n - 1) (hf : ∀ p ∈ fs, Nat.Prime p)
    (hfull : residue a n 44 (n - 1) = 1)
    (hshort : fs.all (fun p => residue a n 44 ((n - 1) / p) != 1) = true) :
    Nat.Prime n := by
  have hpow (e : ℕ) : (a : ZMod n) ^ e = 1 ↔ residue a n 44 e = 1 := by
    rw [residue_spec, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq, Nat.mod_eq_of_lt hn]
  refine lucas_primality n (a : ZMod n) ((hpow _).mpr hfull) ?_
  intro p hp hd he
  rw [← hprod] at hd
  have hm : p ∈ fs :=
    mem_list_primes_of_dvd_prod hp.prime (fun r hr => (hf r hr).prime) hd
  have hne := List.all_eq_true.mp hshort p hm
  simp [(hpow _).mp he] at hne

private lemma primeA : Nat.Prime 47281563419 := by
  have h : Nat.Prime 66971053 := by
    refine lucas _ 2 [2, 2, 3, 3, 47, 39581] (by decide) (by decide) ?_
      (by decide +kernel) (by decide +kernel)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine lucas _ 2 [2, 353, 66971053] (by decide) (by decide) ?_
    (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Nat.prime_two
  · norm_num
  · exact h

private lemma primeB : Nat.Prime 4609952433353 := by
  have h : Nat.Prime 1159444777 := by
    refine lucas _ 5 [2, 2, 2, 3, 7, 43, 160499] (by decide) (by decide) ?_
      (by decide +kernel) (by decide +kernel)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine lucas _ 5 [2, 2, 2, 7, 71, 1159444777] (by decide) (by decide) ?_
    (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h | norm_num

private lemma mul {m n : ℕ} (h : Nat.Coprime m n) :
    sigma (m * n) = sigma m * sigma n :=
  h.sum_divisors_mul

private lemma val {p : ℕ} (h : Nat.Prime p) : sigma p = 1 + p := by
  simp [sigma, h.divisors, Ne.symm h.ne_one]

private lemma innerLeft : sigma 9219904866705 = 15886605309120 := by
  change sigma (3 * 5 * 13 * 47281563419) = _
  rw [mul, mul, mul, val primeA, val (by norm_num : Nat.Prime 13),
    val (by norm_num : Nat.Prime 5), val Nat.prime_three] <;> decide

private lemma innerRight : sigma 9219904866706 = 13829857300062 := by
  change sigma (2 * 4609952433353) = _
  rw [mul, val primeB, val Nat.prime_two]
  decide

private lemma outerLeft : sigma 25106510175825 = 45376801254400 := by
  change sigma (3 * 25 * 13 * 67 * 7219 * 53239) = _
  rw [mul, mul, mul, mul, mul, val Nat.prime_three,
    show sigma 25 = 31 by decide +kernel, val (by norm_num : Nat.Prime 13),
    val (by norm_num : Nat.Prime 67), val (by norm_num : Nat.Prime 7219),
    val (by norm_num : Nat.Prime 53239)] <;> decide

private lemma outerRight : sigma 23049762166768 = 45376801254400 := by
  change sigma (16 * 109 * 151 * 9043 * 9679) = _
  rw [mul, mul, mul, mul, show sigma 16 = 31 by decide +kernel,
    val (by norm_num : Nat.Prime 109), val (by norm_num : Nat.Prime 151),
    val (by norm_num : Nat.Prime 9043), val (by norm_num : Nat.Prime 9679)] <;> decide

end A246915Cert

open A246915Cert OMA.S_oeis_a246915

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a246915.main) := by
  intro claim
  have h := claim 9219904866705 (by decide)
  rw [show (9219904866705 : ℕ) + 1 = 9219904866706 by decide,
    innerLeft, innerRight,
    show (9219904866705 : ℕ) + 15886605309120 = 25106510175825 by decide,
    show (9219904866706 : ℕ) + 13829857300062 = 23049762166768 by decide,
    outerLeft, outerRight] at h
  exact (by decide : ¬ 12 ∣ 45376801254400) (h rfl)
