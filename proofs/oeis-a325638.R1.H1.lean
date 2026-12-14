import OMAReductions.R_oeis_a325638_R1
import Mathlib

namespace OMAEa325638

open OMA.S_oeis_a325638 in
-- Carryless multiples of an even number are even.
lemma cl_even : ∀ f a b : ℕ, Even a → Even (cl f a b)
  | 0, a, b, _ => by simp [cl]
  | f + 1, a, b, ha => by
    show Even ((if b % 2 = 1 then a else 0) ^^^ cl f (2 * a) (b / 2))
    rw [Nat.even_xor]
    exact iff_of_true (by split_ifs; exacts [ha, ⟨0, rfl⟩]) (cl_even f (2 * a) (b / 2) (even_two_mul a))

lemma sum_range_pow_mod (p n : ℕ) (hp : p % 2 = 1) : (∑ j ∈ Finset.range n, p ^ j) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    omega

-- σ(k²) is odd for odd k: each factor σ(p^(2e)) is a sum of 2e+1 odd terms.
lemma sigma_odd (k : ℕ) (hk : Odd k) : Odd (OMA.S_oeis_a325638.sigma (k * k)) := by
  have hk' := hk.pos.ne'
  have hs : OMA.S_oeis_a325638.sigma (k * k) = ArithmeticFunction.sigma 1 (k * k) := by
    rw [ArithmeticFunction.sigma_one_apply]; rfl
  rw [hs, ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
    ArithmeticFunction.isMultiplicative_sigma (mul_ne_zero hk' hk'), Nat.odd_iff, Finsupp.prod, Finset.prod_nat_mod,
    Finset.prod_eq_one fun p hp => ?_]
  · rfl
  rw [Nat.support_factorization] at hp
  have hpodd : p % 2 = 1 := Nat.odd_iff.1 (Odd.of_dvd_nat (hk.mul hk) (Nat.dvd_of_mem_primeFactors hp))
  rw [ArithmeticFunction.sigma_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  simp only [mul_one]
  rw [sum_range_pow_mod p _ hpodd, Nat.factorization_mul hk' hk', Finsupp.add_apply]
  omega

end OMAEa325638

-- If m = r² were odd, σ(m) would be odd, but it is a carryless multiple of 2m, hence even.
open OMA.S_oeis_a325638 in
theorem OMA.solution : OMA.R_oeis_a325638_R1.H1 := by
  rintro m hm ⟨k, hk⟩ ⟨r, rfl⟩
  refine Nat.not_odd_iff_even.1 fun hodd => Nat.not_even_iff_odd.2
    (OMAEa325638.sigma_odd r (Nat.odd_mul.1 hodd).1) ?_
  rw [← hk]
  exact OMAEa325638.cl_even _ _ _ (even_two_mul _)
