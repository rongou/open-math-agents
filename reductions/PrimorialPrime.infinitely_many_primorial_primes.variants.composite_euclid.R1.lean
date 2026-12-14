import FormalConjectures.Wikipedia.PrimorialPrime

/-!
# Composite Euclid numbers

A prime with the stated remainder and size bound gives a proper divisor of the Euclid number.
-/

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R1

/-- Infinitely many primorials are congruent to `-1` modulo a prime whose square
is at most the corresponding Euclid number. -/
def H1 : Prop :=
  {n : ℕ | ∃ p : ℕ, p.Prime ∧ p * p ≤ Nat.kthPrimorial n + 1 ∧
    Nat.kthPrimorial n % p = p - 1}.Infinite

/-- A natural number with a divisor strictly between `1` and itself is composite. -/
def H2 : Prop :=
  ∀ m d : ℕ, 1 < d → d < m → d ∣ m → m.Composite

theorem main : H1 → H2 →
    type_of% @PrimorialPrime.infinitely_many_primorial_primes.variants.composite_euclid := by
  intro h1 h2
  refine h1.mono ?_
  intro n hn
  obtain ⟨p, hp, hpBound, hmod⟩ := hn
  have hpSquare : p < p * p := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
  have hdiv : p ∣ Nat.kthPrimorial n + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt hp.one_lt, Nat.sub_add_cancel hp.pos, Nat.mod_self]
  change (EuclidNumbers.Euclid n).Composite
  rw [PrimorialPrime.euclid_eq_kthPrimorial_add_one]
  exact h2 _ p hp.one_lt (hpSquare.trans_le hpBound) hdiv

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R1
