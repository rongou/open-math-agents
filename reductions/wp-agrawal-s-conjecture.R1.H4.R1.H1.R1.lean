import OMAReductions.R_wp_agrawal_s_conjecture_R1_H4_R1

/-!
# Odd prime powers at a prime-power period: the prime-square test

Step `wp-agrawal-s-conjecture.R1.H4.R1.H1` concerns an odd composite prime power `n = p^a` and a period `q^(k+1)`
with `q = 2, k ≥ 3` or `q ≥ 3, k ≥ 1`: a prime power with exponent at least 2 that does not divide 24. The congruence modulo
`(n, X^(q^(k+1)) - 1)` descends to the prime-square test

  `(X - 1)^p ≡ X^p - 1 (mod p^2, X^(q^j) - 1)`,  `j = k + 1`,

and the two hypotheses say this test never holds at such a period:

* `H1`: at the periods `2^j` with `j ≥ 4`;
* `H2`: at the periods `q^j` with `q` an odd prime and `j ≥ 2`.

These are cases of step `AgrawalConjecture.agrawal_conjecture.R2.H2` of the Formal Conjectures tree, in the same
wording (its merged reduction `R2.H2.R2` shows that the test at `q^j` forces `q^(p-1) ≡ 1 (mod p^2)`).

Credit: the descent lemmas are adapted from the merged `reductions/AgrawalConjecture.agrawal_conjecture.R2.lean`
(@perturbedmuffin, PR #138499), in the form of the merged `reductions/wp-agrawal-s-conjecture.R2.H1.R1.lean`.
-/

open Polynomial

namespace OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1

private theorem generator_pow (c r : ℕ) : (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ r = 1 := by
  apply sub_eq_zero.mp
  simpa only [map_sub, map_pow, map_one] using
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)) :
      Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _))
        ((X : (ZMod c)[X]) ^ r - 1) = 0)

private theorem exists_eval {c r : ℕ} {S : Type*} [CommRing S] (f : ZMod c →+* S) (y : S)
    (hy : y ^ r = 1) : ∃ g : ((ZMod c)[X] ⧸ Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) →+* S, g (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) = y := by
  refine ⟨Ideal.Quotient.lift _ (Polynomial.eval₂RingHom f y) ?_, ?_⟩
  · intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul]
    simp [hy]
  · simp

private theorem exists_subst (c r t : ℕ) :
    ∃ g : ((ZMod c)[X] ⧸ Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) →+* ((ZMod c)[X] ⧸ Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)), g (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ t :=
  exists_eval ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _))).comp C)
    ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ t) (by rw [← pow_mul, mul_comm t r, pow_mul, generator_pow, one_pow])

private theorem substitute {c r t n : ℕ}
    (h : ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ n - 1) :
    ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ t - 1) ^ n = ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ t) ^ n - 1 := by
  obtain ⟨g, hg⟩ := exists_subst c r t
  simpa only [map_sub, map_pow, map_one, hg] using congrArg g h

private theorem cancel_substitution {c r t n : ℕ} (hc : t.Coprime r)
    (h : ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ t - 1) ^ n = ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ t) ^ n - 1) :
    ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ n - 1 := by
  let b := (t⁻¹ : ZMod r).val
  have ht : b * t ≡ 1 [MOD r] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa [b] using ZMod.val_inv_mul hc)
  have hb : (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ (b * t) = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) := by
    simpa only [pow_one] using pow_eq_pow_of_modEq ht (generator_pow c r)
  have e : ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ b) ^ t = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) := by rw [← pow_mul, hb]
  obtain ⟨g, hg⟩ := exists_subst c r b
  have := congrArg g h
  simp only [map_sub, map_pow, map_one, hg] at this
  rw [e] at this
  exact this

private theorem change_modulus {c r c' r' n : ℕ} (hc : c' ∣ c) (hr : r' ∣ r)
    (h : ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ n - 1) :
    ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c')[X]) ^ r' - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c')[X]) ^ r' - 1} : Set _)) X) ^ n - 1 := by
  have hy : (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c')[X]) ^ r' - 1} : Set _)) X) ^ r = 1 := by
    obtain ⟨k, rfl⟩ := hr
    rw [pow_mul, generator_pow, one_pow]
  obtain ⟨g, hg⟩ := exists_eval
    (((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c')[X]) ^ r' - 1} : Set _))).comp C).comp
      (ZMod.castHom hc (ZMod c'))) (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c')[X]) ^ r' - 1} : Set _)) X) hy
  simpa only [map_sub, map_pow, map_one, hg] using congrArg g h

private theorem prime_agreement {R : Type*} [CommRing R] (x : R) {p : ℕ} (hp : p.Prime) :
    (p : R) ∣ (x - 1) ^ p - (x ^ p - 1) := by
  obtain ⟨z, hz⟩ := exists_add_pow_prime_eq hp (x - 1) (1 : R)
  rw [sub_add_cancel, one_pow, mul_one] at hz
  exact ⟨-(x - 1) * z, by linear_combination -hz⟩

private theorem prime_power_descent {c r p k n : ℕ} (hp : p.Prime) (hc : n.Coprime r)
    (hn : p ^ k ∣ n) (h : ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ n - 1) (hck : c ∣ p ^ (k + 1)) :
    ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) - 1) ^ p = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ p - 1 := by
  have hzero : ((p : ℕ) : ((ZMod c)[X] ⧸ Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _))) ^ (k + 1) = 0 := by
    have hcast : ((p ^ (k + 1) : ℕ) : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hck
    have := congrArg ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _))).comp C)
      hcast
    rw [map_natCast, map_zero] at this
    simpa only [Nat.cast_pow] using this
  have hpow : (((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) - 1) ^ p) ^ n = ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) ^ p - 1) ^ n := by
    obtain ⟨m, hm⟩ := hn
    have hagree := dvd_sub_pow_of_dvd_sub (prime_agreement (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _)) X) hp) k
    rw [hzero, zero_dvd_iff, sub_eq_zero] at hagree
    rw [hm, pow_mul, pow_mul, hagree]
  have hs := substitute (t := p) h
  apply cancel_substitution hc (t := n)
  rw [← h, ← pow_mul, mul_comm n p, pow_mul, hpow, hs, ← pow_mul, mul_comm p n, pow_mul]

private theorem pass_of_dvd {n r : ℕ}
    (h : ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    ((Ideal.Quotient.mk (Ideal.span ({(X : (ZMod n)[X]) ^ r - 1} : Set _)) X) - 1) ^ n = (Ideal.Quotient.mk (Ideal.span ({(X : (ZMod n)[X]) ^ r - 1} : Set _)) X) ^ n - 1 := by
  have h' : (X - 1) ^ n - (X ^ n - 1) ∈
      Ideal.span ({(X : (ZMod n)[X]) ^ r - 1} : Set _) := Ideal.mem_span_singleton.mpr h
  simpa only [map_sub, map_pow, map_one] using Ideal.Quotient.eq.mpr h'

/-- The congruence modulo `(n, X^P - 1)` for a composite prime power `n = q^a` descends to the
prime-square test modulo `(q^2, X^P - 1)`. -/
private theorem descend {n P : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (hip : IsPrimePow n)
    (hc : n.Coprime P)
    (h : ((X : (ZMod n)[X]) ^ P - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (q ^ 2))) ^ P - 1} : Set _))
          ((Polynomial.X - 1) ^ q) =
        Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (q ^ 2))) ^ P - 1} : Set _))
          (Polynomial.X ^ q - 1) := by
  have hm : n.minFac ≠ 0 := (Nat.minFac_prime (by omega : n ≠ 1)).ne_zero
  have hdiv := (dvd_pow_self ((X : (ZMod n)[X]) ^ P - 1) hm).trans h
  obtain ⟨q, a, hq, ha, rfl⟩ := (isPrimePow_nat_iff n).1 hip
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have h1a : a = 1 := by omega
    subst h1a
    exact hnp (by simpa using hq)
  have hq2 : q ^ 2 ∣ q ^ a := pow_dvd_pow q ha2
  have hlocal := change_modulus hq2 (dvd_refl P) (pass_of_dvd hdiv)
  have hpass := prime_power_descent (k := 2) hq hc hq2 hlocal (pow_dvd_pow q (by decide))
  refine ⟨q, hq, dvd_pow_self q (by omega), ?_⟩
  simpa only [map_sub, map_pow, map_one] using hpass

/-- At a period `2^j` with `j ≥ 4`, no odd prime `p` passes the prime-square test. -/
def H1 : Prop :=
  ∀ p j : ℕ, p.Prime → p ≠ 2 → 4 ≤ j →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (2 ^ j) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (2 ^ j) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    False

/-- At a period `q^j` with `q` an odd prime and `j ≥ 2`, no prime `p ≠ q` passes the prime-square test. -/
def H2 : Prop :=
  ∀ p q j : ℕ, p.Prime → q.Prime → q ≠ 2 → 2 ≤ j → p ≠ q →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ j) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ j) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    False

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H4_R1.H1 := by
  unfold OMA.R_wp_agrawal_s_conjecture_R1_H4_R1.H1
  intro h1 h2 n p k hn hnp hodd hp hc hcond _ _ _ _ _ _ hmult hip
  obtain ⟨q, hq, hqn, hpass⟩ := descend hn hnp hip (Nat.Coprime.pow_right (k + 1) hc) hmult
  rcases hcond with ⟨rfl, hk⟩ | ⟨hp3, hk⟩
  · have hq2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqn)
    exact (h1 q (k + 1) hq hq2 (by omega) hpass).elim
  · have hqp : q ≠ p := (Nat.coprime_primes hq hp).mp (Nat.Coprime.coprime_dvd_left hqn hc)
    exact (h2 q p (k + 1) hq hp (by omega) (by omega) hqp hpass).elim

end OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1
