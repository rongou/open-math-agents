import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R1

/-!
# Odd prime powers at a prime period: the prime-square test

Step `wp-agrawal-s-conjecture.R1.H3.R1.H2` concerns an odd composite prime power `n = p^a` and a prime
period `r ≥ 5` coprime to `n`. Its many arithmetic hypotheses were derived from the congruence by the parent
reduction `R1`; they are not needed here. The congruence modulo `(n, X^r - 1)` descends to the prime-square test

  `(X - 1)^p ≡ X^p - 1 (mod p^2, X^r - 1)`,

and the two hypotheses say this test never holds at a prime period `r ≥ 5`:

* `H1`: at the period `r = 5`;
* `H2`: at prime periods `r ≥ 7`.

These are the prime-period cases of step `AgrawalConjecture.agrawal_conjecture.R2.H2` of the Formal Conjectures tree,
in the same wording. At period 5 that tree's merged reduction `R2.H2.R1` derives the test's failure from the
statement that no Wall–Sun–Sun prime is a base-5 Wieferich prime.

Credit: the descent lemmas are adapted from the merged `reductions/AgrawalConjecture.agrawal_conjecture.R2.lean`
(@perturbedmuffin, PR #138499), in the form of the merged `reductions/wp-agrawal-s-conjecture.R2.H1.R1.lean`.
-/

open Polynomial

namespace OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1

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

/-- At the period 5 no prime `p ≠ 5` passes the prime-square test. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 5 →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ 5 - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ 5 - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    False

/-- At a prime period `q ≥ 7` no prime `p ≠ q` passes the prime-square test. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 7 ≤ q → p ≠ q →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ q - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ q - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    False

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H3_R1.H2 := by
  unfold OMA.R_wp_agrawal_s_conjecture_R1_H3_R1.H2
  intro h1 h2 n P hn hnp _ hP hP5 hc _ _ _ hip _ _ hmult
  obtain ⟨q, hq, hqn, hpass⟩ := descend hn hnp hip hc hmult
  have hqP : q ≠ P := (Nat.coprime_primes hq hP).mp (Nat.Coprime.coprime_dvd_left hqn hc)
  by_cases h5 : P = 5
  · subst h5
    exact (h1 q hq hqP hpass).elim
  · have h7 : 7 ≤ P := by
      by_contra hlt
      have h6 : P = 6 := by omega
      subst h6
      exact absurd hP (by decide)
    exact (h2 q P hq hP h7 hqP hpass).elim

end OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1
