import OMAReductions.R_oeis_a323250_R1

/-!
# Sixth powers among the odd square candidates for A323250

Write k=n². Its cube is a sixth power, so τ(k) must have a sixth root modulo
σ(k). The first step turns this necessary condition into a factor-by-factor
test, including nonunits. The other two steps restrict the prime factors
when τ(k) is a power of three and exclude a strip of two-prime squares.
-/
-- Credit: @William7743

namespace OMA.R_oeis_a323250_R1_H2_R2

/-- Complete sixth-power test at odd composite moduli, including nonunit targets. -/
def H1 : Prop := ∀ S t : ℕ, Odd S → t ≠ 0 →
  ((∃ x : ℕ, x^6 ≡ t [MOD S]) ↔
    ∀ p ∈ S.primeFactors, t.factorization p < S.factorization p →
      let v := t.factorization p
      let m := p ^ (S.factorization p - v)
      6 ∣ v ∧ (t / p^v)^(Nat.totient m / Nat.gcd 6 (Nat.totient m)) ≡ 1 [MOD m])

/-- When the divisor count is a power of three, the exponent controls the prime support. -/
def H2 : Prop := ∀ n s : ℕ, 0 < n → Odd (n^2) →
  (n^2).divisors.card = 3^s →
  (n^2)^3 ≡ (n^2).divisors.card [MOD ∑ d ∈ (n^2).divisors, d] → ¬ 3 ∣ s →
  ¬ 3 ∣ n^2 ∧ ∀ p : ℕ, p.Prime → p ∣ n^2 →
    p % 3 = 2 ∧ (Odd s → p % 12 = 11)

/-- A strip with unbounded larger prime in the nine-divisor case. -/
def H3 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ 1000 → p < q →
  ¬ (((p*q)^2)^3 ≡ ((p*q)^2).divisors.card [MOD ∑ d ∈ ((p*q)^2).divisors, d])

/-- Remaining candidates after the cofactor bounds, local tests and two-prime strip. -/
def H4 : Prop := ∀ n : ℕ, 1 < n →
  let k := n^2
  let S := ∑ d ∈ k.divisors, d
  let t := k.divisors.card
  Odd k → ¬ IsPrimePow k →
  (∀ p e r : ℕ, p.Prime → 2 ≤ e → 2 ≤ r → ¬ p ∣ r → k = p^e*r →
    p^2 < r^3 ∧ (∀ b : ℕ, r ≤ 2^b → e < 3*b+7) ∧
      p^(e-2)*r^3 ≡ (p^e*r).divisors.card [MOD ∑ d ∈ (p^e).divisors, d]) →
  (∀ p ∈ S.primeFactors, t.factorization p < S.factorization p →
      let v := t.factorization p
      let m := p ^ (S.factorization p - v)
      6 ∣ v ∧ (t / p^v)^(Nat.totient m / Nat.gcd 6 (Nat.totient m)) ≡ 1 [MOD m]) →
  (∀ s : ℕ, t = 3^s → ¬ 3 ∣ s → ¬ 3 ∣ k ∧
    ∀ p : ℕ, p.Prime → p ∣ k → p%3=2 ∧ (Odd s → p%12=11)) →
  (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p < q → n=p*q → 1000 < p) →
  ¬ (n^6 ≡ t [MOD S])

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a323250_R1.H2 := by
  intro exactTest support strip residual k hk ho hsquare hmulti bounds hc
  obtain ⟨n,rfl⟩ := (isSquare_iff_exists_sq _).mp hsquare
  have hn : 1 < n := by by_contra! hn; interval_cases n <;> simp_all
  have hroot : n^6 ≡ (n^2).divisors.card [MOD ∑ d ∈ (n^2).divisors, d] := by
    simpa only [← pow_mul] using hc
  have ht := OMA.R_oeis_a323250_R1.odd_tau ho hc
  have hS : Odd (∑ d ∈ (n^2).divisors, d) := by
    have hd : ∀ d ∈ (n^2).divisors, d ≡ 1 [MOD 2] := by
      intro d h; exact Nat.odd_iff.mp (Odd.of_dvd_nat ho (Nat.dvd_of_mem_divisors h))
    have hsum : (∑ d ∈ (n^2).divisors, d) % 2 = (n^2).divisors.card % 2 := by
      simpa [Nat.ModEq] using Nat.ModEq.sum hd
    exact Nat.odd_iff.mpr (hsum.trans (Nat.odd_iff.mp ht))
  have htpos : (n^2).divisors.card ≠ 0 := by
    intro hz
    rw [hz] at ht
    simp at ht
  apply residual n hn ho hmulti bounds ((exactTest _ _ hS htpos).1 ⟨n,hroot⟩) _ _ hroot
  · exact fun s he hnd => support n s (by omega) ho he hc hnd
  · intro p q hp hq hp3 hpq hn'
    by_contra! hle
    subst n
    exact strip p q hp hq hp3 hle hpq hc

end OMA.R_oeis_a323250_R1_H2_R2

