import OMAReductions.R_oeis_a105402_R1

/-!
# Closed prime supports for an odd prime-deficient number

Credit: @pRizz.

At each prime in the support, a prime-length geometric sum divides
the original divisor sum. The residual closed-support problems separate
supports containing 3 from supports omitting 3.
-/

namespace OMA.R_oeis_a105402_R1_H2_R2

open Finset ArithmeticFunction OMA.S_oeis_a105402

private theorem geometric_dvd_of_length_dvd (p : ℕ) {m n : ℕ} (h : m ∣ n) :
    (∑ i ∈ range m, p ^ i) ∣ (∑ i ∈ range n, p ^ i) := by
  obtain ⟨b, rfl⟩ := h
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    apply dvd_add ih
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    exact dvd_mul_left _ _

private theorem normalized_choice {k p : ℕ} (hk : IsTerm k)
    (hev : ∀ q, Even (k.factorization q)) (hp : p ∈ k.primeFactors) :
    ∃ m : ℕ, m.Prime ∧ 2 < m ∧ m ∣ k.factorization p + 1 ∧
      (∑ i ∈ range m, p ^ i).primeFactors ⊆ k.primeFactors := by
  obtain ⟨hprime, hpD, hk0⟩ := Nat.mem_primeFactors.mp hp
  have hpos := hprime.factorization_pos_of_dvd hk0 hpD
  obtain ⟨m, hm, hme⟩ := Nat.exists_prime_and_dvd (by omega : k.factorization p + 1 ≠ 1)
  have hodd : Odd m := hm.odd_of_ne_two (by
    intro heq
    obtain ⟨a, ha⟩ := hev p
    obtain ⟨b, hb⟩ := heq ▸ hme
    omega)
  have hm2 : 2 < m := by
    obtain ⟨a, ha⟩ := hodd
    have htwo := hm.two_le
    omega
  have hlocal : (∑ i ∈ range (k.factorization p + 1), p ^ i) ∣ sigma 1 k := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk0]
    simpa only [mul_one] using
      Finset.dvd_prod_of_mem (fun q : ℕ => ∑ i ∈ range (k.factorization q + 1), q ^ i) hp
  have hdiv : (∑ i ∈ range m, p ^ i) ∣ sigma 1 k :=
    (geometric_dvd_of_length_dvd p hme).trans hlocal
  refine ⟨m, hm, hm2, hme, ?_⟩
  intro q hq
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  exact hk.2 (Nat.mem_primeFactors.mpr ⟨hqp, hqd.trans hdiv, (sigma_pos 1 k hk0).ne'⟩)

/-- An odd prime support omitting 3 cannot support a choice at every member. -/
def H1 : Prop := ∀ S : Finset ℕ, S.Nonempty → (∀ p ∈ S, p.Prime ∧ 2 < p) → 3 ∉ S →
  (∀ p ∈ S, ∃ m : ℕ, m.Prime ∧ 2 < m ∧ (∑ i ∈ range m, p^i).primeFactors ⊆ S) →
  False

/-- An odd prime support containing 3 cannot support a choice at every member. -/
def H2 : Prop := ∀ S : Finset ℕ, S.Nonempty → (∀ p ∈ S, p.Prime ∧ 2 < p) → 3 ∈ S →
  (∀ p ∈ S, ∃ m : ℕ, m.Prime ∧ 2 < m ∧ (∑ i ∈ range m, p^i).primeFactors ⊆ S) →
  False

theorem main : H1 → H2 → OMA.R_oeis_a105402_R1.H2 := by
  intro noThree withThree k hk ho h1 he _
  have hn := Nat.nonempty_primeFactors.mpr h1
  have hp : ∀ p ∈ k.primeFactors, p.Prime ∧ 2 < p := by
    intro p hp
    have hPrime := Nat.prime_of_mem_primeFactors hp
    have hodd := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨a, ha⟩ := hodd
    have htwo := hPrime.two_le
    exact ⟨hPrime, by omega⟩
  have hc (p : ℕ) (hp : p ∈ k.primeFactors) :
      ∃ m : ℕ, m.Prime ∧ 2 < m ∧ (∑ i ∈ range m, p^i).primeFactors ⊆ k.primeFactors := by
    obtain ⟨m, hm, hm2, _, hS⟩ := normalized_choice hk he hp
    exact ⟨m, hm, hm2, hS⟩
  by_cases h3 : 3 ∈ k.primeFactors
  · exact withThree k.primeFactors hn hp h3 hc
  · exact noThree k.primeFactors hn hp h3 hc

end OMA.R_oeis_a105402_R1_H2_R2
