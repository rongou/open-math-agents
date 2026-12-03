import OMAStatements.S_mo_461219

/-! Prime inputs are proved in full. If a prime p ≥ 5 divides the divisor sum of 4p²−1, a single maximal prime power q^k of one of 2p±1 has divisor sum divisible by p. Its geometric sum and the odd complementary factor force q = 2p−1. The remaining cases concern composite inputs, grouped by the number of their distinct prime factors. -/

namespace SigmaPrimeCase

/-- A prime dividing the divisor sum of a prime-power block of either neighbour
of twice itself must be witnessing primality of the lower neighbour. -/
theorem block {p N q t m c S : ℕ} (hp : 5 ≤ p)
    (hn : N + 1 = 2 * p ∨ N = 2*p+1) (hodd : Odd N) (hq : q.Prime)
    (hq3 : 3 ≤ q) (ht : 0 < t) (hm : S = t+m) (hs : S = 1 + q*t)
    (hmc : m*c=N) (hcq : ¬q ∣ c) (hd : p ∣ S) : (2*p-1).Prime := by
  have hp0 : 0 < p := by omega
  have hSpos : 0 < S := by omega
  have hpS : p ≤ S := Nat.le_of_dvd hSpos hd
  have hNpos : 0 < N := by omega
  have hmpos : 0 < m := by
    by_contra! h
    simp [show m=0 by omega] at hmc
    omega
  have hcpos : 0 < c := by
    by_contra! h
    simp [show c=0 by omega] at hmc
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq3
  have heq : 3*m = 2*S+1+r*t := by nlinarith only [hm,hs,congrArg (· * t) hr]
  have hc1 : c = 1 := by
    by_contra hc1
    have hc3 : 3 ≤ c := by
      by_contra! h
      have h2 : c=2 := by omega
      rcases hodd with ⟨a,ha⟩
      rw [h2,ha] at hmc
      omega
    have hmn : 3*m ≤ N := by nlinarith only [hmc,Nat.mul_le_mul_left m hc3]
    have hrt : r*t=0 := by omega
    have hqexact : q=3 := by rcases Nat.mul_eq_zero.mp hrt with h|h <;> omega
    have hc4 : 4 ≤ c := by
      by_contra! h
      have h3 : c=3 := by omega
      exact hcq (by rw [hqexact,h3])
    have h4 : 4*m ≤ N := by nlinarith only [hmc,Nat.mul_le_mul_left m hc4]
    omega
  rw [hc1,mul_one] at hmc
  obtain ⟨k,hk⟩ := hd
  rcases hn with hn|hn
  · have hSlt : S < 3*p := by omega
    have hklo : 2 ≤ k := by
      by_contra! h
      have := Nat.mul_le_mul_left p (show k ≤ 1 by omega)
      omega
    have hkhi : k < 3 := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    have hk2 : k=2 := by omega
    rw [hk2] at hk
    have ht1 : t=1 := by omega
    rw [ht1,mul_one] at hs
    have he : 2*p-1=q := by omega
    rwa [he]
  · have hSlt : S < 4*p := by omega
    have hklo : 3 ≤ k := by
      by_contra! h
      have := Nat.mul_le_mul_left p (show k ≤ 2 by omega)
      omega
    have hkhi : k < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    have hk3 : k=3 := by omega
    rw [hk3] at hk
    have hrt : r*t=2 := by omega
    have ht3 : 3 ≤ t := by omega
    have hr1 : 1 ≤ r := by
      by_contra! h
      simp [show r=0 by omega] at hrt
    have := Nat.mul_le_mul_left t hr1
    nlinarith
end SigmaPrimeCase
namespace SigmaPrimeCase

theorem neighbor {p N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : N+1=2*p ∨ N=2*p+1) (hodd : Odd N)
    (hd : p ∣ ∑ d ∈ N.divisors, d) : (2*p-1).Prime := by
  have hN : N ≠ 0 := by omega
  rw [Nat.sum_divisors hN] at hd
  obtain ⟨q,hqN,hqS⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hq := Nat.prime_of_mem_primeFactors hqN
  have hqd := Nat.dvd_of_mem_primeFactors hqN
  have he := Nat.Prime.factorization_pos_of_dvd hq hN hqd
  have hq3 : 3 ≤ q := by
    by_contra! h
    have hq2 : q = 2 := by have := hq.two_le; omega
    rw [hq2] at hqd
    rcases hqd with ⟨z,hz⟩
    rcases hodd with ⟨a,ha⟩
    omega
  let k := N.factorization q
  let t := ∑ i ∈ Finset.range k, q^i
  let S := ∑ i ∈ Finset.range (k+1), q^i
  have ht : 0 < t := by
    have he0 : 0 ∈ Finset.range k := Finset.mem_range.mpr he
    have h1 := Finset.single_le_sum (f:=fun i => q^i) (fun i _ => Nat.zero_le _) he0
    change 0 < ∑ i ∈ Finset.range k, q^i
    simp only [pow_zero] at h1
    omega
  apply block hp5 hn hodd hq hq3 ht (m:=q^k) (S:=S) (c:=N / (q^k))
  · exact Finset.sum_range_succ _ _
  · dsimp only [S,t]
    rw [Finset.sum_range_succ']
    simp only [pow_zero,pow_succ,← Finset.sum_mul]
    ring
  · exact Nat.ordProj_mul_ordCompl_eq_self N q
  · exact Nat.not_dvd_ordCompl hq hN
  · exact hqS

theorem prime_case {p : ℕ} (hp : p.Prime)
    (hd : (2*p^2).totient ∣ ∑ d ∈ (4*p^2-1).divisors, d) : (2*p-1).Prime := by
  by_cases hf : p < 5
  · interval_cases p <;> norm_num at *
  have hp5 : 5 ≤ p := by omega
  have hp2 : p ≠ 2 := by omega
  have hcop : Nat.Coprime 2 (p^2) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)).pow_right 2
  have hdivphi : p ∣ (2*p^2).totient := by
    rw [Nat.totient_mul hcop,Nat.totient_two,one_mul,Nat.totient_prime_pow hp (by decide : 0 < 2)]
    simp
  have hdiv := hdivphi.trans hd
  have hfac : 4*p^2-1 = (2*p-1)*(2*p+1) := by
    have h2 : 1 ≤ 2*p := by omega
    have h4 : 1 ≤ 4*p^2 := by nlinarith only [hp5,Nat.le_mul_self p]
    zify [h2,h4]
    ring
  have cop : (2*p-1).Coprime (2*p+1) := by
    have heq : 2*p+1=2*p-1+2 := by omega
    rw [heq,Nat.coprime_self_add_right]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  rw [← ArithmeticFunction.sigma_one_apply,hfac,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop,
    ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply] at hdiv
  rcases hp.dvd_mul.mp hdiv with h|h
  · exact neighbor hp hp5 (Or.inl (by omega)) ⟨p-1,by omega⟩ h
  · exact neighbor hp hp5 (Or.inr rfl) ⟨p,by omega⟩ h

end SigmaPrimeCase

namespace OMA.R_mo_461219_R2

def H1 : Prop :=
  ∀ (q k : ℕ), q.Prime → 2 ≤ k →
    (Nat.totient (2 * (q^k)^2) ∣ ∑ d ∈ (4 * (q^k)^2-1).divisors, d) →
    (2 * q^k-1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → (¬ ∃ q k : ℕ, q.Prime ∧ 2 ≤ k ∧ n=q^k) →
    (Nat.totient (2 * n^2) ∣ ∑ d ∈ (4*n^2-1).divisors, d) → (2*n-1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_461219.main := by
  intro h1 h2 n hn hd
  by_cases hp : n.Prime
  · exact SigmaPrimeCase.prime_case hp hd
  by_cases h : ∃ q k : ℕ, q.Prime ∧ 2 ≤ k ∧ n=q^k
  · obtain ⟨q,k,hq,hk,rfl⟩ := h
    exact h1 q k hq hk hd
  · exact h2 n hn hp h hd

end OMA.R_mo_461219_R2
