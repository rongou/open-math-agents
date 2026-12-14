import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-! Restrict the higher prime-power cores in the supplier bound for Erdős 1052. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2_H4_R1

/-- If the exponent is twice an odd number, the square-shift obstruction persists. -/
def H1 : Prop :=
  ∀ z e a : ℕ, ∀ S : Finset ℕ, z.Prime → 5≤z → z<1577 → 3≤e → e%4=2 → 5≤a →
    (∀ p∈S,p.Prime ∧ p≠2) → (∀ p∈S,¬p∣2^a*z^e) →
    (2^a+1)*(z^e+1)*∏ p∈S,(p+1)=2^(a+1)*z^e*∏ p∈S,p →
    z=5 ∨ z=11 ∨ z=181

/-- The residual bound for odd bases satisfying the small-base restriction. -/
def H2 : Prop :=
  ∀ z e : ℕ,z.Prime → z≠2 → (5≤z → z<1577 → e%4=2 → z=5 ∨ z=11 ∨ z=181) → 3≤e → (z<1577 ∨ Even e) → let c:=z^e
    ∃ V2b : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 4 = 3 →
        2 ≤ (1 + p).factorization 2 →
        (1 + c).factorization 2 + S.card + (1 + p).factorization 2 ≤ a + 1 →
        (∃ r ∈ S, p < r ∧ r % 4 = 3 ∧ 4 * p ∣ r + 1 ∧ 4 * p ≤ r + 1) →
        (1 + p).factorization 2 ≤ V2b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2.H4 := by
  intro classify residual z e zp ep large
  by_cases eligible : z≠2 ∧ (5≤z → z<1577 → e%4=2 → z=5 ∨ z=11 ∨ z=181)
  · exact residual z e zp eligible.1 eligible.2 ep large
  refine ⟨0,?_⟩
  intro a S
  dsimp only
  intro age _ sub primes balance _ p _ _ _ _ _
  exfalso
  have simple : ∀ t∈S,t.Prime ∧ t≠2 := fun t tm =>
    ⟨(primes t tm).1,by have := (Finset.mem_Icc.mp (sub tm)).1; omega⟩
  by_cases binary : z=2
  · subst z
    rw [←pow_add] at balance
    have pos : a+e≠0 := by omega
    rw [Nat.primeFactors_prime_pow pos Nat.prime_two, Finset.prod_singleton,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at balance
    have eq : (2^(a+e)+1)*∏ t∈S,(t+1)=2^(a+e+1)*∏ t∈S,t := by
      simpa only [Nat.add_comm 1,pow_succ'] using balance
    rcases OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.core simple eq (by omega) with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  apply eligible
  refine ⟨binary,?_⟩
  intro lo hi e2
  have od := (zp.odd_of_ne_two binary).pow (n:=e)
  have pf : (z^e).primeFactors.card=1 := by
    rw [Nat.primeFactors_prime_pow (by omega : e≠0) zp]; simp
  have ueq := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1.u_eq_mul_of_single_pow od pf age
  dsimp only at ueq
  rw [ueq] at balance
  apply classify z e a S zp lo hi ep e2 age simple (fun t tm => (primes t tm).2)
  simpa only [Nat.add_comm 1,pow_succ',Nat.mul_assoc] using balance

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2_H4_R1
