import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R2_H1_R1

/-- Uniform size bound for the primes whose successors have an odd factor. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, 5 ≤ a → (c = 3^7*139^2 → 4 ∣ a) →
      ∀ k t : ℕ, 0 < k → Odd t → a = 2^k*t →
        let p := (Nat.fermatNumber k).minFac
        let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
        ¬ p ∣ c → ∀ r : ℕ, 2^a+1 = p*r → ¬ p ∣ r*C →
          ∀ U : Finset ℕ, 3 ≤ U.card → p ∉ U →
            (∀ q ∈ U, q.Prime ∧ 2 < q ∧ ¬ q ∣ c) →
            r*C*((1+p)/2)*(∏ q ∈ U, (1+q)) = 2^a*c*(∏ q ∈ U, q) →
              ∀ q ∈ insert p U, (∀ m : ℕ, q+1 ≠ 2^m) → q ≤ B

/-- In a balanced product with bounded non-Mersenne primes, every Mersenne
prime above three must divide the core multiplier or a bounded successor. -/
def H2 : Prop :=
  ∀ C D B a : ℕ, 0 < C → ∀ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ 2 < q) →
    (∀ q ∈ S, (∀ m : ℕ, q+1 ≠ 2^m) → q ≤ B) →
    (2^a+1)*C*(∏ q ∈ S, (1+q)) = 2^a*D*(∏ q ∈ S, q) →
    ∀ q ∈ S, q ≤ max 3 (max C (B+1))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R2.H1 := by
  intro bound close c hc hcore
  classical
  obtain ⟨B,hB⟩ := bound c hc hcore
  let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
  have hC : 0 < C := Finset.prod_pos fun q _ => by positivity
  refine ⟨max 3 (max C (B+1)) + 1, ?_⟩
  intro a ha hs k t hk ht hat _ _ hd r hr hclean U hcard hout hU hbal
  let p := (Nat.fermatNumber k).minFac
  have hp : p.Prime := Nat.minFac_prime (Nat.fermatNumber_ne_one k)
  have hodd := hp.odd_of_ne_two ((Nat.odd_fermatNumber k).ne_two_of_dvd_nat (Nat.minFac_dvd _))
  have hhalf : 2*((1+p)/2) = 1+p := by obtain ⟨j,hj⟩ := hodd; omega
  have hb := hB a ha hs k t hk ht hat hd r hr hclean U hcard hout hU hbal
  change p ∉ U at hout
  change 2^a+1 = p*r at hr
  change r*C*((1+p)/2)*(∏ q ∈ U, (1+q)) = 2^a*c*(∏ q ∈ U, q) at hbal
  have hS := close C (2*c) B a hC (insert p U) (by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact ⟨hp, by have := hp.two_le; obtain ⟨j,hj⟩ := hodd; omega⟩
    · exact ⟨(hU q h).1,(hU q h).2.1⟩) hb (by
      rw [Finset.prod_insert hout, Finset.prod_insert hout, hr, ← hhalf]
      linear_combination 2*p*hbal)
  have sub : U ⊆ Finset.range (max 3 (max C (B+1)) + 1) := by
    intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hS q (Finset.mem_insert_of_mem hq)))
  simpa using Finset.card_le_card sub

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R2_H1_R1
