import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2_H2_R1

/-- Uniform control of the number of distinct primes in the two supports. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ k : ℕ, 0 < k → (Nat.fermatNumber k).minFac ∣ c →
    ∀ u : ℕ, u ∣ c / (Nat.fermatNumber k).minFac →
    ∃ K : ℕ, ∀ t : ℕ, let a := 2^k*t
                        let p := (Nat.fermatNumber k).minFac
                        let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
                        Odd t → 5 ≤ a → (c = 3^7*139^2 → 4 ∣ a) →
                        ∀ T U : Finset ℕ, Disjoint T U →
                          (∀ q ∈ T ∪ U, q.Prime ∧ 2 < q ∧ ¬ q ∣ c) →
                          2^a+1 = p*u*(∏ q ∈ T, q) →
                          u*C*(∏ q ∈ T, (1+q))*(∏ q ∈ U, (1+q)) =
                            2^(a+1)*(c/p)*(∏ q ∈ U, q) →
                          (T ∪ U).card ≤ K

/-- Products of at most K factors of the form (q+1)/q have a gap below
any fixed positive rational. In this integer formulation x measures how
closely the product approaches the rational from below. -/
def H2 : Prop :=
  ∀ A B K : ℕ, 0 < A → 0 < B → ∃ N : ℕ, ∀ (S : Finset ℕ) (x : ℕ),
    S.card ≤ K → (∀ q ∈ S, 0 < q) →
    (x+1)*A*(∏ q ∈ S, (1+q)) = x*B*(∏ q ∈ S, q) → x ≤ N

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2.H2 := by
  classical
  intro count gap c hc hex k hk hp u hu
  let p := (Nat.fermatNumber k).minFac
  let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
  have hcpos : 0 < c := by obtain ⟨i, hi⟩ := hc; omega
  have hC : 0 < C := Finset.prod_pos fun q _ => by positivity
  obtain ⟨K, hK⟩ := count c hc hex k hk hp u hu
  obtain ⟨N, hN⟩ := gap C (2*c) K hC (by positivity)
  apply (Set.finite_Iic N).subset
  rintro t ⟨ht, ha, hsp, T, U, hd, _, hq, hseed, hbal⟩
  let a := 2^k*t
  change 2^a+1 = p*u*_ at hseed
  change u*C*_ * _ = 2^(a+1)*(c/p)*_ at hbal
  have bound := hN (T ∪ U) (2^a) (hK t ht ha hsp T U hd hq hseed hbal)
    (fun q h => (hq q h).1.pos)
  have hcp : c/p*p = c := Nat.div_mul_cancel hp
  have hx : 2^a ≤ N := by
    apply bound
    rw [Finset.prod_union hd, Finset.prod_union hd, hseed]
    calc
      _ = p * (∏ q ∈ T, q) * (u*C*(∏ q ∈ T, (1+q))*(∏ q ∈ U, (1+q))) := by ring
      _ = _ := by rw [hbal, pow_succ]; nth_rw 2 [← hcp]; ring
  have hta : t ≤ a := Nat.le_mul_of_pos_left t (by positivity : 0 < 2^k)
  exact le_trans hta ((Nat.lt_two_pow_self.le).trans hx)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2_H2_R1
