import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47
-- Credit: @quenzburn

open scoped BigOperators

/-- Each p + 1 is even and every p is odd, so 2^(v₂ x + |S|) divides D * ∏ p and hence D. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H2
  intro D x S hD hx hS heq
  have h2p : ∀ p ∈ S, 2 ∣ p + 1 := fun p hp => by
    have ho : Odd p := (hS p hp).1.odd_of_ne_two (by have := (hS p hp).2; omega)
    exact even_iff_two_dvd.mp ho.add_one
  have hcard : 2 ^ S.card ∣ ∏ p ∈ S, (p + 1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ h2p
  have hx2 : 2 ^ x.factorization 2 ∣ x := Nat.ordProj_dvd x 2
  have hmul : 2 ^ (x.factorization 2 + S.card) ∣ D * ∏ p ∈ S, p := by
    rw [pow_add, ← heq]
    exact mul_dvd_mul hx2 hcard
  have hcop : Nat.Coprime (2 ^ (x.factorization 2 + S.card)) (∏ p ∈ S, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_primes Nat.prime_two (hS p hp).1).mpr (by have := (hS p hp).2; omega)
  have hD2 : 2 ^ (x.factorization 2 + S.card) ∣ D := hcop.dvd_of_dvd_mul_right hmul
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hD).mp hD2
