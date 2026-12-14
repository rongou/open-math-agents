import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H1.R1.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1.H1
  intro a ha T hT
  have hpos : 0 < 2 ^ a + 1 := by positivity
  have hdvdT : (∏ p ∈ T, p) ∣ 2 ^ a + 1 :=
    Finset.prod_primes_dvd _ (fun p hp => (hT p hp).1.prime) (fun p hp => (hT p hp).2.1)
  have hle : (2 * a + 1) ^ T.card ≤ ∏ p ∈ T, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp => (hT p hp).2.2.2.2)
  have hprodle : ∏ p ∈ T, p ≤ 2 ^ a + 1 := Nat.le_of_dvd hpos hdvdT
  refine ⟨⟨hdvdT, hle.trans hprodle⟩, ?_, ?_⟩
  · intro hodd
    have h3 : 3 ∣ 2 ^ a + 1 := by
      have := Odd.nat_add_dvd_pow_add_pow 2 1 hodd
      rw [one_pow] at this
      exact this
    have h3T : 3 ∉ T := by
      intro h
      have := (hT 3 h).2.2.2.2
      omega
    refine ⟨h3, h3T, ?_⟩
    have hcop : Nat.Coprime 3 (∏ p ∈ T, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp11 := (hT p hp).2.2.2.2
      exact (Nat.coprime_primes Nat.prime_three (hT p hp).1).mpr (by omega)
    have hd := hcop.mul_dvd_of_dvd_of_dvd h3 hdvdT
    have := Nat.le_of_dvd hpos hd
    calc 3 * (2 * a + 1) ^ T.card ≤ 3 * ∏ p ∈ T, p := Nat.mul_le_mul_left 3 hle
      _ ≤ 2 ^ a + 1 := this
  · rintro ⟨b, rfl⟩ p hp
    obtain ⟨hpp, -, -, hdv, hge⟩ := hT p hp
    obtain ⟨c, hc⟩ := hdv
    have hp4 : p % 4 = 1 := by
      have : p - 1 = 4 * (b * c) := by rw [hc]; ring
      omega
    refine ⟨hp4, ?_⟩
    have hm : 1 + p = 2 * ((1 + p) / 2) := by omega
    have hmo : ¬ 2 ∣ (1 + p) / 2 := by omega
    rw [hm, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hmo]

end ODStep_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1_H1.leaf
