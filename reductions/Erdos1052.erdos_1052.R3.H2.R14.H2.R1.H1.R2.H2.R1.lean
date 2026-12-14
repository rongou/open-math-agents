import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2_H2_R1

-- Bound the number of prime-power factors in the unitary divisor product.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    n.factorization P = 1 → P ∣ 2 ^ padicValNat 2 n + 1 →
    r.Prime → 3 ≤ r → r < P → r ^ 2 ∣ n →
    n.primeFactors.card ≤ K

-- Bound the contribution from each individual prime power to the valuation at two.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    n.factorization P = 1 → P ∣ 2 ^ padicValNat 2 n + 1 →
    r.Prime → 3 ≤ r → r < P → r ^ 2 ∣ n →
    ∀ q ∈ n.primeFactors, padicValNat 2 (1 + q ^ n.factorization q) ≤ K

-- Take the valuation at two in the unitary divisor product formula.
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n + 1 =
      ∑ q ∈ n.primeFactors, padicValNat 2 (1 + q ^ n.factorization q)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2.H2 := by
  rintro ⟨K, hK⟩ ⟨B, hB⟩ hsum
  refine ⟨K * B, ?_⟩
  intro n P r hn a hP h5 hmax hv hs _ _ hr h3 hlt he
  have hp := Nat.prime_of_mem_primeFactors hr
  have hd := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr he
  have hc := hK n P r hn hP h5 hmax hv hs hp h3 hlt hd
  have hb := hB n P r hn hP h5 hmax hv hs hp h3 hlt hd
  calc
    a ≤ a + 1 := Nat.le_succ _
    _ = _ := hsum n hn
    _ ≤ ∑ _q ∈ n.primeFactors, B := Finset.sum_le_sum hb
    _ = n.primeFactors.card * B := by simp
    _ ≤ K * B := Nat.mul_le_mul_right B hc

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2_H2_R1
