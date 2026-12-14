import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1

-- Exclude a fixed residue class of prime bases at odd multiplicity.
def H1 : Prop :=
  ∃ a : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, Odd (n.factorization q) → ¬ 3 ^ a ∣ q + 1

-- Exclude odd multiplicities divisible by a fixed power of three at these bases.
def H2 : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q % 3 = 2 → Odd (n.factorization q) →
      ¬ 3 ^ b ∣ n.factorization q

lemma depth_lt {k m : ℕ} (h : ¬ 3 ^ k ∣ m) : m.factorization 3 < k := by
  by_contra! hle
  exact h ((pow_dvd_pow 3 hle).trans (Nat.ordProj_dvd m 3))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1.H3 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + b, fun n hn q hq hc ho => ?_⟩
  exact Nat.add_le_add (depth_lt (ha n hn q hq ho)).le (depth_lt (hb n hn q hq hc ho)).le

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1
