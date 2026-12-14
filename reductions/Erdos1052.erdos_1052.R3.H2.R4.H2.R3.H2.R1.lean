import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R3_H2_R1

/-- Bound the odd part of the exponent of two in a unitary perfect number. -/
def H1 : Prop :=
  ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    a / 2 ^ a.factorization 2 ≤ U

/-- Some prime from a fixed initial interval divides the binary power sum. -/
def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∃ q ∈ (1 + 2 ^ padicValNat 2 n).primeFactors, q ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R3.H2 := by
  intro hOdd hPrime
  obtain ⟨U, hU⟩ := hOdd
  obtain ⟨P, hP⟩ := hPrime
  refine ⟨1 + 2 ^ (P * U), ?_⟩
  intro n hn a ha _ horder
  obtain ⟨q, hq, hqP⟩ := hP n hn
  have hprime := (Nat.mem_primeFactors.mp hq).1
  have hqpos := hprime.two_le
  have hstep := Nat.le_of_dvd (show 0 < q - 1 by omega) (horder q hq).2.2
  rw [pow_succ] at hstep
  have htwo : 2 ^ a.factorization 2 ≤ P := by omega
  have hodd : a / 2 ^ a.factorization 2 ≤ U := hU n hn
  have haBound : a ≤ P * U := by
    calc
      a = 2 ^ a.factorization 2 * (a / 2 ^ a.factorization 2) :=
        (Nat.mul_div_cancel' (Nat.ordProj_dvd a 2)).symm
      _ ≤ P * U := Nat.mul_le_mul htwo hodd
  refine ⟨1 + 2 ^ a, dvd_rfl, ?_, ?_⟩
  · intro p hp
    exact (Nat.le_of_dvd (by positivity) (Nat.mem_primeFactors.mp hp).2.1).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) haBound) 1)
  · exact Nat.le_self_pow (by decide) _

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R3_H2_R1
