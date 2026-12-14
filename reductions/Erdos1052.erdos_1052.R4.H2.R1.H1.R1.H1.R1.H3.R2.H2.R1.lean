import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1

-- Exclude a fixed power of five from the linear factor.
def H1 : Prop :=
  ∃ a : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    5 ∣ 1 + q ^ n.factorization q → ¬ 5 ^ (a + 1) ∣ q + 1

-- Exclude a fixed power of five from the fourth cyclotomic polynomial.
def H2 : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    5 ∣ 1 + q ^ n.factorization q → ¬ 5 ^ (b + 1) ∣ q ^ 2 + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2.H2 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + b, fun n hn q hq hd => ?_⟩
  have hp : Nat.Prime 5 := by decide
  have hq' := (Nat.prime_of_mem_primeFactors hq).two_le
  have hm : q - 1 ≠ 0 := by omega
  have hfree : ¬ 5 ∣ q - 1 := by
    intro h
    have hmod : q ≡ 1 [MOD 5] := by
      change q % 5 = 1 % 5
      omega
    have he := hmod.pow (n.factorization q)
    simp only [one_pow] at he
    change q ^ n.factorization q % 5 = 1 % 5 at he
    omega
  have hlin := ha n hn q hq hd
  have hquad := hb n hn q hq hd
  rw [hp.pow_dvd_iff_le_factorization (by positivity)] at hlin hquad
  have hsplit : q ^ 4 - 1 = ((q - 1) * (q + 1)) * (q ^ 2 + 1) := by
    calc
      q ^ 4 - 1 = (q - 1 + 1) ^ 4 - 1 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = ((q - 1) * (q + 1)) * (q ^ 2 + 1) := by
        generalize hx : q - 1 = x
        have hqx : q = x + 1 := by omega
        subst q
        exact Nat.sub_eq_of_eq_add (by ring)
  rw [hsplit, Nat.factorization_mul (mul_ne_zero hm (by positivity)) (by positivity),
    Nat.factorization_mul hm (by positivity)]
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hfree, zero_add]
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1
