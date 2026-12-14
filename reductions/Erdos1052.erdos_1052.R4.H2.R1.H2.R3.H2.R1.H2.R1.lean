import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1

/-! The surplus of the two-adic valuation over the number of odd prime
divisors pays for every odd prime power congruent to three modulo four. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 2 + 1 ≤ (n.primeFactors.erase 2).card + B

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ^ ((n.primeFactors.erase 2).card +
      (n.primeFactors.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card)
      ∣ 2 * n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1.H2 := by
  rintro ⟨B, hB⟩ hd
  refine ⟨B, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn.2
  have h := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 2 * n ≠ 0)).mp (hd n hn)
  rw [Nat.factorization_mul (by decide) hn0] at h
  simp [Nat.Prime.factorization_self Nat.prime_two] at h
  have hb := hB n hn
  apply Finset.card_image_le.trans
  refine (Finset.card_le_card (t := n.primeFactors.filter
    (fun q => q % 4 = 3 ∧ Odd (n.factorization q))) ?_).trans (by omega)
  intro q hq
  obtain ⟨hm, hres, _, _, ho⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hm, by omega, ho⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1_H2_R1
