import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R2
import Mathlib

/-! Reduce exponent valuations to square divisibility at the even and odd components. -/
-- Source: reductions/Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H2.R3.H2.R2.lean

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R2_H1_R1

/-- High divisibility of the exponent at the prime two. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p q : ℕ, p.Prime → p ≠ 2 → q ∈ n.primeFactors → q ≠ p → q = 2 → p ^ 2 ∣ n.factorization q →
      p ∣ 1 + q ^ n.factorization q → padicValNat p (n.factorization q) ≤ A

/-- High divisibility of the exponents at the odd prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p q : ℕ, p.Prime → p ≠ 2 → q ∈ n.primeFactors → q ≠ p → q ≠ 2 → p ^ 2 ∣ n.factorization q →
      p ∣ 1 + q ^ n.factorization q → padicValNat p (n.factorization q) ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 1 (max A B), ?_⟩
  intro n hn hcard p q hp hp2 hq hqp hd
  by_cases hs : p ^ 2 ∣ n.factorization q
  · by_cases htwo : q = 2
    · exact (hA n hn hcard p q hp hp2 hq hqp htwo hs hd).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB n hn hcard p q hp hp2 hq hqp htwo hs hd).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · have he : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp hq
    have hlow : ¬ 2 ≤ padicValNat p (n.factorization q) :=
      fun h => hs ((padicValNat_dvd_iff_le_of_ne_one hp.ne_one he).mpr h)
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R2_H1_R1
