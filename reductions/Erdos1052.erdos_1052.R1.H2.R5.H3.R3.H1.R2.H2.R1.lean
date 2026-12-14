import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H1_R2
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

/-! Split the successor valuation into its value at the p-free exponent and its growth under raising to a power of p. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H1_R2_H2_R1

/-- Bound the valuation after removing the entire p-part of the exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) → 2 ≤ n.factorization p →
    ∀ q ∈ n.primeFactors, ∀ d k : ℕ, ¬ p ∣ d → d * p ^ k = n.factorization q →
      (q ^ d + 1).factorization p ≤ A

/-- Bound the p-part of the exponent on components contributing to p. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) → 2 ≤ n.factorization p →
    ∀ q ∈ n.primeFactors, p ∣ q ^ n.factorization q + 1 →
      (n.factorization q).factorization p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H1_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, fun n p hn hp hp2 hm he q hq => ?_⟩
  let e := n.factorization q
  let k := e.factorization p
  let d := e / p ^ k
  have hprime := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hprime⟩
  have hodd := hprime.odd_of_ne_two hp2
  have he0 : e ≠ 0 := by
    exact (Finsupp.mem_support_iff.mp (show q ∈ n.factorization.support from hq))
  have hdk : d * p ^ k = e := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self e p
  have hd : ¬ p ∣ d := Nat.not_dvd_ordCompl hprime he0
  change (1 + q ^ e).factorization p ≤ A + B
  rw [add_comm]
  by_cases h : p ∣ q ^ e + 1
  · have hb := hB n p hn hp hp2 hm he q hq h
    have ha := hA n p hn hp hp2 hm he q hq d k hd hdk
    rw [← hdk, pow_mul] at h ⊢
    have hbase : p ∣ q ^ d + 1 := by
      rw [← ZMod.natCast_eq_zero_iff] at h ⊢
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.pow_card_pow] using h
    have hx : ¬ p ∣ q ^ d := fun hx =>
      hprime.not_dvd_one ((Nat.dvd_add_iff_right hx).mpr hbase)
    have hl := padicValNat.pow_add_pow hodd hbase hx (hodd.pow : Odd (p ^ k))
    simp only [one_pow] at hl
    simp only [← Nat.factorization_def _ hprime] at hl
    rw [hl, Nat.factorization_pow_self hprime]
    exact Nat.add_le_add ha hb
  · rw [Nat.factorization_eq_zero_of_not_dvd h]
    exact Nat.zero_le _

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H1_R2_H2_R1
