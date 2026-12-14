import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2
import Mathlib

/-!
# Separating powers of two from successor factorizations

When a successor is a power of two, a bound for that single prime
bounds the minimum. Otherwise both successors have odd prime factors
and the two remaining alternatives describe their possible origins.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2_H3_R1

open scoped BigOperators Classical

/-- Both odd parts are nontrivial, with their prime sources specified. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p * r ∣ 1 + q → 2 * p * r ∣ 1 + q → 29 ≤ q → ¬ 8 ∣ 1 + q →
        (1 + q).factorization 2 ≤ 2 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
        (∀ s ∈ S.erase q, ¬ p ∣ 1 + s) → (∀ s ∈ S.erase q, ¬ r ∣ 1 + s) →
        c.primeFactors.card + (1 + p).factorization 2 + (1 + r).factorization 2 +
          (S.card - 2) ≤ a + 1 →
        ordProj[2] (1 + p) * ordProj[2] (1 + r) ≤ 2 ^ (a - 1) →
        ordCompl[2] (1 + p) ≠ 1 → ordCompl[2] (1 + r) ≠ 1 →
        ((∃ l ∈ c.primeFactors, l ∣ ordCompl[2] (1 + p)) ∨
          (∃ z ∈ S, z ≠ p ∧ ¬ z ∣ 2 ^ a + 1 ∧ z ∣ ordCompl[2] (1 + p))) →
        ((∃ l ∈ c.primeFactors, l ∣ ordCompl[2] (1 + r)) ∨
          (∃ z ∈ S, z ≠ r ∧ ¬ z ∣ 2 ^ a + 1 ∧ z ∣ ordCompl[2] (1 + r))) →
        min (ordProj[2] (1 + p)) (ordProj[2] (1 + r)) ≤ B

/-- A bound for a single prime whose successor is a power of two. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2 ^ a + 1 → 29 ≤ q → (1 + q).factorization 2 ≤ 2 →
      ∀ p ∈ S, p ∣ 1 + q → ¬ p ∣ 2 ^ a + 1 →
        (∀ s ∈ S.erase q, ¬ p ∣ 1 + s) →
        ordCompl[2] (1 + p) = 1 →
        ordProj[2] (1 + p) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2.H3 := by
  intro h1 h2 c hc hpow
  obtain ⟨B1, hB1⟩ := h1 c hc hpow
  obtain ⟨B2, hB2⟩ := h2 c hc hpow
  refine ⟨max B1 B2, ?_⟩
  intro a S b u ha hS hSu hSp heq q hq hqa p r hp hr hpS hrS hpr hdvd h2dvd
    hq29 h8 hv2 hpa hra hps hrs hbud hprod hP hR
  by_cases hp1 : ordCompl[2] (1 + p) = 1
  · have hb := hB2 a S ha hS hSu hSp heq q hq hqa hq29 hv2 p hpS
      ((dvd_mul_right p r).trans hdvd) hpa hps hp1
    exact (min_le_left _ _).trans (hb.trans (le_max_right _ _))
  · by_cases hr1 : ordCompl[2] (1 + r) = 1
    · have hb := hB2 a S ha hS hSu hSp heq q hq hqa hq29 hv2 r hrS
        ((dvd_mul_left r p).trans hdvd) hra hrs hr1
      exact (min_le_right _ _).trans (hb.trans (le_max_right _ _))
    · exact (hB1 a S ha hS hSu hSp heq q hq hqa p r hp hr hpS hrS hpr hdvd h2dvd
        hq29 h8 hv2 hpa hra hps hrs hbud hprod hp1 hr1
        (hP.resolve_left hp1) (hR.resolve_left hr1)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2_H3_R1
