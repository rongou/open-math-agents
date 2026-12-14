import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R3
import Mathlib

-- Source: reductions/Erdos931.erdos_931.variants.exists_prime.R3.lean
namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H1_R1

open Finset

private def Window (cut : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ k₁ k₂ n₁ n₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ → k₁ < n₁ → n₁ < 100000 →
    n₁ + k₁ ≤ n₂ → n₂ < 2 * n₁ →
    (∀ i ∈ Icc 1 k₁, ∀ p : ℕ, p.Prime → p ∣ n₁ + i → p < n₁) →
    (∀ j ∈ Icc 1 k₂, ∀ p : ℕ, p.Prime → p ∣ n₂ + j → p < n₁) →
    cut n₁ n₂ k₂ →
    (∀ i ∈ Icc 1 k₁, ∀ p : ℕ, p.Prime → p ∣ n₁ + i →
      ∃ j ∈ Icc 1 k₂, p ∣ (n₂ + j) - (n₁ + i) ∧ p + i ≤ n₂ - n₁ + k₂) →
    (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors ≠ (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors

def H1 : Prop := Window (fun a b l => b + l ≤ 2 * a)

def H2 : Prop := Window (fun a b l => 2 * a < b + l)

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_variants_exists_prime_R3.H1 := by
  intro near far k₁ k₂ n₁ n₂ hk hk' hlt limit gap bound sm₁ sm₂ same
  have hits : ∀ i ∈ Icc 1 k₁, ∀ p : ℕ, p.Prime → p ∣ n₁ + i →
      ∃ j ∈ Icc 1 k₂, p ∣ (n₂ + j) - (n₁ + i) ∧ p + i ≤ n₂ - n₁ + k₂ := by
    intro i hi p hp hd
    have mem : p ∈ (∏ a ∈ Icc 1 k₁, (n₁ + a)).primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨hp, hd.trans (dvd_prod_of_mem _ hi), ?_⟩
      exact prod_ne_zero_iff.mpr fun a ha => by omega
    rw [same] at mem
    obtain ⟨j,hj,hd'⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp
      (Nat.dvd_of_mem_primeFactors mem)
    have diff := Nat.dvd_sub hd' hd
    have hi' := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    have ple := Nat.le_of_dvd (by omega : 0 < n₂ + j - (n₁ + i)) diff
    exact ⟨j, hj, diff, by omega⟩
  by_cases h : n₂ + k₂ ≤ 2 * n₁
  · exact near k₁ k₂ n₁ n₂ hk hk' hlt limit gap bound sm₁ sm₂ h hits same
  · exact far k₁ k₂ n₁ n₂ hk hk' hlt limit gap bound sm₁ sm₂ (by omega) hits same

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H1_R1
