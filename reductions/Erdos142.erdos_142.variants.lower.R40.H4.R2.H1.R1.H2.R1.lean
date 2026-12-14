import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H2_R1

open Filter Erdos142

/-- Cauchy–Schwarz on the number of endpoint pairs with each given sum. -/
def H1 : Prop :=
  ∀ A : Finset ℕ,
    ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card ^ 2 ≤
      A.card * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card

/-- Quantitative additive-energy saving for sets avoiding a long progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ᶠ j : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (4 ^ j) →
    (A : Set ℕ).IsAPOfLengthFree k →
    (2 ^ ((Nat.log2 (j + 1)) ^ 100)) ^ 2 *
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ≤ (4 ^ j) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1.H2 := by
  intro hc he k hk
  filter_upwards [he k hk] with j hj
  intro A hA hf
  let n : ℕ := 4 ^ j
  let m : ℕ := 2 ^ ((Nat.log2 (j + 1)) ^ 100)
  let t := ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card
  let e := (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card
  have ha : A.card ≤ n := by simpa [n] using Finset.card_le_card hA
  have ht : t ^ 2 ≤ n * e := (hc A).trans (Nat.mul_le_mul_right e ha)
  have hE : m ^ 2 * e ≤ n ^ 3 := hj A hA hf
  have hs : (m * t) ^ 2 ≤ (n ^ 2) ^ 2 := calc
    (m * t) ^ 2 = m ^ 2 * t ^ 2 := mul_pow _ _ _
    _ ≤ m ^ 2 * (n * e) := Nat.mul_le_mul_left _ ht
    _ = n * (m ^ 2 * e) := by ring
    _ ≤ n * n ^ 3 := Nat.mul_le_mul_left n hE
    _ = (n ^ 2) ^ 2 := by ring
  rw [Nat.mul_comm 2 j, pow_mul]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hs

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H2_R1
