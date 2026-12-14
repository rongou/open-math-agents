import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1

open Filter Real Erdos142

/-- Group triples by positive common difference and apply Cauchy–Schwarz.
The square of a fiber size counts ordered pairs, including the diagonal. -/
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N →
    ((((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card : ℝ) ^ 2) ≤
      N * ∑ d ∈ Finset.Icc 1 N,
        (((A.filter (fun a => a + d ∈ A ∧ a + 2 * d ∈ A)).card : ℝ) ^ 2)

/-- Extremal bound for pairs of parallel triples. Each pair has three
parameters: the two starts and their common positive difference. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
      (∑ d ∈ Finset.Icc 1 N,
        (((A.filter (fun a => a + d ∈ A ∧ a + 2 * d ∈ A)).card : ℝ) ^ 2)) ≤
        (N : ℝ) ^ 3 / exp ((log (log (N : ℝ))) ^ 20) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3.H2 := by
  intro hCS hPairs k hk hres
  filter_upwards [hPairs k hk hres] with N hN
  intro A hA hfree
  have h := (hCS N A hA).trans (mul_le_mul_of_nonneg_left (hN A hA hfree) (by positivity))
  have heq : (N : ℝ) * ((N : ℝ) ^ 3 / exp ((log (log (N : ℝ))) ^ 20) ^ 2) =
      ((N : ℝ) ^ 2 / exp ((log (log (N : ℝ))) ^ 20)) ^ 2 := by ring
  rw [heq] at h
  exact le_of_sq_le_sq h (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1
