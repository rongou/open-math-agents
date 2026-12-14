import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1_H2_R1

open Filter Real Erdos142

/-- A pair of parallel triples is determined by its two starts and
the middle term of the first triple. All three belong to the set. -/
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ),
    (∑ d ∈ Finset.Icc 1 N,
      (((A.filter (fun a => a + d ∈ A ∧ a + 2 * d ∈ A)).card : ℝ) ^ 2)) ≤
      (A.card : ℝ) ^ 3

/-- Quantitative density threshold forcing a progression in the interval. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (N : ℝ) < A.card * exp ((2 / 3 : ℝ) * (log (log (N : ℝ))) ^ 20) →
      ¬ (A : Set ℕ).IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1.H2 := by
  intro hcount hforce k hk hmod
  filter_upwards [hforce k hk hmod] with N hN
  intro A hA hfree
  have h := le_of_not_gt (fun hlarge => hN A hA hlarge hfree)
  apply (hcount N A).trans
  apply (le_div_iff₀ (by positivity)).2
  have hc := pow_le_pow_left₀ (by positivity) h 3
  rw [mul_pow] at hc
  convert hc using 1 <;> rw [← Real.exp_nat_mul, ← Real.exp_nat_mul] <;> congr 2 <;> ring

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1_H2_R1
