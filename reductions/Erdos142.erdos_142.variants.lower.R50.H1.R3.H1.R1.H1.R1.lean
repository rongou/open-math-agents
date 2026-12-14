import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1_H1_R1

/-- A dense progression-free set gives an economical coloring by covering
an interval with translates and assigning each point its first covering color. -/
def H1 : Prop :=
  ∀ k j : ℕ, 3 ≤ k → ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k →
    ∃ r : ℕ, ∃ f : ℕ → Fin r,
      (∀ c, ({x : ℕ | x < 2 ^ j ∧ f x = c} : Set ℕ).IsAPOfLengthFree k) ∧
      (r : ℝ) * ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
        8 * (j + 1 : ℝ) * (2 : ℝ) ^ j

/-- A quantitative multicolor van der Waerden bound on dyadic intervals. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ, ∀ f : ℕ → Fin r,
    (∀ c, ({x : ℕ | x < 2 ^ j ∧ f x = c} : Set ℕ).IsAPOfLengthFree k) →
      (j + 1 : ℝ) ^ 6 ≤ C * r

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1.H1 := by
  intro cover colors k hk
  obtain ⟨C, hC, bound⟩ := colors k hk
  refine ⟨8 * C, by positivity, ?_⟩
  intro A hA j
  obtain ⟨r, f, hf, cost⟩ := cover k j hk A hA
  let n : ℝ := (A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have combined := calc
    (j + 1 : ℝ) ^ 6 * n ≤ (C * r) * n := mul_le_mul_of_nonneg_right (bound j r f hf) hn
    _ = C * (r * n) := mul_assoc _ _ _
    _ ≤ C * (8 * (j + 1 : ℝ) * (2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left cost hC
  apply (le_div_iff₀ (by positivity)).2
  change n * (j + 1 : ℝ) ^ 5 ≤ 8 * C * 2 ^ j
  apply le_of_mul_le_mul_left (a := (j + 1 : ℝ)) _ (by positivity)
  linarith only [combined]

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1_H1_R1
