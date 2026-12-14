import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2_H1_R1

/-- Cover an interval by translates of a progression-free shell subset and
assign each point to its first covering translate. Greedy covering costs a
factor proportional to the logarithm of the interval length. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 3 ≤ k → ∀ A : Finset ℕ,
    (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
    ∃ (r : ℕ) (f : ℕ → Fin r),
      (∀ i, {n : ℕ | n < 2 ^ j ∧ f n = i}.IsAPOfLengthFree k) ∧
      (r : ℝ) * ((A.filter fun n ↦ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)).card : ℝ) ≤
        C * (2 : ℝ) ^ j * ((j : ℝ) + 1)

/-- Quantitative van der Waerden bound in chromatic-number form. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (j r : ℕ) (f : ℕ → Fin r),
      (∀ i, {n : ℕ | n < 2 ^ j ∧ f n = i}.IsAPOfLengthFree k) →
      ((j : ℝ) + 1) ^ 4 ≤ B * r

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2.H1 := by
  rintro ⟨C, hC, hcover⟩ hchrom k hk hmod
  obtain ⟨B, hB, hbound⟩ := hchrom k hk hmod
  refine ⟨B * C, mul_nonneg hB hC, ?_⟩
  intro A hA j
  obtain ⟨r, f, hf, hr⟩ := hcover k hk A hA j
  let m : ℝ := ((A.filter fun n ↦ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)).card : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hx : 0 < (j : ℝ) + 1 := by positivity
  change m ≤ _
  apply (le_div_iff₀ (pow_pos hx 3)).2
  apply (le_of_mul_le_mul_right · hx)
  calc
    m * ((j : ℝ) + 1) ^ 3 * ((j : ℝ) + 1) = ((j : ℝ) + 1) ^ 4 * m := by ring
    _ ≤ (B * r) * m := mul_le_mul_of_nonneg_right (hbound j r f hf) hm
    _ = B * (r * m) := by ring
    _ ≤ B * (C * (2 : ℝ) ^ j * ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_left hr hB
    _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2_H1_R1
