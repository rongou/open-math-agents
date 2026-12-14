import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2_H1_R1

open Real

/-- Cover an interval by translates of a nonempty progression-free set,
then assign each point to the first translate covering it. -/
def H1 : Prop :=
  ∀ (k N : ℕ) (A : Finset ℕ), 2 ≤ N → A.Nonempty → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree k →
    ∃ (r : ℕ) (c : ℕ → Fin r),
      (∀ j, ({x : ℕ | x ∈ Finset.Icc 1 N ∧ c x = j}).IsAPOfLengthFree k) ∧
      (r : ℝ) * ((A.card : ℝ) / N) ≤ 8 * log N

/-- A quantitative multicolour van der Waerden bound for fixed odd length. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ B : ℝ, 0 < B ∧
    ∀ (N r : ℕ) (c : ℕ → Fin r), 2 ≤ N →
      (∀ j, ({x : ℕ | x ∈ Finset.Icc 1 N ∧ c x = j}).IsAPOfLengthFree k) →
      log (N : ℝ) ^ 3 ≤ B * r

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2.H1 := by
  intro cover ramsey k hk ho
  obtain ⟨B, hB, bound⟩ := ramsey k hk ho
  refine ⟨8 * B, by positivity, ?_⟩
  intro N A hsub hfree hlarge
  exfalso
  have hN : 2 ≤ N := by
    by_contra! h
    interval_cases N <;> simp_all <;> linarith
  have hn : A.Nonempty := by
    by_contra! he
    simp_all <;> linarith
  obtain ⟨r, c, hc, hr⟩ := cover k N A hN hn hsub hfree
  have h₁ := mul_le_mul_of_nonneg_right (bound N r c hN hc)
    (show 0 ≤ (A.card : ℝ) / N by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hr hB.le
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have h₃ := mul_lt_mul_of_pos_right hlarge hl
  nlinarith only [h₁, h₂, h₃]

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2_H1_R1
