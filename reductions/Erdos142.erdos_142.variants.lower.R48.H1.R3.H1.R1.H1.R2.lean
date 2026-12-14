import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1_H1_R2

/-- Quantitative progression bound for the density on one dyadic interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ r C : ℝ, 0 < r ∧ 2 * r < 1 ∧ 0 ≤ C ∧
    ∀ j t : ℕ, 2 ^ j ≤ t → ∀ A : Finset ℕ,
      A ⊆ Finset.Ico (2 ^ t) (2 ^ (t + 1)) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      (A.card : ℝ) ≤ (2 : ℝ) ^ t * (C * r ^ j)

/-- Summing a uniform dyadic density bound over a finite interval of exponents. -/
def H2 : Prop :=
  ∀ m L : ℕ, ∀ δ : ℝ, 0 ≤ δ → ∀ B : Finset ℕ,
    B ⊆ Finset.Ico (2 ^ m) (2 ^ (m + L)) →
    (∀ t ∈ Finset.Ico m (m + L),
      ((B ∩ Finset.Ico (2 ^ t) (2 ^ (t + 1))).card : ℝ) ≤ (2 : ℝ) ^ t * δ) →
    ∑ n ∈ B, (1 : ℝ) / n ≤ (L : ℝ) * δ

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1.H1 := by
  intro density sumBound k hk
  obtain ⟨r, C, hr, hlt, hC, hcard⟩ := density k hk
  refine ⟨2 * r, C, by positivity, hlt, hC, ?_⟩
  intro j B hB hfree
  have endpoint : 2 ^ j + 2 ^ j = (2 : ℕ) ^ (j + 1) := by rw [pow_succ]; omega
  have mass := sumBound (2 ^ j) (2 ^ j) (C * r ^ j) (by positivity) B (by rwa [endpoint])
  calc
    _ ≤ _ := mass fun t ht => hcard j t (Finset.mem_Ico.mp ht).1 _
      (fun n hn => (Finset.mem_inter.mp hn).2)
      (fun ⟨a, d, hd, hall⟩ => hfree ⟨a, d, hd, fun i hi => (Finset.mem_inter.mp (hall i hi)).1⟩)
    _ = _ := by push_cast; rw [mul_pow]; ring

end OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1_H1_R2
