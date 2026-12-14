import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1_H2_R1

open Real

/-- Quantitative Szemerédi bound for progression-free subsets of an interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ K c ε : ℝ, 0 < K ∧ 0 < c ∧ 0 < ε ∧
    ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
    (A.card : ℝ) / N ≤ K * exp (-(c * (log (N : ℝ)) ^ ε))

/-- A stretched exponential dominates the fourth moment on the positive half-line. -/
def H2 : Prop :=
  ∀ c ε : ℝ, 0 < c → 0 < ε → ∃ D : ℝ, ∀ t : ℝ, 0 ≤ t →
    exp (-(c * t ^ ε)) * t ^ 4 ≤ D

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1.H2 := by
  intro hcomb han k hk _
  obtain ⟨K, c, ε, hK, hc, hε, bound⟩ := hcomb k hk
  obtain ⟨D, moment⟩ := han c ε hc hε
  refine ⟨K * D + 1, ?_⟩
  intro N A hA hlarge hfree
  have ht : 0 ≤ log (N : ℝ) := by
    cases N with
    | zero => simp
    | succ n => exact log_nonneg (by exact_mod_cast Nat.succ_pos n)
  have h := mul_le_mul_of_nonneg_right (bound N A hA hfree)
    (show 0 ≤ log (N : ℝ) ^ 4 by positivity)
  rw [mul_assoc] at h
  have hupper := h.trans (mul_le_mul_of_nonneg_left (moment _ ht) hK.le)
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1_H2_R1
