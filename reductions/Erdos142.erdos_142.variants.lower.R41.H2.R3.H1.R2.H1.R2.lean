import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2_H1_R2

open Finset Real

/-- Choose an interval maximizing the count times the cubic log weight per unit
length, and translate its intersection back to an initial interval. -/
def H1 : Prop :=
  ∀ k N : ℕ, 0 < N → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree k →
    ∃ M : ℕ, 0 < M ∧ M ≤ N ∧ ∃ B : Finset ℕ, B ⊆ Icc 1 M ∧
      (B : Set ℕ).IsAPOfLengthFree k ∧
      (A.card : ℝ) * (log (N : ℝ)) ^ 3 * M ≤
        (B.card : ℝ) * (log (M : ℝ)) ^ 3 * N ∧
      (∀ m : ℕ, 2 ≤ m → m < M → ∀ a : ℕ,
        ((B ∩ Icc (a + 1) (a + m)).card : ℝ) * (log (m : ℝ)) ^ 3 * M ≤
          (B.card : ℝ) * (log (M : ℝ)) ^ 3 * m)

/-- The extremal estimate restricted to sets satisfying local count bounds
at every smaller interval length. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, 0 < M →
    ∀ B : Finset ℕ, B ⊆ Icc 1 M → (B : Set ℕ).IsAPOfLengthFree k →
      (∀ m : ℕ, 2 ≤ m → m < M → ∀ a : ℕ,
        ((B ∩ Icc (a + 1) (a + m)).card : ℝ) * (log (m : ℝ)) ^ 3 * M ≤
          (B.card : ℝ) * (log (M : ℝ)) ^ 3 * m) →
      (B.card : ℝ) * (log (M : ℝ)) ^ 3 ≤ D * M

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2.H1 := by
  intro extract estimate k hk
  obtain ⟨D, hD, bound⟩ := estimate k hk
  refine ⟨D, hD, ?_⟩
  intro N hN A hA hf hd
  obtain ⟨M, hM, _, B, hB, hfree, hweight, hlocal⟩ := extract k N hN A hA hf
  have upper := mul_le_mul_of_nonneg_right (bound M hM B hB hfree hlocal)
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have lower := mul_lt_mul_of_pos_right hd (show (0 : ℝ) < M by exact_mod_cast hM)
  exfalso
  linarith only [hweight, upper, lower]

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2_H1_R2
