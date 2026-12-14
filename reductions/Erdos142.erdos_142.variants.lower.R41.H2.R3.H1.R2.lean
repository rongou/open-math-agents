import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2

open Finset Real

/-- Above the inverse cubic logarithmic density threshold one can double
the density on a shorter interval while retaining at least half the cube of its logarithmic length.
The cutoff constant absorbs the small scales. -/
def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 0 < N →
    ∀ A : Finset ℕ, A ⊆ Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
    D * N < (A.card : ℝ) * log (N : ℝ) ^ 3 →
    ∃ M : ℕ, 0 < M ∧ M < N ∧ ∃ B : Finset ℕ, B ⊆ Icc 1 M ∧
      (B : Set ℕ).IsAPOfLengthFree k ∧
      2 * ((A.card : ℝ) / N) ≤ (B.card : ℝ) / M ∧
      log (N : ℝ) ^ 3 ≤ 2 * log (M : ℝ) ^ 3

/-- Partial summation for a cubic logarithmic saving in prefix counts. -/
def H2 : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, ∀ A : Finset ℕ,
    (∀ N : ℕ, 0 < N →
      ((A ∩ Icc 1 N).card : ℝ) * log (N : ℝ) ^ 3 ≤ D * N) →
    ∑ n ∈ A, log (n : ℝ) / n ≤ C

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3.H1 := by
  intro hinc hsum
  refine ⟨1, by norm_num, ?_⟩
  intro k hk
  obtain ⟨D, hD, hstep⟩ := hinc k hk
  have bound (N : ℕ) : 0 < N → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree k →
      (A.card : ℝ) * log (N : ℝ) ^ 3 ≤ D * N := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro hN A hA hf
      by_contra! hbad
      obtain ⟨M, hM, hlt, B, hB, hfree, hd, hl⟩ := hstep N hN A hA hf hbad
      have pN : (0 : ℝ) < N := by exact_mod_cast hN
      have pM : (0 : ℝ) < M := by exact_mod_cast hM
      have lM : 0 ≤ log (M : ℝ) ^ 3 :=
        pow_nonneg (log_nonneg (by exact_mod_cast hM)) _
      have hupper := (div_le_iff₀ pM).mpr (ih M hlt hM B hB hfree)
      have hlower := (lt_div_iff₀ pN).mpr hbad
      rw [mul_div_right_comm] at hupper hlower
      have hprod := mul_le_mul_of_nonneg_left hl
        (div_nonneg (Nat.cast_nonneg A.card) pN.le)
      have hdens := mul_le_mul_of_nonneg_right hd lM
      linarith
  obtain ⟨C, hC⟩ := hsum D hD
  refine ⟨C, ?_⟩
  intro A hf
  simp only [rpow_one]
  apply hC A
  intro N hN
  apply bound N hN _ inter_subset_right
  intro s hs
  exact hf s (hs.trans (show (↑(A ∩ Icc 1 N) : Set ℕ) ⊆ ↑A from
    fun _ hx => (mem_inter.mp hx).1))

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2
