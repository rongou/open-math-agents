import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1

/-! Compare the weighted extremal counts with a logarithmic harmonic series. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1_H1_R1

open Erdos142

/-- A logarithmic density saving for finite progression-free sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 → ∃ C : ℝ, ∀ (n : ℕ) (S : Finset ℕ),
    S ⊆ Finset.Icc 1 (n + 1) → (S : Set ℕ).IsAPOfLengthFree k →
    (S.card : ℝ) ≤ C * (n + 1 : ℝ) / (Real.log (n + 2)) ^ 2

/-- The logarithmically weighted harmonic series converges at exponent two. -/
def H2 : Prop :=
  Summable (fun n : ℕ => 1 / ((n + 2 : ℝ) * (Real.log (n + 2)) ^ 2))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1.H1 := by
  intro hb hs k hk he
  obtain ⟨C, hC⟩ := hb k hk he
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (hs.mul_left C)
  intro n
  obtain ⟨S, hsub, hfree, hcard⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R42.exists_maximizer (k := k) (by omega) (n + 1)
  rw [hcard]
  change (S.card : ℝ) / ((n + 1 : ℝ) * (n + 2)) ≤
    C * (1 / ((n + 2 : ℝ) * (Real.log (n + 2)) ^ 2))
  apply (div_le_iff₀ (by positivity)).mpr
  refine (hC n S hsub hfree).trans_eq ?_
  have hl : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  field_simp [hl.ne', show (n : ℝ) + 2 ≠ 0 by positivity]

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1_H1_R1
