import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1_H1_R1

open Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R40 (exists_maximizer apFree_iff)

/-- A dyadic interval set above the stretched exponential density threshold
contains four equally spaced terms with positive common difference. -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (j : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 (2 ^ j) →
      C * Real.exp (-c * (j : ℝ) ^ ε) * (2 : ℝ) ^ j < S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S

/-- Stretched exponential tails are summable for every positive exponent. -/
def H2 : Prop :=
  ∀ c ε : ℝ, 0 < c → 0 < ε →
    Summable fun j : ℕ => Real.exp (-c * (j : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1.H1 := by
  rintro ⟨C, c, ε, _, hc, hε, hforce⟩ hseries
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ ((hseries c ε hc hε).mul_left C)
  intro j
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer (k := 4) (by decide) (2 ^ j)
  change (r 4 (2 ^ j) : ℝ) / (2 : ℝ) ^ j ≤ C * Real.exp (-c * (j : ℝ) ^ ε)
  rw [hcard, div_le_iff₀ (by positivity)]
  exact le_of_not_gt fun h => (apFree_iff (by decide : 1 < 4)).mp hfree (hforce j S hS h)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1_H1_R1
