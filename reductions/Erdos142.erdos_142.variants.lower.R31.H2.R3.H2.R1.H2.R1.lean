import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1
import Mathlib.Analysis.PSeries

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1_H2_R1

open Erdos142 Filter
open scoped Topology

/-- Partition an interval of even length into two translates of the shorter interval. -/
def H1 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → r k (2 * N) ≤ 2 * r k N

/-- The normalized extremal cardinalities have finite total mass over dyadic scales. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
    Summable (fun j : ℕ => (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1.H2 := by
  intro halves mass k hk ho
  let d (j : ℕ) := (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j
  have anti : Antitone d := by
    apply antitone_nat_of_succ_le
    intro j
    dsimp [d]
    rw [pow_succ (2 : ℝ)]
    have hn : r k (2 ^ (j + 1)) ≤ 2 * r k (2 ^ j) := by
      simpa only [pow_succ, mul_comm (2 ^ j) 2] using halves k (2 ^ j) hk
    have hr : (r k (2 ^ (j + 1)) : ℝ) ≤ 2 * (r k (2 ^ j) : ℝ) := by
      exact_mod_cast hn
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ (2 : ℝ) ^ j by positivity)]
  have nn (j : ℕ) : 0 ≤ d j := by dsimp [d]; positivity
  have condensed := (summable_condensed_iff_of_nonneg nn (fun ⦃_ _⦄ _ h => anti h)).mpr
    (mass k hk ho)
  exact condensed.tendsto_atTop_zero

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1_H2_R1
