import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R1

open Erdos142

/-- At ordinary dyadic scales the extremal densities have finite total mass. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
    Summable (fun n : ℕ ↦ (r k (2 ^ n) : ℝ) / (2 : ℝ) ^ n)

/-- Splitting a doubled interval into halves bounds its extremal density. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    Antitone (fun n : ℕ ↦ (r k (2 ^ n) : ℝ) / (2 : ℝ) ^ n)

/-- The forward estimate in Cauchy condensation. -/
def H3 : Prop :=
  ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) → Antitone f → Summable f →
    Summable (fun j : ℕ ↦ (2 : ℝ) ^ j * f (2 ^ j))

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2.H1 := by
  intro hs hm hc k hk ho
  exact hc (fun n : ℕ ↦ (r k (2 ^ n) : ℝ) / (2 : ℝ) ^ n) (fun n ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (hm k hk) (hs k hk ho)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R1
