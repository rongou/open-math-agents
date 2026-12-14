import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R3.H2.R2.H2.R1.H1
-- Shorter proof of the identical statement: port of the merged proof of Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R2.H2.R1.H1 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

/-!
# Absorbing a constant into a logarithmic power

For positive δ, the extra factor `(log p) ^ δ` eventually dominates any fixed C.
Replace C by this bound, then cancel the same factor from the denominator.

Credit: @sjortiz
-/

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1.H1 := by
  intro C δ hδ
  have hlog : Tendsto (fun p : ℕ => log (p : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop hδ).comp hlog
  filter_upwards [hlog.eventually_gt_atTop 0, hpow.eventually_ge_atTop C] with p hpos hC
  calc
    _ ≤ log (p : ℝ) ^ δ * p / log (p : ℝ) ^ (1 + 2 * δ) := by
      gcongr
      exact hC
    _ = _ := by
      rw [show 1 + 2 * δ = δ + (1 + δ) by ring, rpow_add hpos,
        mul_div_mul_left _ _ (rpow_pos_of_pos hpos δ).ne']
