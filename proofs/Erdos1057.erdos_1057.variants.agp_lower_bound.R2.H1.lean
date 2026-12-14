import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2
import Mathlib

-- Step Erdos1057.erdos_1057.variants.agp_lower_bound.R2.H1: hypothesis H1 of reduction Erdos1057.erdos_1057.variants.agp_lower_bound.R2
-- Credit: @muhuuh
-- For real x ≥ N+1 let m = ⌊x⌋₊ ≥ N; the count up to x is the count up to m, and
-- (x^(2/7))^7 = x^2 < (m+1)^2 < C(m)^7; take 7-th roots.

open Filter

namespace OMA.B1Erdos1057agp

theorem bridge (Q : ℕ → Prop) (N : ℕ)
    (hN : ∀ m : ℕ, N ≤ m → (m + 1) ^ 2 < ({n : ℕ | Q n ∧ n ≤ m}.ncard) ^ 7) :
    ∀ᶠ x in atTop, (({n : ℕ | Q n ∧ (n : ℝ) ≤ x}.ncard : ℕ) : ℝ) > x ^ (2 / 7 : ℝ) := by
  filter_upwards [eventually_ge_atTop ((N : ℝ) + 1)] with x hx
  have hx0 : (0 : ℝ) ≤ x := by linarith [N.cast_nonneg (α := ℝ)]
  have h1 : x ^ (2 : ℕ) < (((⌊x⌋₊ : ℕ) : ℝ) + 1) ^ 2 :=
    pow_lt_pow_left₀ (Nat.lt_floor_add_one x) hx0 (by norm_num)
  have h2 : (x ^ (2 / 7 : ℝ)) ^ (7 : ℕ) = x ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast (x ^ (2 / 7 : ℝ)) 7, ← Real.rpow_mul hx0,
      ← Real.rpow_natCast x 2]
    norm_num
  simp only [← Nat.le_floor_iff hx0, gt_iff_lt]
  exact lt_of_pow_lt_pow_left₀ 7 (Nat.cast_nonneg _)
    (h2 ▸ h1.trans (by exact_mod_cast hN _ (Nat.le_floor (by linarith))))

end OMA.B1Erdos1057agp

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2.H1 := by
  rintro ⟨N, hN⟩
  exact OMA.B1Erdos1057agp.bridge _ N hN
