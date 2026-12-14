import OMAReductions.R_mo_199797_R1_H2_R1

-- Step mo-199797.R1.H2.R1.H2: hypothesis H2 of reduction mo-199797.R1.H2.R1
-- Credit: @NickPlaysCrypto
-- H2 := ∀ (k m : ℕ) (g w e z : ℝ), 2 ≤ k → 0 < m → 1 ≤ g → 0 ≤ w →     g - g / (2 * (k : ℝ)) ≤ ((3 / 4 : ℝ) * w) ^ (1 / (m : ℝ)) →     ((5 / 4 : ℝ) * w) ^ (1 / (m : ℝ)) ≤ g + g / (2 * (k : ℝ)) →     (3 / 4 : ℝ) * w ≤ e → e ≤ (5 / 4 : ℝ) * w →     |z - e ^ (1 / (m : ℝ))| ≤ 1 / (2 * (k : ℝ)) →     |z - g| ≤ g / (k : ℝ)

/-!
# Error transfer for `m`-th root approximations

Monotonicity of `x ↦ x ^ (1 / m)` on `[0, ∞)` sandwiches `e ^ (1 / m)` between the two endpoint
bounds `g ± g / (2k)`. Since `1 ≤ g`, the additive approximation error `1 / (2k)` is at most
`g / (2k)`, yielding `|z - g| ≤ g / k`.
-/

theorem OMA.solution : OMA.R_mo_199797_R1_H2_R1.H2 := by
  intro k m g w e z hk hm hg hw hlo hhi he_lo he_hi hz
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hexp : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have h34w : (0 : ℝ) ≤ (3 / 4 : ℝ) * w := by positivity
  have he_nonneg : (0 : ℝ) ≤ e := h34w.trans he_lo
  have hroot_lo : g - g / (2 * (k : ℝ)) ≤ e ^ (1 / (m : ℝ)) :=
    hlo.trans (Real.rpow_le_rpow h34w he_lo hexp)
  have hroot_hi : e ^ (1 / (m : ℝ)) ≤ g + g / (2 * (k : ℝ)) :=
    (Real.rpow_le_rpow he_nonneg he_hi hexp).trans hhi
  have hstep : 1 / (2 * (k : ℝ)) ≤ g / (2 * (k : ℝ)) :=
    div_le_div_of_nonneg_right hg (by positivity)
  have hhalf : g / (2 * (k : ℝ)) + g / (2 * (k : ℝ)) = g / (k : ℝ) := by
    field_simp
    ring
  rw [abs_le] at hz ⊢
  constructor <;> linarith
