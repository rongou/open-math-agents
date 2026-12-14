import OMAStatements.S_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem

/-!
# Positive power-law lower bound and the published upper bound
Credit: @queelius (Alexander Richard Towell), with OpenAI Codex assistance.
The power-law lower-bound hypothesis is the form audited in
OpenAI Math Counterexamples PR #78. The upper-bound hypothesis is the
quantitative statement of Cohen, Pohoata and Zakharov (arXiv:2409.07658).
-/

namespace OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1

open Filter
open OMA.S_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem (delta)

/-- An eventual positive power-law improvement over n⁻² implies the
logarithmic lower bound, with the original positive coefficient. -/
private theorem logLower_of_powerLower (delta : ℕ → ℝ) {c eta : ℝ}
    (heta : 0 < eta) (hc : 0 ≤ c)
    (hpower : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-2 + eta) ≤ delta n) :
    ∀ᶠ n : ℕ in atTop, c * Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤ delta n := by
  have habs := (isLittleO_log_rpow_atTop heta).bound (show (0 : ℝ) < 1 by norm_num)
  have habsNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually habs
  filter_upwards [habsNat, eventually_gt_atTop (0 : ℕ), hpower] with n hlog hn hbound
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog' : Real.log (n : ℝ) ≤ (n : ℝ) ^ eta := calc
    _ ≤ |Real.log (n : ℝ)| := le_abs_self _
    _ ≤ _ := by
      simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hn'.le _)]
        using hlog
  calc
    _ ≤ c * (n : ℝ) ^ eta / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog' hc) (by positivity)
    _ = c * (n : ℝ) ^ (-2 + eta) := by
      have he : eta - (2 : ℝ) = -2 + eta := by ring
      rw [mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_sub hn']
      simp only [Nat.cast_ofNat, he]
    _ ≤ delta n := hbound

def H1 : Prop :=
  ∃ c eta : ℝ, 0 < c ∧ 0 < eta ∧
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-2 + eta) ≤ delta n

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, delta n ≤ C / (n : ℝ) ^ (7 / 6 - ε)

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem.main := by
  rintro ⟨c, eta, hc, heta, hbound⟩ hupper
  exact ⟨⟨c, hc, logLower_of_powerLower delta heta hc.le hbound⟩, hupper⟩

end OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1
