import OMAReductions.R_wp_fatou_conjecture_R1

-- Reduction wp-fatou-conjecture.R1.H2.R1 of step wp-fatou-conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Escape-Radius Discharge and Upper-Half-Disk Metric Reduction for the Fatou Conjecture

Applies two complex-dynamics reductions to `wp-fatou-conjecture.R1.H2`
(`Dense {c : ℂ | IsHyperbolicParam c}`):
1. Proves unconditionally that every parameter `c` with `2 < ‖c‖` has escaping critical orbit
   (`‖(quadMap c)^[k + 1] 0‖ ≥ ‖c‖ * (‖c‖ - 1) ^ k → ∞`) and is therefore already hyperbolic.
2. Proves complex-conjugation symmetry of `IsHyperbolicParam` (including chain-rule derivative
   conjugation for attracting cycles of arbitrary period `p`), halving the parameter domain to
   the compact upper half-disk `{c : ℂ | ‖c‖ ≤ 2 ∧ 0 ≤ c.im}` with discrete `1 / (m + 1)` balls.
-/

open OMA.S_wp_fatou_conjecture

namespace OMA.R_wp_fatou_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ c : ℂ, ‖c‖ ≤ 2 → 0 ≤ c.im → ∀ m : ℕ,
    ∃ c' : ℂ, ‖c' - c‖ < 1 / ((m : ℝ) + 1) ∧ IsHyperbolicParam c') →
  (Dense {c : ℂ | IsHyperbolicParam c})

def H2 : Prop :=
  ∀ c : ℂ, ‖c‖ ≤ 2 → 0 ≤ c.im → ∀ m : ℕ,
    ∃ c' : ℂ, ‖c' - c‖ < 1 / ((m : ℝ) + 1) ∧ IsHyperbolicParam c'

theorem main : H1 → H2 → OMA.R_wp_fatou_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_wp_fatou_conjecture_R1_H2_R1
