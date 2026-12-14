import OMAReductions.R_itp_gaussian_interference_channel_R1_H2_R1
import Mathlib

namespace OMA.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1

open OMA.S_itp_gaussian_interference_channel
open scoped BigOperators

def H1 : Prop :=
  ∀ (a b P₁ P₂ R₁ R₂ : ℝ),
    (a = 0 ∨ 1 ≤ a) → (b = 0 ∨ 1 ≤ b) → 0 < P₁ → 0 < P₂ → 0 ≤ R₁ → 0 ≤ R₂ →
    R₁ ≤ (1 / 2 : ℝ) * log2 (1 + P₁) →
    R₂ ≤ (1 / 2 : ℝ) * log2 (1 + P₂) →
    (1 ≤ a → R₁ + R₂ ≤ (1 / 2 : ℝ) * log2 (1 + P₁ + a ^ 2 * P₂)) →
    (1 ≤ b → R₁ + R₂ ≤ (1 / 2 : ℝ) * log2 (1 + P₂ + b ^ 2 * P₁)) →
    InGaussianHKRegion a b P₁ P₂ R₁ R₂

def H2 : Prop :=
  ∀ (a b P₁ P₂ R₁ R₂ : ℝ),
    (a = 0 ∨ 1 ≤ a) → (b = 0 ∨ 1 ≤ b) → 0 < P₁ → 0 < P₂ →
    InGaussianICAchievable a b P₁ P₂ R₁ R₂ →
    0 ≤ R₁ ∧ 0 ≤ R₂ ∧
    R₁ ≤ (1 / 2 : ℝ) * log2 (1 + P₁) ∧
    R₂ ≤ (1 / 2 : ℝ) * log2 (1 + P₂) ∧
    (1 ≤ a → R₁ + R₂ ≤ (1 / 2 : ℝ) * log2 (1 + P₁ + a ^ 2 * P₂)) ∧
    (1 ≤ b → R₁ + R₂ ≤ (1 / 2 : ℝ) * log2 (1 + P₂ + b ^ 2 * P₁))

def H3 : Prop :=
  ∀ (a b P₁ P₂ : ℝ),
    0 ≤ a → 0 ≤ b → 0 < P₁ → 0 < P₂ →
    ¬ ((a = 0 ∨ 1 ≤ a) ∧ (b = 0 ∨ 1 ≤ b)) →
    { r : ℝ × ℝ | InGaussianICAchievable a b P₁ P₂ r.1 r.2 } ⊆
      closure { r : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ r.1 r.2 }

theorem main : H1 → H2 → H3 → OMA.R_itp_gaussian_interference_channel_R1_H2_R1.H1 := by
  intro h1 h2 h3 a b P₁ P₂ ha hb hP₁ hP₂
  by_cases hreg : (a = 0 ∨ 1 ≤ a) ∧ (b = 0 ∨ 1 ≤ b)
  · intro r hr
    obtain ⟨hr1, hr2, hR1, hR2, hsum1, hsum2⟩ :=
      h2 a b P₁ P₂ r.1 r.2 hreg.1 hreg.2 hP₁ hP₂ hr
    exact subset_closure
      (h1 a b P₁ P₂ r.1 r.2 hreg.1 hreg.2 hP₁ hP₂ hr1 hr2 hR1 hR2 hsum1 hsum2)
  · exact h3 a b P₁ P₂ ha hb hP₁ hP₂ hreg

end OMA.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1
