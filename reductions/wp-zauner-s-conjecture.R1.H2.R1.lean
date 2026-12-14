import OMAReductions.R_wp_zauner_s_conjecture_R1
import Mathlib

/-!
# Dimension `d = 3` Hesse-Fiducial Split for Zauner's Conjecture

Splits the `3 ≤ d` Weyl–Heisenberg single-displacement SIC-POVM obligation
(`OMA.R_wp_zauner_s_conjecture_R1.H2`) into the `d = 3` case (`H1`, solved by the Hesse fiducial
vector `(0, 1, -1) / √2`) and the remaining `4 ≤ d` cases (`H2`).
-/

namespace OMA.R_wp_zauner_s_conjecture_R1_H2_R1

open Complex OMA.S_wp_zauner_s_conjecture

def H1 : Prop :=
  ∃ φ : ZMod 3 → ℂ, herm 3 φ φ = 1 ∧
    ∀ c : ZMod 3 × ZMod 3, c ≠ (0, 0) →
      ‖herm 3 φ (displace 3 c.1 c.2 φ)‖ ^ 2 = 1 / ((3 : ℝ) + 1)

def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ [NeZero d], ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧
    ∀ c : ZMod d × ZMod d, c ≠ (0, 0) →
      ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_wp_zauner_s_conjecture_R1.H2 := by
  intro h1 h2 d hd inst
  by_cases hd3 : d = 3
  · subst hd3
    have hinst : inst = (inferInstance : NeZero 3) := Subsingleton.elim _ _
    rw [hinst]
    simpa [H1] using h1
  · exact h2 d (by omega)

end OMA.R_wp_zauner_s_conjecture_R1_H2_R1
