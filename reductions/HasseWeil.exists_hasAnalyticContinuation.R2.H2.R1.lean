import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R2

-- Credit: @Oceanswave

/-!
# Centered critical-line reflection reduction for Hasse-Weil analytic continuation

Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_R2.H2` (existence of a globally entire
completed `L`-function `Λ` matching `c ^ (-x) * Γ(x) ^ [K : ℚ] * E.LSeries x` for real `x > 2`)
to constructing a shifted completed `L`-function `Λ₀(z) = Λ(z + 1)` holomorphic only on the right
half-plane `Re z > -1/2` and satisfying the centered even/odd functional equation
`Λ₀ (-z) = w * Λ₀ z` (`w ^ 2 = 1`) on the vertical strip `-1/2 < Re z < 1/2`.

* `H1` (centered half-plane reflection extension): any function `Λ₀` holomorphic on `Re z > -1/2`
  with `Λ₀ (-z) = w * Λ₀ z` (`w ^ 2 = 1`) on `-1/2 < Re z < 1/2` extends via `s ↦ Λ₀ (s - 1)` to
  an entire function `Λ : ℂ → ℂ`.
* `H2`: existence of such a centered half-plane completed `L`-function `Λ₀` matching
  `c ^ (-(x + 1)) * Γ(x + 1) ^ [K : ℚ] * E.LSeries (x + 1)` on the real ray `x > 1`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_R2_H2_R1

def H1 : Prop :=
  ∀ (w : ℂ) (Λ₀ : ℂ → ℂ), w ^ 2 = 1 →
    DifferentiableOn ℂ Λ₀ {z : ℂ | -(1 / 2 : ℝ) < z.re} →
    (∀ z : ℂ, -(1 / 2 : ℝ) < z.re → z.re < (1 / 2 : ℝ) → Λ₀ (-z) = w * Λ₀ z) →
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ∀ x : ℝ, 2 < x → Λ x = Λ₀ ((x : ℂ) - 1)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ (c : ℝ) (w : ℂ) (Λ₀ : ℂ → ℂ),
      0 < c ∧ w ^ 2 = 1 ∧
      DifferentiableOn ℂ Λ₀ {z : ℂ | -(1 / 2 : ℝ) < z.re} ∧
      (∀ z : ℂ, -(1 / 2 : ℝ) < z.re → z.re < (1 / 2 : ℝ) → Λ₀ (-z) = w * Λ₀ z) ∧
      ∀ x : ℝ, 1 < x →
        Λ₀ x = (c : ℂ) ^ (-((x : ℂ) + 1)) *
          Complex.Gamma ((x : ℂ) + 1) ^ Module.finrank ℚ K * E.LSeries ((x : ℂ) + 1)

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_R2.H2 := by
  intro h1 h2 K _ _ E _
  obtain ⟨c, w, Λ₀, hc, hw, hdiff, hfe, heq⟩ := h2 K E
  obtain ⟨Λ, hΛ, hmatch⟩ := h1 w Λ₀ hw hdiff hfe
  refine ⟨c, Λ, hc, hΛ, fun x hx => ?_⟩
  rw [hmatch x hx]
  have hcast : ((x : ℂ) - 1) = ((x - 1 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, heq (x - 1) (by linarith)]
  have hadd : (((x - 1 : ℝ) : ℂ) + 1) = (x : ℂ) := by
    push_cast
    ring
  rw [hadd]

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_R2_H2_R1
