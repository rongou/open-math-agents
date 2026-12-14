import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H4.R2.H3 (Degrees 5, 6, 7)

Splits `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2.H3` (monic polynomials of degree `5 ≤ n ≤ 7`
with all critical values on the unit circle and at least two distinct critical values) into
the small-degree circle-to-line transfer and the three normalized real-line deficit bounds:

* `H1`: Small-degree circle-to-line transfer for `5 ≤ n ≤ 7` with thresholds
  `L_5 = 9/10`, `L_6 = 73/100`, `L_7 = 367/500`.
* `H2`: Quintic (`n = 5`) normalized real-line inverse deficit `> 9/10`.
* `H3`: Sextic (`n = 6`) normalized real-line inverse deficit `> 73/100`.
* `H4`: Septic (`n = 7`) normalized real-line inverse deficit `> 367/500`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1

open Polynomial MeasureTheory Set

/-- Circle-to-line transfer for degrees `5 ≤ n ≤ 7` from normalized real-line deficit bounds. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
      (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
      (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) →
      (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) →
      (if n = 5 then (9 / 10 : ℝ) else if n = 6 then (73 / 100 : ℝ) else (367 / 500 : ℝ)) <
        (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
          (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
      Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Quintic (`n = 5`) normalized real-line inverse deficit `> 9/10`. -/
def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 5 → F.coeff 4 = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) →
    (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) →
    (9 / 10 : ℝ) < (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((5 : ℝ) -
      (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))

/-- Sextic (`n = 6`) normalized real-line inverse deficit `> 73/100`. -/
def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) →
    (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) →
    (73 / 100 : ℝ) < (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((6 : ℝ) -
      (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))

/-- Septic (`n = 7`) normalized real-line inverse deficit `> 367/500`. -/
def H4 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) →
    (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) →
    (367 / 500 : ℝ) < (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((7 : ℝ) -
      (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2.H3 := by
  intro h1 h2 h3 h4 n hn5 hn7 q hq hdq hunit htwo
  interval_cases n
  · exact h1 5 (by decide) (by decide) (by simpa [H2] using h2) q hq hdq hunit htwo
  · exact h1 6 (by decide) (by decide) (by simpa [H3] using h3) q hq hdq hunit htwo
  · exact h1 7 (by decide) (by decide) (by simpa [H4] using h4) q hq hdq hunit htwo

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1
