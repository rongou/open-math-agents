import Mathlib

/-!
# Multiple zeros of a primitive L-function

Source: https://mathoverflow.net/questions/84154 (Y. Zhao)
Credit: @Eloitor

The question asks for the motivation behind a conjecture. We state that conjecture.
We interpret primitive L-functions in the Selberg class and take nontrivial zeros,
as in Barrett et al., *Gaps between zeros of GL(2) L-functions*, §1 after (1.6)
and §4 (https://arxiv.org/abs/1410.7765).

We use the normalization of Kaczorowski and Perelli, Publ. RIMS 53 (2017), p. 339
(https://doi.org/10.4171/PRIMS/53-2-5). The first coefficient is one and the
internal shift vanishes. This pins down the central point at 1/2, since an
imaginary translation of an entire L-function also translates its zeros.
Primitivity is tested against factors in the full Selberg class.

Taking the meromorphic order of the completion counts nontrivial zeros with
multiplicity. It accounts for cancellations at gamma poles and ignores the
arbitrary point value assigned at a pole. No location of the zeros on the
critical line is assumed.
-/

namespace OMA.S_mo_84154

/-- Archimedean data for the functional equation. -/
structure GammaData where
  r : ℕ
  Q : ℝ
  weight : Fin r → ℝ
  shift : Fin r → ℂ
  Q_pos : 0 < Q
  weight_pos : ∀ j, 0 < weight j
  shift_re : ∀ j, 0 ≤ (shift j).re

noncomputable def GammaData.complete (D : GammaData) (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  (D.Q : ℂ) ^ s * (∏ j, Complex.Gamma ((D.weight j : ℂ) * s + D.shift j)) * F s

/-- Removing the possible pole at one gives an entire function of finite order. -/
def FiniteOrderContinuation (F : ℂ → ℂ) : Prop :=
  ∃ (m : ℕ) (g : ℂ → ℂ) (C ρ : ℝ), 0 < C ∧ 0 < ρ ∧ Differentiable ℂ g ∧
    (∀ s, s ≠ 1 → g s = (s - 1) ^ m * F s) ∧
    ∀ s, ‖g s‖ ≤ C * Real.exp (‖s‖ ^ ρ)

/-- The logarithm has a Dirichlet series supported on prime powers. -/
def EulerProduct (F : ℂ → ℂ) : Prop :=
  ∃ (b : ℕ → ℂ) (C θ : ℝ), 0 < C ∧ θ < 1 / 2 ∧
    (∀ n, ¬ IsPrimePow n → b n = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ θ) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ F s = Complex.exp (LSeries b s)

/-- The open strip avoids poles on both sides. Equality there determines the
meromorphic functional equation everywhere by analytic continuation. -/
def Reflection (D : GammaData) (F : ℂ → ℂ) : Prop :=
  ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ s : ℂ, 0 < s.re → s.re < 1 →
    D.complete F s = ω * star (D.complete F (1 - star s))

/-- Selberg's axioms, with the Dirichlet series and its continuation recorded together. -/
structure SelbergFunction where
  F : ℂ → ℂ
  a : ℕ → ℂ
  gamma : GammaData
  first : a 1 = 1
  series : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (F s)
  continuation : FiniteOrderContinuation F
  reflection : Reflection gamma F
  ramanujan : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ ε
  euler : EulerProduct F

/-- Test identities on the half-plane of absolute convergence. -/
def IsUnitSeries (L : SelbergFunction) : Prop :=
  ∀ s : ℂ, 1 < s.re → L.F s = 1

def Primitive (L : SelbergFunction) : Prop :=
  ¬ IsUnitSeries L ∧ ∀ A B : SelbergFunction,
    (∀ s : ℂ, 1 < s.re → L.F s = A.F s * B.F s) → IsUnitSeries A ∨ IsUnitSeries B

/-- Only the central point may be a multiple nontrivial zero. -/
theorem main :
    ∀ L : SelbergFunction, Primitive L → (∑ j, (L.gamma.shift j).im) = 0 →
      ∀ s : ℂ, s ≠ 1 / 2 → meromorphicOrderAt (L.gamma.complete L.F) s ≤ 1 := by
  sorry

end OMA.S_mo_84154
