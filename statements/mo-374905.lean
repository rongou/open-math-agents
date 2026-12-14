import Mathlib

/-!
# Two obstructions to extending the small-BV vanishing-viscosity theorem

Source: https://mathoverflow.net/questions/374905

On a finite interval, an initial trace alone does not determine a viscous solution,
even for a strictly hyperbolic linear system. On the line, a smooth conservative
system with a single state of lost strict hyperbolicity can fail the linear
small-total-variation estimate, even for compactly supported, arbitrarily small
initial data with support exactly `[-1,1]`. The weak identities use spatial tests
integrated from time zero, as obtained by testing the conservation law in space
and using the `L¹` initial trace. Spatial `L¹` integrability of the trajectories
would follow from the stability estimate against the zero solution. The upper bound
`2 * d` on initial variation suffices to rule out the estimate of Theorem 1,
equation (1.15), of Bianchini and Bressan (arXiv:math/0111321).
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace OMA.S_mo_374905

abbrev State := ℝ × ℝ

/-- Two distinct real eigenvalues of a real two-dimensional linear map. -/
def StrictHyperbolic (A : State →L[ℝ] State) : Prop :=
  ∃ a b : ℝ, a < b ∧
    (∃ p : State, p ≠ 0 ∧ A p = a • p) ∧
    (∃ q : State, q ≠ 0 ∧ A q = b • q)

/-- The componentwise equation for viscosity one, with linear flux `(0,v)`. -/
def IntervalSolution (U : ℝ → ℝ → State) : Prop :=
  (∀ t x : ℝ, 0 < t → x ∈ Ioo (-1 : ℝ) 1 →
    deriv (fun s => (U s x).1) t = deriv (deriv fun y => (U t y).1) x ∧
    deriv (fun s => (U s x).2) t + deriv (fun y => (U t y).2) x =
      deriv (deriv fun y => (U t y).2) x) ∧
  (∀ t x : ℝ, 0 < t → x ∈ Ioo (-1 : ℝ) 1 →
    DifferentiableAt ℝ (fun s => (U s x).1) t ∧
    DifferentiableAt ℝ (fun s => (U s x).2) t ∧
    DifferentiableAt ℝ (deriv fun y => (U t y).1) x ∧
    DifferentiableAt ℝ (deriv fun y => (U t y).2) x ∧
    DifferentiableAt ℝ (fun y => (U t y).1) x ∧
    DifferentiableAt ℝ (fun y => (U t y).2) x) ∧
  (∀ x ∈ Icc (-1 : ℝ) 1, U 0 x = 0 ∧
    Tendsto (fun t : ℝ => U t x) (𝓝[>] 0) (𝓝 0))

noncomputable def linearFlux (p : State) : State := (0, p.2)

noncomputable def flux (p : State) : State :=
  (p.1 ^ 3 / 3 + p.1 * p.2 ^ 2 + p.2, 0)

noncomputable def initial (d : ℝ) : ℝ → State := fun x =>
  (0, (Ioc (-1 : ℝ) 1).indicator (fun _ => d) x)

noncomputable def pairing (f φ : ℝ → ℝ) : ℝ := ∫ x, f x * φ x

/-- Weak conservation identities with the initial trace, tested on smooth compactly
supported functions of space. -/
def WeakSolution (d : ℝ) (U : ℝ → ℝ → State) : Prop :=
  Measurable (fun z : ℝ × ℝ => U z.1 z.2) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    pairing (fun x => (U t x).1) φ =
      ∫ s in (0 : ℝ)..t, pairing (fun x => (flux (U s x)).1) (deriv φ) ∧
    pairing (fun x => (U t x).2) φ = pairing (fun x => (initial d x).2) φ

theorem main :
    (ContDiff ℝ ∞ linearFlux ∧ (∀ p : State, StrictHyperbolic (fderiv ℝ linearFlux p)) ∧
      ∃ U V : ℝ → ℝ → State, IntervalSolution U ∧ IntervalSolution V ∧ U 1 0 ≠ V 1 0) ∧
    (ContDiff ℝ ∞ flux ∧ (∀ p : State, StrictHyperbolic (fderiv ℝ flux p) ↔ p ≠ 0) ∧
      (∀ d > 0, tsupport (initial d) = Icc (-1 : ℝ) 1 ∧
        eVariationOn (initial d) univ ≤ ENNReal.ofReal (2 * d)) ∧
      ∀ C ε : ℝ, 0 < C → 0 < ε →
        ∃ d ∈ Ioo (0 : ℝ) ε, ¬ ∃ U : ℝ → ℝ → State, WeakSolution d U ∧
          ∀ t ∈ Icc (0 : ℝ) 1, Integrable (U t) ∧
            eVariationOn (U t) univ ≤ ENNReal.ofReal (C * (2 * d))) := by
  sorry

end OMA.S_mo_374905
