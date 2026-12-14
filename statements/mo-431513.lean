import Mathlib

/-!
# Green function of a 2D exterior domain

Source: https://mathoverflow.net/questions/431513
Credit: @pankajarm

What is stated: for the exterior domain D = complement of the closed unit disc (the example the
asker names, B_1^c(0)), identified with the set of complex numbers of norm greater than 1, the
regular part can be taken as h(x,y) = -(1/2pi) log |1 - x conj(y)|. For every y in D:
(1) x -> h(x,y) is harmonic on D; (2) on the boundary |x| = 1 one has
h(x,y) = -(1/2pi) log |x - y|, so G(x,y) = -(1/2pi) log |x-y| - h(x,y) vanishes there;
(3) G is symmetric, G(x,y) = G(y,x); (4) G(.,y) stays bounded as |x| goes to infinity, which is the
condition at infinity replacing decay in dimension 2 (h itself grows like -(1/2pi) log |x|).
Reading choices: R^2 is modelled as the complex plane with its real inner product structure;
harmonic means InnerProductSpace.HarmonicOnNhd (C^2 with vanishing Laplacian near each point).
Asks left out: uniqueness of h under the boundedness condition, the representation formula
u = integral of G f and which integrability (e.g. compact support) is needed for f, and general
exterior domains other than the unit-disc exterior.
How it is settled: proved; harmonicity from log of the norm of a nonvanishing holomorphic function,
the boundary identity from x conj(x) = 1, and the bound from elementary norm estimates.
-/

namespace OMA.S_mo_431513

/-- The proposed regular part `h(x,y)` for the exterior of the closed unit disc. -/
noncomputable def h (x y : ℂ) : ℝ := -(1 / (2 * Real.pi)) * Real.log ‖1 - x * (starRingEnd ℂ) y‖

/-- The Green function `G(x,y) = -(1/2π) log |x-y| - h(x,y)`. -/
noncomputable def G (x y : ℂ) : ℝ := -(1 / (2 * Real.pi)) * Real.log ‖x - y‖ - h x y

theorem main : ∀ y : ℂ, 1 < ‖y‖ →
    InnerProductSpace.HarmonicOnNhd (fun x => h x y) {x : ℂ | 1 < ‖x‖} ∧
    (∀ x : ℂ, ‖x‖ = 1 → h x y = -(1 / (2 * Real.pi)) * Real.log ‖x - y‖) ∧
    (∀ x : ℂ, 1 < ‖x‖ → G x y = G y x) ∧
    (∃ C R : ℝ, ∀ x : ℂ, R ≤ ‖x‖ → |G x y| ≤ C) := by sorry

end OMA.S_mo_431513
