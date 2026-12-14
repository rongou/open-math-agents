import Mathlib

/-!
# Gaps between abscissae for ordinary Dirichlet series

Eric Towers asks how far apart the ordinary and uniform convergence thresholds
can be and how their difference interacts with the absolute-to-uniform gap.
Write c, u and v for the three finite abscissae. Each is defined by convergence
on open right half-planes. The sum uses coefficient a(i) at the integer i+1.
Ordinary convergence uses partial sums in natural order.

The first gap takes every value in [0,1], already among series with u=v=1.
More generally, for each realized triple (c,u,v), every smaller nonnegative
first gap can be realized while keeping both u and v fixed. The statement also
identifies the thresholds with their infima and proves the elementary outer bound.

Source: https://mathoverflow.net/questions/281703
-/
noncomputable section
open Filter Complex Topology Finset
namespace OMA.S_mo_281703

/-- The weight n^(-s) at a positive real argument. -/
def weight (x : ℝ) (s : ℂ) : ℂ := Complex.exp (-(s * (Real.log x : ℝ)))

def halfPlane (r : ℝ) : Set ℂ := {s | r < s.re}

/-- A finite abscissa as a sharp half-plane threshold; the boundary may behave either way. -/
def Cut (P : ℝ → Prop) (b : ℝ) : Prop :=
  (∀ r, b < r → P r) ∧ (∀ r, r < b → ¬P r)

/-- Natural partial sums of an ordinary Dirichlet series, starting with integer 1. -/
def standardSum (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :=
  ∑ i ∈ range N, a i * weight ((i:ℝ)+1) s

def PointwiseHalf (a : ℕ → ℂ) (r : ℝ) := ∀ s ∈ halfPlane r, ∃ l : ℂ,
    Tendsto (fun n => standardSum a n s) atTop (𝓝 l)
def UniformHalf (a : ℕ → ℂ) (r : ℝ) := ∃ L : ℂ → ℂ,
    TendstoUniformlyOn (standardSum a) L atTop (halfPlane r)
def AbsoluteHalf (a : ℕ → ℂ) (r : ℝ) := ∀ s ∈ halfPlane r,
    Summable (fun i : ℕ => ‖a i * weight ((i:ℝ)+1) s‖)
def FiniteAbscissae (a : ℕ → ℂ) (c u v : ℝ) : Prop :=
    Cut (PointwiseHalf a) c ∧ Cut (UniformHalf a) u ∧ Cut (AbsoluteHalf a) v

theorem main :
    (∀ (a : ℕ → ℂ) (c u v : ℝ), FiniteAbscissae a c u v →
      c = sInf {r | PointwiseHalf a r} ∧ u = sInf {r | UniformHalf a r} ∧
      v = sInf {r | AbsoluteHalf a r} ∧ c ≤ u ∧ u ≤ v ∧ v-c ≤ 1) ∧
    (∀ g : ℝ, (0 ≤ g ∧ g ≤ 1) ↔ ∃ a : ℕ → ℂ, FiniteAbscissae a (1-g) 1 1) ∧
    (∀ (a : ℕ → ℂ) (c u v g : ℝ), FiniteAbscissae a c u v → 0 ≤ g → g ≤ u-c →
      ∃ b : ℕ → ℂ, FiniteAbscissae b (u-g) u v) := by
  sorry

end OMA.S_mo_281703
