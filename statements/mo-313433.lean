import Mathlib

/-!
# Temperature ratios for heat equations on a moving half-line

MathOverflow user bm76 asks what can be deduced about the temperature ratio from the
diffusivity ratio alone. The moving domain is x ≤ c(t), the initial data are shared
and bounded above by exp(-x²), and the boundary is absorbing.

There is a single smooth nonnegative initial profile and a single nonconstant wall c(t)=t
for which every prescribed sequence of positive temperature ratios occurs, both when
the diffusivity ratio tends to zero and when it tends to infinity. Fix any t>0 and
−1≤x<t. The coefficients may depend on this observation point and on the prescribed
sequence. In particular this includes interior times in the original interval [0,1].

U D t x denotes temperature at position x and time t for diffusivity D. The classical
spatial derivatives and time derivative are included explicitly. The temperature is
jointly continuous on the closed domain, has the prescribed common initial profile
and vanishes at the moving boundary.

Original question: https://mathoverflow.net/questions/313433/ratio-of-solutions-to-two-heat-equations
-/
noncomputable section
open Set Topology Filter
namespace OMA.S_mo_313433

theorem main :
    ∃ (f : ℝ → ℝ) (U : ℝ → ℝ → ℝ → ℝ),
      ContDiff ℝ 2 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ Real.exp (-x^2)) ∧
      0 < f (-(5/2:ℝ)) ∧
      (∀ D > 0,
        ContinuousOn (fun p : ℝ × ℝ ↦ U D p.1 p.2) {p | 0 ≤ p.1 ∧ p.2 ≤ p.1} ∧
        (∀ x ≤ 0, U D 0 x = f x) ∧ (∀ t ≥ 0, U D t t = 0) ∧
        ∀ t > 0, ∀ x < t,
          0 < U D t x ∧ DifferentiableAt ℝ (U D t) x ∧
          DifferentiableAt ℝ (deriv (U D t)) x ∧
          HasDerivAt (fun v ↦ U D v x) (D * deriv (deriv (U D t)) x) t) ∧
      ∀ t > 0, ∀ x ≥ -1, x < t → ∀ r : ℕ → ℝ, (∀ n, 0 < r n) →
        (∃ α β : ℕ → ℝ, (∀ n, 0 < α n ∧ 0 < β n) ∧
          Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop atTop ∧
          Tendsto (fun n ↦ α n / β n) atTop (𝓝 0) ∧
          ∀ n, U (α n) t x / U (β n) t x = r n) ∧
        (∃ α β : ℕ → ℝ, (∀ n, 0 < α n ∧ 0 < β n) ∧
          Tendsto α atTop atTop ∧ Tendsto β atTop (𝓝 0) ∧
          Tendsto (fun n ↦ α n / β n) atTop atTop ∧
          ∀ n, U (α n) t x / U (β n) t x = r n) := by
  sorry

end OMA.S_mo_313433
