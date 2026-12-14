import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Resolvent coercivity and a priori energy estimate for the Helmholtz operator

Source: https://mathoverflow.net/questions/359135
Credit: @yhay81

The question (EDIT) reduces the boundary-value problem for the Helmholtz
equation `(-Δ - z) u = 0` on `Ω` with `z ∈ ℂ \ ℝ` and `u|_{∂Ω} = φ ∈ H^{3/2}(∂Ω)`
to solving `(-Δ - z) v = f ∈ L²(Ω)` with homogeneous boundary data and uniform
a priori bounds (comment 1).

This formalizes the operator-theoretic resolvent coercivity and energy estimate
for any symmetric non-negative operator `A` on a complex inner product space `H`
(such as `A = -Δ` on `H²(Ω) ∩ H¹₀(Ω)` with `⟨v, A v⟩ = ‖∇v‖²_{L²} ≥ 0`) and
any `z ∈ ℂ` with `z.im ≠ 0`:
1. `|z.im| * ‖v‖ ≤ ‖A v - z • v‖` (giving uniqueness / injectivity of `A - z I`);
2. `0 ≤ (inner ℂ v (A v)).re ≤ (1 / |z.im| + |z.re| / |z.im| ^ 2) * ‖A v - z • v‖ ^ 2`.
-/

namespace OMA.S_mo_359135

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (A : H →ₗ[ℂ] H) (z : ℂ),
      (∀ v : H, (inner ℂ v (A v)).im = 0 ∧ 0 ≤ (inner ℂ v (A v)).re) →
      z.im ≠ 0 →
      (∀ v : H, |z.im| * ‖v‖ ≤ ‖A v - z • v‖) ∧
      (∀ v : H, (inner ℂ v (A v)).re ≤
        (1 / |z.im| + |z.re| / |z.im| ^ 2) * ‖A v - z • v‖ ^ 2) ∧
      Function.Injective (fun v : H => A v - z • v) := by
  sorry

end OMA.S_mo_359135
