import Mathlib

/-!
# MathOverflow 334739: Limits of the wave equation with piecewise constant propagation speed

Source: https://mathoverflow.net/questions/334739
Credit: @YevhenDiachenko0

Equation (2) is `-ω² u = c(x)² u''` on ℝ. The post approximates `c` by `c_Δ(x) = c(iΔ)` for
`x ∈ [iΔ, (i+1)Δ)` (here `cApprox c Δ x = c (⌊x/Δ⌋ Δ)`), solves (2) with `c_Δ` exactly on each
cell, glued by the continuity conditions (u and u' continuous across interfaces), and asks whether
`u_Δ → u` as `Δ → 0⁺`. Conventions: `c` is a continuous positive speed (continuity is what makes the
post's `c = lim c_Δ` hold at every point and (2) classical); solutions may be complex valued
(as `exp(± iωx/c)`); `u` is a classical solution on ℝ; each `u_Δ` is C¹, solves (2) with `c_Δ`
off the grid `Δℤ`, and has the same Cauchy data as `u` at the point 0 (the 2-dimensional solution
spaces are matched by initial data). The claim: `u_Δ(x) → u(x)` for every `x`.
-/

namespace OMA.S_mo_334739

/-- The piecewise constant approximation `c_Δ` of the post: the value `c (iΔ)` on `[iΔ, (i+1)Δ)`. -/
noncomputable def cApprox (c : ℝ → ℝ) (Δ x : ℝ) : ℝ := c (⌊x / Δ⌋ * Δ)

/-- `u` solves equation (2), `-ω² u = a(x)² u''`, at every point outside the set `S`. -/
def Solves (a : ℝ → ℝ) (ω : ℝ) (S : Set ℝ) (u : ℝ → ℂ) : Prop :=
  ∀ x ∉ S, ∃ v : ℂ, HasDerivAt (deriv u) v x ∧ -((ω : ℂ) ^ 2) * u x = ((a x : ℝ) : ℂ) ^ 2 * v

theorem main : ∀ (c : ℝ → ℝ) (ω : ℝ), Continuous c → (∀ x, 0 < c x) →
    ∀ (u : ℝ → ℂ) (U : ℝ → ℝ → ℂ),
      Differentiable ℝ u → Solves c ω ∅ u →
      (∀ Δ > 0, ContDiff ℝ 1 (U Δ) ∧ Solves (cApprox c Δ) ω {x | ∃ k : ℤ, x = k * Δ} (U Δ) ∧
        U Δ 0 = u 0 ∧ deriv (U Δ) 0 = deriv u 0) →
      ∀ x, Filter.Tendsto (fun Δ => U Δ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (u x)) := by
  sorry

end OMA.S_mo_334739
