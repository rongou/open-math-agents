import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# First variation and Euler-Lagrange multiplier for p-harmonic unit vector fields

Source: https://mathoverflow.net/questions/273908
Credit: @yhay81

For a unit vector field `X : (M, g) → (TM, g_s)` (`‖X‖ = 1`) on an `n`-dimensional
Riemannian manifold (`n ≥ 1`), the Sasaki-metric `p`-energy density is
`e_p(X) = (1 / p) (n + ‖∇X‖²)^{p / 2}`.
The question asks for the Euler-Lagrange equation of `E_p(X) = ∫_M e_p(X) dVol_g`
restricted to unit vector fields (`‖X‖ = 1`).

We formalize the two exact variational ingredients:
1. First variation of the `p`-energy density: for `n ≥ 1`, `p > 0`, and vectors `A, B`
   in a real inner product space,
   `(d/dt)|_{t=0} (1/p) (n + ‖A + t • B‖²)^{p/2} = (n + ‖A‖²)^{p/2 - 1} ⟨A, B⟩`.
2. Unit-sphere Lagrange multiplier characterization: for a unit vector `x` (`‖x‖ = 1`),
   a vector `w` is orthogonal to every tangent variation `v ⊥ x` if and only if
   `w = ⟨w, x⟩ • x`; in particular, whenever `⟨w, x⟩ = -(n + ‖A‖²)^{p/2 - 1} ‖A‖²`
   and `w ⊥ x^⊥`, we obtain `w = (-(n + ‖A‖²)^{p/2 - 1} ‖A‖²) • x`.
-/

namespace OMA.S_mo_273908

/-- First variation of the Sasaki `p`-energy density `(1/p)(n + ‖A + t B‖²)^{p/2}` at `t = 0`,
and exact unit-sphere Lagrange multiplier characterization for `p`-harmonic unit vector fields. -/
theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (n : ℕ) (p : ℝ) (A B : E),
      1 ≤ n → 0 < p →
      HasDerivAt (fun t : ℝ => (1 / p) * ((n : ℝ) + ‖A + t • B‖ ^ 2) ^ (p / 2))
        (((n : ℝ) + ‖A‖ ^ 2) ^ (p / 2 - 1) * inner ℝ A B) 0) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x w : E),
      ‖x‖ = 1 →
      ((∀ v : E, inner ℝ x v = 0 → inner ℝ w v = 0) ↔ w = (inner ℝ w x) • x)) := by
  sorry

end OMA.S_mo_273908
