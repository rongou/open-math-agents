import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Evolution of `|∇^k R|_g^2` under normalized Ricci flow on surfaces

Source: https://mathoverflow.net/questions/376654
Credit: @yhay81

Under normalized Ricci flow on a Riemannian surface, the metric evolves conformally by
`∂_t g = (r - R) g`, where `r` is the average scalar curvature and `R` is the scalar
curvature. At any fixed point, writing `g(t) = lam(t) g_0` with `lam'(t) = (r - R) lam(t)`
and `lam(t) ≠ 0`, a `(0, k)`-tensor `T(t)` (such as `∇^k R`) has squared norm
`|T(t)|_{g(t)}^2 = lam(t)⁻¹ ^ k * ⟪T(t), T(t)⟫_0` and evolving inner product
`⟨u, v⟩_{g(t)} = lam(t)⁻¹ ^ k * ⟪u, v⟫_0`.

We formalize the derivation of the second evolution identity asked in the question:
1. Differentiating `|T(t)|_{g(t)}^2` yields
   `k * (R - r) * |T(t)|_{g(t)}^2 + 2 * ⟨T'(t), T(t)⟩_{g(t)}`.
2. Combining this with the evolution `T'(t) = ΔT - r T(t) + Q` and the Bochner identity
   `Δ(|T|^2) = 2 ⟨ΔT, T⟩_g + 2 |∇T|_g^2` yields the exact `-(k + 2) r |T|_g^2` coefficient
   and the `+ k R |T|_g^2` term (absorbed into the `j = 0` quadratic term).
-/

namespace OMA.S_mo_376654

/-- Pointwise time-derivative identity for the squared norm of an evolving `(0, k)`-tensor
under a conformally evolving metric `g(t) = lam(t) g_0` with `lam'(t) = (r - R) lam(t)`. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (k : ℕ) (r R t : ℝ) (lam : ℝ → ℝ) (T : ℝ → E) (dT lapT Q : E)
      (lapNormSq gradNormSq : ℝ),
      lam t ≠ 0 →
      HasDerivAt lam ((r - R) * lam t) t →
      HasDerivAt T dT t →
      HasDerivAt (fun s => (lam s)⁻¹ ^ k * @inner ℝ E _ (T s) (T s))
        ((k : ℝ) * (R - r) * ((lam t)⁻¹ ^ k * @inner ℝ E _ (T t) (T t)) +
          2 * ((lam t)⁻¹ ^ k * @inner ℝ E _ dT (T t))) t ∧
      (dT = lapT - r • T t + Q →
        lapNormSq = 2 * ((lam t)⁻¹ ^ k * @inner ℝ E _ lapT (T t)) + 2 * gradNormSq →
        HasDerivAt (fun s => (lam s)⁻¹ ^ k * @inner ℝ E _ (T s) (T s))
          (lapNormSq - 2 * gradNormSq - ((k : ℝ) + 2) * r * ((lam t)⁻¹ ^ k * @inner ℝ E _ (T t) (T t)) +
            (k : ℝ) * R * ((lam t)⁻¹ ^ k * @inner ℝ E _ (T t) (T t)) +
            2 * ((lam t)⁻¹ ^ k * @inner ℝ E _ Q (T t))) t) := by
  sorry

end OMA.S_mo_376654
