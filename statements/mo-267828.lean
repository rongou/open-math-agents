import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convexity of superlevel sets of log-concave kernels and the Euclidean heat kernel

Source: https://mathoverflow.net/questions/267828
Credit: @yhay81

The question asks whether level/superlevel sets of the heat kernel are convex, by
analogy with Green's functions on convex domains. As pointed out in the discussion
(citing Brascamp-Lieb), log-concavity of the heat kernel directly implies convexity
of all its superlevel sets.

We prove:
1. For any positive log-concave kernel `K` on a convex set `Ω` in a real vector space,
   every superlevel set `{x ∈ Ω | c ≤ K x}` is convex.
2. For any real normed space `E`, `d : ℕ`, and `t > 0`, the heat kernel
   `H(x, y) = (4πt)^{-d/2} exp(-‖x - y‖² / (4t))` is jointly log-concave in `(x, y)`
   (and log-concave in `x` for fixed `y`), so all its superlevel sets `{x | c ≤ H(x, y)}`
   and `{(x, y) | c ≤ H(x, y)}` are convex.
-/

namespace OMA.S_mo_267828

/-- Positive log-concave kernels have convex superlevel sets, and the heat kernel
`H_t(x, y) = (4πt)^{-d/2} exp(-‖x - y‖² / (4t))` is log-concave in `x` and jointly
in `(x, y)`, hence has convex superlevel sets. -/
theorem main :
    (∀ (E : Type) [AddCommGroup E] [Module ℝ E] (Ω : Set E) (K : E → ℝ),
      Convex ℝ Ω →
      (∀ x ∈ Ω, 0 < K x) →
      ConcaveOn ℝ Ω (fun x => Real.log (K x)) →
      ∀ c : ℝ, Convex ℝ {x ∈ Ω | c ≤ K x}) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) (t : ℝ),
      0 < t →
      let H : E × E → ℝ := fun p =>
        (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖p.1 - p.2‖ ^ 2) / (4 * t))
      ConcaveOn ℝ Set.univ (fun p => Real.log (H p)) ∧
      (∀ c : ℝ, Convex ℝ {p : E × E | c ≤ H p}) ∧
      (∀ (y : E) (c : ℝ), Convex ℝ {x : E | c ≤ H (x, y)})) := by
  sorry

end OMA.S_mo_267828
