import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A priori L² gradient bound and energy identity for Δ(f - g) = ((n-2)/(2(n-1))) μ(df, df - θ)

Source: https://mathoverflow.net/questions/387402

On a compact `n`-dimensional Riemannian manifold `(M, μ)` with a 1-form `θ = dg + η` in Hodge
decomposition (`η = δφ + h` coclosed, hence `L²`-orthogonal to every exact 1-form `df`), the
asker studies the nonlinear elliptic PDE
`Δ(f - g) = ((n - 2) / (2 * (n - 1))) * μ(df, df - θ)`
and asks about existence of solutions `f`.

Integrating the PDE over the compact manifold `M` eliminates the Laplacian (`∫_M Δ(f - g) = 0`),
yielding the global `L²` constraint `((n - 2) / (2 * (n - 1))) * ⟪df, df - (dg + η)⟫ = 0` in the
real inner product space `E` of `L²` 1-forms. This statement formalizes the exact consequences:
1. When `n = 2` or `η = 0` (`θ = dg` is exact), `df = dg` satisfies the constraint identically.
2. For every `n ≥ 3`, any solution `df` satisfying the integrated PDE and Hodge orthogonality
   `⟪df, η⟫ = 0` obeys:
   - the energy identity `‖df‖² = ⟪df, dg⟫`,
   - the sphere identity `‖df - (1 / 2) • dg‖ = (1 / 2) * ‖dg‖`,
   - the sharp a priori `L²` gradient bound `‖df‖ ≤ ‖dg‖`, with equality iff `df = dg`,
   - rigidity for coclosed `θ` (`dg = 0`): `df = 0` is the unique solution.

Credit: @yhay81

Not stated: PDE existence via elliptic regularity / Schauder fixed-point theorem or construction
of the Hodge decomposition `θ = dg + δφ + h` on a compact Riemannian manifold.
-/

namespace OMA.S_mo_387402

open scoped InnerProductSpace

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (n : ℕ) (df dg η : E),
      ((n = 2 ∨ η = 0) →
        ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) * ⟪dg, dg - (dg + η)⟫_ℝ = 0) ∧
      (3 ≤ n →
        ⟪df, η⟫_ℝ = 0 →
        ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) * ⟪df, df - (dg + η)⟫_ℝ = 0 →
        ‖df‖ ^ 2 = ⟪df, dg⟫_ℝ ∧
        ‖df - (1 / 2 : ℝ) • dg‖ = (1 / 2 : ℝ) * ‖dg‖ ∧
        ‖df‖ ≤ ‖dg‖ ∧
        (‖df‖ = ‖dg‖ ↔ df = dg) ∧
        (dg = 0 → df = 0)) := by
  sorry

end OMA.S_mo_387402
