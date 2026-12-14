import Mathlib

namespace OMA.S_mo_36837

/-- The Sturm-Liouville boundary form `(u v' - u' v)|_0^L` for the operator `-d^2/dx^2` on `[0, L]`. -/
def boundaryForm (u u' v v' : ℝ → ℝ) (L : ℝ) : ℝ :=
  (u L * v' L - u' L * v L) - (u 0 * v' 0 - u' 0 * v 0)

/-- Homogeneous separated Robin boundary condition `α * f(a) + β * f'(a) = 0` at a point `a`. -/
def satisfiesRobinAt (α β : ℝ) (f f' : ℝ → ℝ) (a : ℝ) : Prop :=
  α * f a + β * f' a = 0

/--
Core symmetry and eigenfunction orthogonality theorem for `-d^2/dx^2` on `[0, L]`
(MathOverflow 36837: "When can I use Fourier Series to solve the heat/wave equation on [0,L]?"):
For any `u, v : ℝ → ℝ` with derivatives `u', u''` and `v', v''` on `uIcc 0 L` (with `u'', v''`
continuous on `uIcc 0 L`), Green's identity holds:
`∫ x in (0 : ℝ)..L, (-u'' x) * v x - ∫ x in (0 : ℝ)..L, u x * (-v'' x) = boundaryForm u u' v v' L`.
Moreover, whenever `u` and `v` satisfy the same nontrivial homogeneous separated Robin boundary
conditions (including Dirichlet and Neumann) at `0` and `L`, the boundary form vanishes,
`-d^2/dx^2` is symmetric on `{u, v}`, and if `-u'' = λ u` and `-v'' = μ v` on `uIcc 0 L` with
`λ ≠ μ`, then `u` and `v` are `L^2`-orthogonal: `∫ x in (0 : ℝ)..L, u x * v x = 0`.
-/
theorem main :
    ∀ (L : ℝ) (u u' u'' v v' v'' : ℝ → ℝ),
      (∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt u (u' x) x) →
      (∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt u' (u'' x) x) →
      (∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt v (v' x) x) →
      (∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt v' (v'' x) x) →
      ContinuousOn u'' (Set.uIcc (0 : ℝ) L) →
      ContinuousOn v'' (Set.uIcc (0 : ℝ) L) →
      ((∫ x in (0 : ℝ)..L, (-u'' x) * v x) - (∫ x in (0 : ℝ)..L, u x * (-v'' x)) =
          boundaryForm u u' v v' L) ∧
      (∀ (α₀ β₀ α₁ β₁ : ℝ),
        (α₀ ≠ 0 ∨ β₀ ≠ 0) → (α₁ ≠ 0 ∨ β₁ ≠ 0) →
        satisfiesRobinAt α₀ β₀ u u' 0 → satisfiesRobinAt α₀ β₀ v v' 0 →
        satisfiesRobinAt α₁ β₁ u u' L → satisfiesRobinAt α₁ β₁ v v' L →
        boundaryForm u u' v v' L = 0 ∧
        (∀ (lam mu : ℝ), lam ≠ mu →
          (∀ x ∈ Set.uIcc (0 : ℝ) L, -u'' x = lam * u x) →
          (∀ x ∈ Set.uIcc (0 : ℝ) L, -v'' x = mu * v x) →
          ∫ x in (0 : ℝ)..L, u x * v x = 0)) := by
  sorry

end OMA.S_mo_36837
