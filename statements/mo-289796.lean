import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Yang-Mills connections with `|F_A|_g = K_g` on principal `S^1`-bundles over a surface

Source: https://mathoverflow.net/questions/289796
Credit: @yhay81

On a connected, oriented, compact Riemann surface `(M, g)` of constant positive Gaussian
curvature `K_g > 0` (so `χ(M) = 2` and Gauss-Bonnet gives `K_g * Area(M) = 2 π χ(M) = 4 π`),
the curvature 2-form of a connection `A` on a principal `S^1`-bundle `P → M` of Euler number
`e(P) ∈ ℤ` is `F_A = f dV_g`, where Chern-Weil theory fixes `∫_M f dV_g = 2 π e(P)`.

We formalize both the variational Yang-Mills characterization and the resulting topological
obstruction:
1. **Yang-Mills energy minimization (`d^* F_A = 0`):** on any finite measure space `(M, μ)` of
   positive total area `A = (μ Set.univ).toReal > 0`, every square-integrable curvature
   density `f` with `∫ f dμ = 2 π e` satisfies
   `∫ f^2 dμ ≥ (2 π e)^2 / A`, with equality (Yang-Mills minimizer) if and only if
   `f =ᵐ[μ] fun _ => 2 π e / A` (constant curvature density).
2. **Exact topological criterion (`|F_A|_g = K_g`):** combining the Yang-Mills constant
   `c = 2 π e / A` with Gauss-Bonnet `K_g * A = 2 π χ` (`K_g > 0`, `χ = 2`), we have
   `|c| = K_g` if and only if `e = 2 ∨ e = -2` (i.e. `|e(P)| = χ(M) = 2`, so `P` or `P^*`
   has the same Euler class as `TM`).
-/

namespace OMA.S_mo_289796

/-- Variational characterization of Yang-Mills connections on a circle bundle over a surface
(constant curvature density `c = 2π e / Area`) and the resulting equivalence
`|c| = K_g ↔ e = 2 ∨ e = -2` under Gauss-Bonnet `K_g * Area = 4π`. -/
theorem main :
    ∀ (M : Type) [MeasurableSpace M] (μ : MeasureTheory.Measure M)
      [MeasureTheory.IsFiniteMeasure μ] (f : M → ℝ) (e : ℤ) (K_g : ℝ),
      μ Set.univ ≠ 0 →
      0 < K_g →
      MeasureTheory.Integrable f μ →
      MeasureTheory.Integrable (fun x => (f x) ^ 2) μ →
      ∫ x, f x ∂μ = 2 * Real.pi * (e : ℝ) →
      let A : ℝ := (μ Set.univ).toReal
      let c : ℝ := 2 * Real.pi * (e : ℝ) / A
      ((2 * Real.pi * (e : ℝ)) ^ 2 / A ≤ ∫ x, (f x) ^ 2 ∂μ) ∧
      ((∫ x, (f x) ^ 2 ∂μ = (2 * Real.pi * (e : ℝ)) ^ 2 / A) ↔ f =ᵐ[μ] fun _ => c) ∧
      (K_g * A = 4 * Real.pi → (|c| = K_g ↔ e = 2 ∨ e = -2)) := by
  sorry

end OMA.S_mo_289796
