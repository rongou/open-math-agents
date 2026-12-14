import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace OMA.S_mo_352852

/-!
# Regularity of Neumann Eigenfunctions at Vertices of Polygons (`mo-352852`)

Let `D ⊂ ℝ²` be a bounded polygonal domain with interior opening angle `θ₀ ∈ (0, 2π)` at a
vertex `p`, and let `φ` be a Neumann eigenfunction (`-Δ φ = λ φ`, `λ > 0`, `∂_n φ = 0` on
the two edges meeting at `p`).

In polar coordinates `(r, θ) ∈ (0, R) × (0, θ₀)` centered at `p`, separation of variables
yields the Fourier-Bessel expansion
  `φ(r, θ) = ∑_{k=0}^∞ c_k J_{ν_k}(√λ r) cos(ν_k θ)`,  `ν_k = k π / θ₀`.

1. **Vertex Critical Point**: At any corner with `sin θ₀ ≠ 0` (every convex corner `θ₀ ∈ (0, π)`),
   the two edge Neumann conditions force `∇φ(p) = 0`.
2. **Angular Neumann Eigenmodes & Polar Corner Modes**: Each `ψ_k(θ) = cos((k π / θ₀) θ)`
   satisfies `ψ_k'' + ν_k² ψ_k = 0` and `ψ_k'(0) = ψ_k'(θ₀) = 0`; each harmonic corner mode
   `h_k(r, θ) = r^{ν_k} cos(ν_k θ)` satisfies the polar Laplace equation
   `∂_{rr} h_k + r⁻¹ ∂_r h_k + r⁻² ∂_{θθ} h_k = 0`; and the leading `k = 0` Helmholtz mode
   `u₀(r) = 1 - (λ / 4) r²` satisfies `u₀''(r) + r⁻¹ u₀'(r) = -λ`.
3. **Optimal Modulus-of-Continuity Exponent**: The sharp Hölder exponent at a vertex of
   angle `θ₀ ∈ (0, 2π)` is `α_opt(θ₀) = min 2 (π / θ₀)`:
   - Acute/right corners (`0 < θ₀ ≤ π / 2`), including the **equilateral triangle**
     (`θ₀ = π / 3`, where `ν₁ = 3 > 2`): `α_opt(θ₀) = 2`, so `|φ(x) - φ(p)| = o(|x - p|^α)`
     holds for every `α < 2` (in particular for `1 < α < 2`) and fails at `α = 2` whenever
     `c₀ λ ≠ 0` (limit `|c₀| λ / 4 > 0`).
   - Obtuse convex corners (`π / 2 < θ₀ < π`): `α_opt(θ₀) = π / θ₀ ∈ (1, 2)`.
   - Re-entrant corners (`π < θ₀ < 2π`): `α_opt(θ₀) = π / θ₀ ∈ (1/2, 1)`.
-/

/-- Angular Neumann eigenvalue index `ν_k(θ₀) = k π / θ₀`. -/
noncomputable def neumannIndex (θ₀ : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * Real.pi / θ₀

/-- Angular Neumann eigenmode `ψ_k(θ) = cos(ν_k θ)` on `(0, θ₀)`. -/
noncomputable def angularMode (θ₀ : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  Real.cos (neumannIndex θ₀ k * θ)

/-- Leading `k = 0` radial Helmholtz quadratic profile `u₀(r) = 1 - (λ / 4) r²`. -/
noncomputable def radialHelmholtzQuad (lam r : ℝ) : ℝ :=
  1 - (lam / 4) * r ^ 2

/-- Leading two-mode corner expansion along polar coordinates `(r, θ)`:
`Φ(r, θ) = c₀ (1 - (λ / 4) r²) + c₁ r^{π / θ₀} cos((π / θ₀) θ)`. -/
noncomputable def cornerLeadingModel (θ₀ lam c₀ c₁ r θ : ℝ) : ℝ :=
  c₀ * radialHelmholtzQuad lam r + c₁ * r ^ (neumannIndex θ₀ 1) * angularMode θ₀ 1 θ

/-- Optimal modulus-of-continuity exponent `α_opt(θ₀) = min 2 (π / θ₀)` at a polygonal
vertex of interior angle `θ₀`. -/
noncomputable def optimalExponent (θ₀ : ℝ) : ℝ :=
  min 2 (Real.pi / θ₀)

/-- Main theorem for `mo-352852`:
1. Vertex critical point: for `0 < θ₀ < π`, any gradient vector `(v₁, v₂)` orthogonal to
   both edge normals `(0, 1)` and `(-sin θ₀, cos θ₀)` vanishes (`v₁ = 0 ∧ v₂ = 0`).
2. Angular Neumann modes: for `θ₀ > 0` and `k : ℕ`, `ψ_k` has derivative
   `-ν_k sin(ν_k θ)` vanishing at `θ = 0` and `θ = θ₀`, and second derivative `-ν_k² ψ_k(θ)`.
3. Polar harmonic corner modes & radial Helmholtz quadratic mode: for `θ₀ > 0`, `k : ℕ`,
   `r > 0`, `r ↦ r^{ν_k}` satisfies the radial-angular polar Laplace balance
   `ν_k (ν_k - 1) r^{ν_k - 2} + r⁻¹ (ν_k r^{ν_k - 1}) - r⁻² ν_k² r^{ν_k} = 0` via genuine
   `HasDerivAt`, and `radialHelmholtzQuad lam` satisfies `u₀''(r) + r⁻¹ u₀'(r) = -lam`.
4. Three-regime classification of `optimalExponent θ₀ = min 2 (π / θ₀)` on `(0, 2π)`,
   including `optimalExponent (π / 3) = 2` for an equilateral triangle.
5. Sharp `o(r^α)` asymptotics along the boundary ray `θ = 0`:
   - For every `θ₀ > 0`, `lam, c₀, c₁ : ℝ`, and `α < optimalExponent θ₀`,
     `|Φ(r, 0) - Φ(0, 0)| / r^α → 0` as `r → 0⁺`.
   - Equilateral triangle sharpness (`θ₀ = π / 3`, `lam > 0`, `c₀ ≠ 0`):
     `|Φ(r, 0) - Φ(0, 0)| / r^2 → |c₀| * lam / 4 > 0` as `r → 0⁺`.
   - Obtuse/re-entrant sharpness (`θ₀ > π / 2`, `c₁ ≠ 0`):
     `|Φ(r, 0) - Φ(0, 0)| / r^(π / θ₀) → |c₁| > 0` as `r → 0⁺`. -/
theorem main :
    (∀ θ₀ v₁ v₂ : ℝ, 0 < θ₀ → θ₀ < Real.pi →
      v₂ = 0 → -Real.sin θ₀ * v₁ + Real.cos θ₀ * v₂ = 0 → v₁ = 0 ∧ v₂ = 0) ∧
    (∀ (θ₀ : ℝ) (k : ℕ), 0 < θ₀ →
      (∀ θ, HasDerivAt (angularMode θ₀ k)
        (-neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * θ)) θ) ∧
      (-neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * 0) = 0) ∧
      (-neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * θ₀) = 0) ∧
      (∀ θ, HasDerivAt (fun t => -neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * t))
        (-(neumannIndex θ₀ k) ^ 2 * angularMode θ₀ k θ) θ)) ∧
    (∀ (θ₀ lam r : ℝ) (k : ℕ), 0 < θ₀ → 0 < r →
      HasDerivAt (fun s => s ^ neumannIndex θ₀ k)
        (neumannIndex θ₀ k * r ^ (neumannIndex θ₀ k - 1)) r ∧
      HasDerivAt (fun s => neumannIndex θ₀ k * s ^ (neumannIndex θ₀ k - 1))
        (neumannIndex θ₀ k * (neumannIndex θ₀ k - 1) * r ^ (neumannIndex θ₀ k - 2)) r ∧
      neumannIndex θ₀ k * (neumannIndex θ₀ k - 1) * r ^ (neumannIndex θ₀ k - 2) +
        r⁻¹ * (neumannIndex θ₀ k * r ^ (neumannIndex θ₀ k - 1)) -
        r⁻¹ ^ 2 * ((neumannIndex θ₀ k) ^ 2 * r ^ neumannIndex θ₀ k) = 0 ∧
      HasDerivAt (radialHelmholtzQuad lam) (-(lam / 2) * r) r ∧
      HasDerivAt (fun s => -(lam / 2) * s) (-(lam / 2)) r ∧
      -(lam / 2) + r⁻¹ * (-(lam / 2) * r) = -lam) ∧
    (optimalExponent (Real.pi / 3) = 2 ∧
      (∀ θ₀, 0 < θ₀ → θ₀ ≤ Real.pi / 2 → optimalExponent θ₀ = 2) ∧
      (∀ θ₀, Real.pi / 2 < θ₀ → θ₀ < Real.pi →
        optimalExponent θ₀ = Real.pi / θ₀ ∧ 1 < optimalExponent θ₀ ∧ optimalExponent θ₀ < 2) ∧
      (∀ θ₀, Real.pi < θ₀ → θ₀ < 2 * Real.pi →
        optimalExponent θ₀ = Real.pi / θ₀ ∧ 1 / 2 < optimalExponent θ₀ ∧ optimalExponent θ₀ < 1)) ∧
    ((∀ θ₀ lam c₀ c₁ α : ℝ, 0 < θ₀ → α < optimalExponent θ₀ →
        Filter.Tendsto
          (fun r => |cornerLeadingModel θ₀ lam c₀ c₁ r 0 - cornerLeadingModel θ₀ lam c₀ c₁ 0 0| /
            r ^ α)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      (∀ lam c₀ c₁ : ℝ, 0 < lam → c₀ ≠ 0 →
        Filter.Tendsto
          (fun r => |cornerLeadingModel (Real.pi / 3) lam c₀ c₁ r 0 -
            cornerLeadingModel (Real.pi / 3) lam c₀ c₁ 0 0| / r ^ (2 : ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (|c₀| * lam / 4)) ∧
        0 < |c₀| * lam / 4) ∧
      (∀ θ₀ lam c₀ c₁ : ℝ, Real.pi / 2 < θ₀ → c₁ ≠ 0 →
        Filter.Tendsto
          (fun r => |cornerLeadingModel θ₀ lam c₀ c₁ r 0 -
            cornerLeadingModel θ₀ lam c₀ c₁ 0 0| / r ^ (Real.pi / θ₀))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds |c₁|) ∧
        0 < |c₁|)) := by
  sorry

end OMA.S_mo_352852
