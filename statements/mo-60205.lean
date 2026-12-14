import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Reverse engineering a metric from its properties

Source: https://mathoverflow.net/questions/60205
Credit: @yhay81

The question considers the product metric on `ℍ² × ℝ` in Fermi coordinates
`ds² = dρ² + cosh²(ρ) dt² + dz²` around a geodesic and doubts whether the boundary
of a constant-radius tube (`ρ = r > 0`) has a flat metric. As noted in Comment [0],
the *induced* metric on the tube boundary `ρ = r` IS intrinsically flat (isometric
to the Euclidean plane `ℝ²`), even though the boundary is not extrinsically flat
(totally geodesic) since `(d/dρ)(cosh² ρ)|_{ρ=r} = 2 cosh r sinh r > 0`.

We formalize the Fermi metric tensor `fermiMetric ρ (vρ, vt, vz) = vρ² + cosh²(ρ) vt² + vz²`,
its induced metric on the constant-radius slice `ρ = r`, and prove both parts:
1. For every `r : ℝ`, the map `Φ_r(t, z) = (cosh r * t, z)` is a bijection `ℝ × ℝ → ℝ × ℝ`
   whose differential pulls back the flat Euclidean metric `du² + dv²` identically to
   the induced tube metric `fermiMetric r (0, vt, vz) = cosh²(r) vt² + vz²`.
2. For every `r > 0`, the radial derivative of the tangential metric coefficient
   `ρ ↦ cosh(ρ)²` at `r` equals `2 cosh r sinh r > 0` (so the tube is not totally geodesic).
-/

namespace OMA.S_mo_60205

/-- Ambient Fermi metric quadratic form `dρ² + cosh²(ρ) dt² + dz²` on `ℍ² × ℝ`. -/
noncomputable def fermiMetric (ρ : ℝ) (v : ℝ × ℝ × ℝ) : ℝ :=
  v.1 ^ 2 + Real.cosh ρ ^ 2 * v.2.1 ^ 2 + v.2.2 ^ 2

/-- Standard flat Euclidean metric quadratic form `du² + dv²` on `ℝ²`. -/
def euclidMetric (w : ℝ × ℝ) : ℝ :=
  w.1 ^ 2 + w.2 ^ 2

/-- Coordinate chart `Φ_r(t, z) = (cosh r * t, z)` identifying the tube `ρ = r` with flat `ℝ²`. -/
noncomputable def tubeToPlane (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cosh r * p.1, p.2)

theorem main :
    (∀ r : ℝ,
        Function.Bijective (tubeToPlane r) ∧
        ∀ vt vz : ℝ,
          euclidMetric (tubeToPlane r (vt, vz)) = fermiMetric r (0, vt, vz)) ∧
    (∀ r : ℝ, 0 < r →
        HasDerivAt (fun ρ => Real.cosh ρ ^ 2) (2 * Real.cosh r * Real.sinh r) r ∧
        0 < 2 * Real.cosh r * Real.sinh r) := by
  sorry

end OMA.S_mo_60205
