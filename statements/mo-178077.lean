import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Homeomorph.Defs

/-!
# Poincaré compactification homeomorphism onto the open upper hemisphere

Source: https://mathoverflow.net/questions/178077 (question body).

The question recalls the Poincaré compactification embedding
`φ(x, y) = (x / √(1 + x² + y²), y / √(1 + x² + y²), 1 / √(1 + x² + y²))`,
which maps `ℝ²` onto the open upper hemisphere of `S²`. We state that this explicit map
defines a homeomorphism from `ℝ × ℝ` onto the open upper hemisphere
`{p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 ∧ 0 < p.2.2}`
with inverse `(u, v, w) ↦ (u / w, v / w)`.

Credit: @yhay81

Not stated here: the analyticity of `z^{n-1} φ_* X` for a degree-`n` polynomial vector field
`X`, or the open question about torus compactifications of planar vector fields.
-/

namespace OMA.S_mo_178077

/-- The open upper hemisphere of the unit sphere in `ℝ³`. -/
abbrev UpperHemisphere : Type :=
  {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 ∧ 0 < p.2.2}

theorem main :
    ∃ φ : (ℝ × ℝ) ≃ₜ UpperHemisphere,
      (∀ p : ℝ × ℝ,
        (φ p).1 = (p.1 / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2),
          p.2 / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2),
          1 / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2))) ∧
      (∀ q : UpperHemisphere,
        φ.symm q = (q.1.1 / q.1.2.2, q.1.2.1 / q.1.2.2)) := by
  sorry

end OMA.S_mo_178077
