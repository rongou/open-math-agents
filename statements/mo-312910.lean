import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Defs

/-!
# Oriented Grassmannian `G⁺_{1, n}` is homeomorphic to the unit sphere `S^n`

Source: https://mathoverflow.net/questions/312910 (comment on the question).

In clarifying notation for oriented Grassmannians, the comment notes that the oriented
Grassmannian of oriented 1-dimensional subspaces of `ℝ^{n+1}` is the sphere `S^n` (for example
`G⁺_{1, 8} ≅ S^8`). We model `G⁺_{1, n}` as the quotient of `ℝ^{n+1} \ {0}`
(`{v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0}`) by positive scalar multiplication
(`u ≈ v ↔ ∃ r : ℝ, 0 < r ∧ u.1 = r • v.1`), equipped with the quotient topology, and state
that it is homeomorphic to the unit sphere `{v : EuclideanSpace ℝ (Fin (n + 1)) // ‖v‖ = 1}`.

Credit: @yhay81

Not stated here: the Chern-number identities for `Gr(2, 8)`, `Gr(2, 6)`, and `Gr(2, 5)`, or
their relation to degrees of homogeneous varieties in the subexceptional series.
-/

namespace OMA.S_mo_312910

/-- Equivalence relation identifying nonzero vectors in `ℝ^{n+1}` that lie on the same open
ray from the origin. -/
def posRaySetoid (n : ℕ) : Setoid {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0} where
  r u v := ∃ r : ℝ, 0 < r ∧ u.1 = r • v.1
  iseqv := {
    refl := fun u => ⟨1, one_pos, by simp⟩
    symm := by
      rintro u v ⟨r, hr, h⟩
      refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
      rw [h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    trans := by
      rintro u v w ⟨r, hr, h1⟩ ⟨s, hs, h2⟩
      exact ⟨r * s, mul_pos hr hs, by rw [h1, h2, mul_smul]⟩
  }

theorem main :
    ∀ n : ℕ,
      Nonempty (Quotient (posRaySetoid n) ≃ₜ
        {v : EuclideanSpace ℝ (Fin (n + 1)) // ‖v‖ = 1}) := by
  sorry

end OMA.S_mo_312910
