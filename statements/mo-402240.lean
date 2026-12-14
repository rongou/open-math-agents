import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-!
# Confused about the definition of the Kahn-Priddy map

Source: https://mathoverflow.net/questions/402240 (question body, first two paragraphs).
Credit: @yhay81

The Kahn-Priddy map starts from `i : ℝP^{n-1} → O(n)` sending a line `ℓ` to the reflection across
`ℓᗮ`, and the question observes that every such reflection has degree (determinant) `-1`. Here
we model `ℝ^n` as `EuclideanSpace ℝ (Fin n)` and represent a line `ℓ ∈ ℝP^{n-1}` by a unit vector
`u` (`‖u‖ = 1`), with the Householder reflection `householder u v = v - (2 * inner ℝ u v) • u`.
We state that for every unit vector `u`:
1. `householder (-u) = householder u` (so it depends only on the line `ℝ ∙ u`),
2. `householder u` preserves norms (hence defines an orthogonal transformation in `O(n)`),
3. `householder u ∘ₗ householder u = LinearMap.id` (involution),
4. `LinearMap.det (householder u) = -1`.

Not stated here: the one-point compactification extension `O(n) → Ω^n S^n`, the pointed mapping
adjunction, and the question's comparison with `ℝP^{n-1} → SO(n)`.
-/

namespace OMA.S_mo_402240

/-- The Householder reflection across `(ℝ ∙ u)ᗮ` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def householder {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := v - (2 * inner ℝ u v) • u
  map_add' v w := by
    simp only [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c v := by
    simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

theorem main :
    ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n)), ‖u‖ = 1 →
      householder (-u) = householder u ∧
      (∀ v : EuclideanSpace ℝ (Fin n), ‖householder u v‖ = ‖v‖) ∧
      (householder u).comp (householder u) = LinearMap.id ∧
      LinearMap.det (householder u) = -1 := by
  sorry

end OMA.S_mo_402240
