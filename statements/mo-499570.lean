import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Basic

/-!
# The antipodal map on the real Stiefel manifold V_{n,2} is freely homotopic to the identity

Source: https://mathoverflow.net/questions/499570 (question body)

The question states that on the real Stiefel manifold `V_{n,2}` of orthonormal 2-frames in
`ℝ^n`, the antipodal map `a(v₁, v₂) = (-v₁, -v₂)` is freely homotopic to the identity map.

Conventions: `V_{n,2}` is modeled as `Stiefel2 n`, the subspace of
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` consisting of pairs `(v₁, v₂)` with
`‖v₁‖ = 1`, `‖v₂‖ = 1`, and `inner ℝ v₁ v₂ = 0`. Free homotopy is `ContinuousMap.Homotopy`.

Credit: @yhay81

Not stated: the projective Stiefel manifold `PV_{n,2}`, the function spaces `F(V_{n,2})`
and `F̂(V_{n,2})`, and the comparison of their sets of path components `π₀`.
-/

namespace OMA.S_mo_499570

/-- The real Stiefel manifold `V_{n,2}` of orthonormal 2-frames in `ℝ^n`. -/
abbrev Stiefel2 (n : ℕ) : Type :=
  { p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) //
    ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ inner ℝ p.1 p.2 = 0 }

/-- The antipodal map `(v₁, v₂) ↦ (-v₁, -v₂)` on `V_{n,2}`. -/
def antipodalMap (n : ℕ) : C(Stiefel2 n, Stiefel2 n) :=
  ⟨fun p => ⟨(-p.1.1, -p.1.2), by simp [p.2.1, p.2.2.1, p.2.2.2]⟩,
   (continuous_subtype_val.fst.neg.prodMk continuous_subtype_val.snd.neg).subtype_mk _⟩

theorem main :
    ∀ n : ℕ,
      Nonempty (ContinuousMap.Homotopy (ContinuousMap.id (Stiefel2 n)) (antipodalMap n)) := by
  sorry

end OMA.S_mo_499570
