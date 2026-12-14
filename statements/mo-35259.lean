import Mathlib.Analysis.Convex.Topology

/-!
# Basic properties of the permutohedron (S_n-orbit polytope)

Source: https://mathoverflow.net/questions/35259 (question comments: the characterization of the
moment polytope of a flag manifold as the convex hull of a Weyl group orbit of a weight `w`).

Conventions: for `G = GL_n`, the Weyl group is `Equiv.Perm (Fin n)` acting by permuting
coordinates on `Fin n → ℝ`. Given `w : Fin n → ℝ`, we define the permutohedron
`permutohedron w = convexHull ℝ (Set.range (fun σ : Equiv.Perm (Fin n) => w ∘ σ))`. We state
that `permutohedron w` is nonempty, compact, convex, invariant under coordinate permutations
(`x ∈ permutohedron w → x ∘ τ ∈ permutohedron w`), and contained in the affine hyperplane
`{x : Fin n → ℝ | ∑ i, x i = ∑ i, w i}`.

Credit: @yhay81

Not stated here: the main question asking when a general Hamiltonian space has a moment polytope
with rationally smooth faces.
-/

namespace OMA.S_mo_35259

/-- The permutohedron associated to `w : Fin n → ℝ`: the convex hull of its `S_n`-orbit. -/
def permutohedron {n : ℕ} (w : Fin n → ℝ) : Set (Fin n → ℝ) :=
  convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => w ∘ σ)

/-- For every `w : Fin n → ℝ`, `permutohedron w` is nonempty, compact, convex, invariant under
coordinate permutations, and contained in the constant-sum hyperplane `∑ i, x i = ∑ i, w i`. -/
theorem main :
    ∀ (n : ℕ) (w : Fin n → ℝ),
      (permutohedron w).Nonempty ∧
      IsCompact (permutohedron w) ∧
      Convex ℝ (permutohedron w) ∧
      (∀ (τ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
        x ∈ permutohedron w → x ∘ τ ∈ permutohedron w) ∧
      (∀ x ∈ permutohedron w, ∑ i, x i = ∑ i, w i) := by
  sorry

end OMA.S_mo_35259
