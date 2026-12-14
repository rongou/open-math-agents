import Mathlib

namespace OMA.S_mo_37942

open scoped Manifold ContDiff unitInterval

abbrev Sphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

abbrev Interval := ↥(Set.Icc (0 : ℝ) 1)

def SmoothKnot (k : Sphere 1 → Sphere 3) : Prop :=
  Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ k

def SmoothlyIsotopic (k₀ k₁ : Sphere 1 → Sphere 3) : Prop :=
  ∃ F : Sphere 1 × Interval → Sphere 3,
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) ∞ F ∧
    (∀ t : Interval, SmoothKnot (fun x => F (x, t))) ∧
    (∀ x, F (x, 0) = k₀ x) ∧
    (∀ x, F (x, 1) = k₁ x)

def AmbientlyIsotopic (k₀ k₁ : Sphere 1 → Sphere 3) : Prop :=
  ∃ H : Sphere 3 × Interval → Sphere 3,
    ContMDiff ((𝓡 3).prod (𝓡∂ 1)) (𝓡 3) ∞ H ∧
    (∀ t : Interval, ∃ e : Sphere 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere 3,
      ∀ y, e y = H (y, t)) ∧
    (∀ y, H (y, 0) = y) ∧
    (∀ x, H (k₀ x, 1) = k₁ x)

/--
Seonhwa Kim, https://mathoverflow.net/questions/37942

Two smooth knots in the three-sphere are related by a jointly smooth isotopy
through knot embeddings if and only if they are related by a smooth ambient
isotopy of the three-sphere.

The displayed map from S¹ × [0,1] to S³ specifies parametrized knots. The
spheres are unit spheres with their standard smooth structures, and the closed
time interval carries its manifold-with-boundary structure. The sentence
specifying a smooth map with embedding level restrictions uses smooth embeddings
in the classical smooth knot category, so each level is both an immersion and a
topological embedding. The title and the question about classical knot
equivalence set the comparison with an ambient isotopy, a jointly smooth family
of sphere diffeomorphisms starting at the identity and carrying the initial
knot map pointwise to the final knot map.

Ryan Budney's comment identifies isotopy extension as the resolution.
https://mathoverflow.net/questions/37942#comment88451_37942

A numerical check used the equatorial circle and a rotation by πt/2 in the
first and third coordinates. At t = 0, 1/2, and 1 it compared the rotated knot
with the explicit circle formula at eight points, checked unit norms of the
images and tangents, and tested both inverse compositions on the four coordinate
basis vectors. It also compared the initial and final knots with
(cos a, sin a, 0, 0) and (0, sin a, cos a, 0), respectively, with absolute
tolerance 10⁻¹². The statement passed Lean elaboration and the statement linter.

Not stated here: the separate request for references is bibliographic.
-/
theorem main : ∀ k₀ k₁ : Sphere 1 → Sphere 3,
    SmoothKnot k₀ → SmoothKnot k₁ →
    (SmoothlyIsotopic k₀ k₁ ↔ AmbientlyIsotopic k₀ k₁) := by
  sorry

end OMA.S_mo_37942
