import Mathlib

namespace OMA.S_mo_446614

open scoped BigOperators Bundle ContDiff Manifold

section Geometry

variable {d : ℕ} {G : Type*} [TopologicalSpace G] [ChartedSpace (Fin d → ℝ) G]
  [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ G]

/-- A smooth global frame specifies the metric that makes the frame orthonormal.
Every smooth Riemannian metric on a Lie group has such a frame by applying
smooth Gram–Schmidt to a left-translated basis. -/
structure OrthonormalFrame (d : ℕ) (G : Type*) [TopologicalSpace G]
    [ChartedSpace (Fin d → ℝ) G] [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ G] where
  atPoint : (p : G) → (Fin d → ℝ) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℝ) p
  smooth : ∀ i : Fin d, ContMDiff 𝓘(ℝ, Fin d → ℝ) (𝓘(ℝ, Fin d → ℝ)).tangent ∞
    (fun p : G ↦ (⟨p, atPoint p (Pi.single i 1)⟩ : TangentBundle 𝓘(ℝ, Fin d → ℝ) G))

noncomputable def frameVector (e : OrthonormalFrame d G) (i : Fin d) (p : G) :
    TangentSpace 𝓘(ℝ, Fin d → ℝ) p :=
  e.atPoint p (Pi.single i 1)

noncomputable def bracketCoeff (e : OrthonormalFrame d G) (p : G) (i j k : Fin d) : ℝ :=
  (e.atPoint p).symm
    (VectorField.mlieBracket 𝓘(ℝ, Fin d → ℝ) (frameVector e i) (frameVector e j) p) k

/-- The Koszul formula in an orthonormal frame, with the third index the output component. -/
noncomputable def connectionCoeff (e : OrthonormalFrame d G) (p : G) (i j k : Fin d) : ℝ :=
  (bracketCoeff e p i j k - bracketCoeff e p j k i + bracketCoeff e p k i j) / 2

noncomputable def frameDeriv (e : OrthonormalFrame d G) (i : Fin d) (f : G → ℝ) (p : G) : ℝ :=
  mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) f p (frameVector e i p)

/-- Components of the curvature tensor with its output index lowered by the metric. -/
noncomputable def curvatureCoeff (e : OrthonormalFrame d G) (p : G)
    (a : Fin 4 → Fin d) : ℝ :=
  let i := a 0
  let j := a 1
  let k := a 2
  let l := a 3
  frameDeriv e i (fun q ↦ connectionCoeff e q j k l) p -
    frameDeriv e j (fun q ↦ connectionCoeff e q i k l) p +
    ∑ m, (connectionCoeff e p j k m * connectionCoeff e p i m l -
      connectionCoeff e p i k m * connectionCoeff e p j m l -
      bracketCoeff e p i j m * connectionCoeff e p m k l)

/-- Components of the iterated covariant derivative of the lowered curvature tensor.
The first slot at each successor step is the direction of differentiation. -/
noncomputable def curvatureDerivative (e : OrthonormalFrame d G) :
    (k : ℕ) → G → (Fin (k + 4) → Fin d) → ℝ
  | 0 => curvatureCoeff e
  | k + 1 => fun p a ↦
      let b := Fin.tail a
      frameDeriv e (a 0) (fun q ↦ curvatureDerivative e k q b) p -
        ∑ s, ∑ m, connectionCoeff e p (a 0) (b s) m *
          curvatureDerivative e k p (Function.update b s m)

/-- The time-one endpoint of a geodesic with initial velocity given in the frame.
The functions give the position and the frame components of the velocity. -/
def GeodesicEndpoint (e : OrthonormalFrame d G) (p : G) (v : Fin d → ℝ) (q : G) : Prop :=
  ∃ (a b : ℝ) (c : ℝ → G) (u : ℝ → Fin d → ℝ),
    a < 0 ∧ 1 < b ∧ c 0 = p ∧ u 0 = v ∧ c 1 = q ∧
    ∀ t ∈ Set.Ioo a b,
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℝ) c t
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (e.atPoint (c t) (u t))) ∧
      HasDerivAt u
        (fun l ↦ -(∑ i, ∑ j, u t i * u t j * connectionCoeff e (c t) i j l)) t

def HasBoundedGeometry (e : OrthonormalFrame d G) : Prop :=
  (∃ r : ℝ, 0 < r ∧ ∀ p : G, ∃ f : OpenPartialHomeomorph (Fin d → ℝ) G,
    f.source = {v | ∑ i, (v i) ^ 2 < r ^ 2} ∧
    ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ f f.source ∧
    ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ f.symm f.target ∧
    ∀ v ∈ f.source, GeodesicEndpoint e p v (f v)) ∧
  (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p : G, ∑ a, (curvatureDerivative e k p a) ^ 2 ≤ C ^ 2)

end Geometry

/--
MathOverflow question 446614, asked by Marco.
https://mathoverflow.net/questions/446614

Every finite-dimensional real linear Lie group admits a smooth Riemannian metric
of bounded geometry.

The question specifies a Lie subgroup of GL(n, ℝ). Marco's clarification
describes a submanifold of real matrix space, and LSpice's comment spells out
that the embedding must respect multiplication. Accordingly, linearity is
a multiplicative smooth embedding into the invertible real matrices with their
open-submanifold smooth structure, tested by the inclusion into matrix space.
The real Lie group uses a finite-dimensional model without boundary. The
dimension and matrix size range over the natural numbers, with no
connectedness restriction.

The paragraph beginning with the definition of bounded geometry requires a
positive infimum of the injectivity radii and a uniform pointwise norm bound
at each order. The first condition is expressed by a common positive radius
on which the Riemannian exponential is a diffeomorphism onto its image.
Here the ball is the open ball about zero in the tangent space, the domain of
the exponential. The exponential is given by the geodesic at time one, with
the geodesic defined on an open interval containing times zero and one.
A finite positive lower bound also covers infinite injectivity radius.
The second condition uses squared norms, which in the orthonormal frame are
sums of squares of the components. Lowering the curvature output index
preserves those norms and commutes with the Levi-Civita derivative. The range
of orders includes zero, the curvature tensor itself.

Controls: checked the component formulas against zero curvature for a point
and a circle, sectional curvature −1 for the upper half-plane metric on the
positive affine group, and sectional curvature 1 for round SU(2). The first
covariant derivative computed to zero in each case. Sampled the unit circle
exponential against the principal angle inverse inside the radius π and checked
that the two velocities ±π have the same endpoint.

Not stated here: the extension to arbitrary finite-dimensional Lie groups
and the question about derivatives for every left-invariant metric. The title
asks for existence of a metric on linear Lie groups.
-/
theorem main :
    ∀ (d n : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace (Fin d → ℝ) G] [LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ),
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun (g : G) (i j : Fin n) ↦ (ρ g).val i j) →
    ∃ e : OrthonormalFrame d G, HasBoundedGeometry e := by
  sorry

end OMA.S_mo_446614
