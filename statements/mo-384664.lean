import Mathlib

namespace OMA.S_mo_384664

open scoped Manifold ContDiff RealInnerProductSpace

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Model := EuclideanSpace ℝ (Fin 2)
abbrev Sphere := Metric.sphere (0 : Ambient) 1
abbrev Tangent (p : Sphere) := TangentSpace (𝓡 2) p
abbrev Field := (p : Sphere) → Tangent p
abbrev MetricForm := (p : Sphere) → Tangent p → Tangent p → ℝ
abbrev MetricOnSphere :=
  Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ Model (fun p : Sphere => Tangent p)

def SmoothField (X : Field) : Prop :=
  ContMDiff (𝓡 2) ((𝓡 2).tangent) ∞
    (fun p => Bundle.TotalSpace.mk' Model p (X p))

def IsConformalKilling (g : MetricForm) (X : Field) : Prop :=
  SmoothField X ∧
    ∃ h : Sphere → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
      ∀ Y Z : Field, SmoothField Y → SmoothField Z → ∀ p : Sphere,
        (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q => g q (Y q) (Z q)) p (X p)) -
          g p (VectorField.mlieBracket (𝓡 2) X Y p) (Z p) -
          g p (Y p) (VectorField.mlieBracket (𝓡 2) X Z p) =
            h p * g p (Y p) (Z p)

def HasSixDimensionalConformalKillingSpace (g : MetricForm) : Prop :=
  ∃ fields : Fin 6 → Field, LinearIndependent ℝ fields ∧
    (Submodule.span ℝ (Set.range fields) : Set Field) = { X | IsConformalKilling g X }

noncomputable def roundForm : MetricForm :=
  fun p u v =>
    let di := mfderiv (𝓡 2) 𝓘(ℝ, Ambient) ((↑) : Sphere → Ambient) p
    ⟪(show Ambient from di u), (show Ambient from di v)⟫

def SphereUniformization : Prop :=
  ∀ g : MetricOnSphere,
    ∃ φ : Sphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere, ∃ f : Sphere → ℝ,
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ p, 0 < f p) ∧
      ∀ (p : Sphere) (u v : Tangent p),
        g.inner p u v =
          f p ^ 2 * roundForm (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p u)
            (mfderiv (𝓡 2) (𝓡 2) φ p v)

/--
Source https://mathoverflow.net/questions/384664, asked by Laithy.

The conformal Killing vector fields of any smooth Riemannian metric on the two-sphere
form a real vector space of dimension six. This is the part asking whether the space
will also be 6-dimensional for a nonround metric. Dimension six is expressed by a
real basis indexed by Fin 6.

The opening sentence takes γ to be a metric on S². Here S² is the unit sphere in
real Euclidean 3-space and the metric is smooth and positive definite, as in the
question's Lie derivative calculation and the smooth setting of the comments.
The round metric γ₀ is the one induced by Euclidean inclusion. The sentence with
ℒ_X γ₀ = h γ₀ gives the conformal Killing convention. The definition evaluates
ℒ_X g on smooth test vector fields with the usual Lie bracket, and takes h smooth.

The hypothesis on the round metric is the fact explicitly given in the sentence
stating that its conformal Killing space is 6-dimensional. The sentence invoking
uniformization supplies the other hypothesis. It is written with a smooth
diffeomorphism and a smooth positive factor squared, incorporating Ben McKay's
clarification that the round metric is pulled back by a diffeomorphism.

Not stated here: the divergence equation, which the question gives as motivation,
and the curvature and conformal-factor questions, which are separate from the
dimension claim.

Controls. At the six signed coordinate unit vectors, the evaluations of the
three standard rotations and the three gradients of coordinate functions gave
a Gram matrix equal to four times the identity. In stereographic coordinates,
with X the first coordinate vector field and f the exponential of the height,
central differences at four points agreed with the Lie derivative formula for
f² γ₀ on two varying test fields to within 2 × 10⁻¹⁰. Lean elaboration and linting
checked the statement.
-/
theorem main :
    SphereUniformization →
    HasSixDimensionalConformalKillingSpace roundForm →
    ∀ g : MetricOnSphere, HasSixDimensionalConformalKillingSpace (fun p u v => g.inner p u v) := by
  sorry

end OMA.S_mo_384664
