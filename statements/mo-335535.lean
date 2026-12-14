import Mathlib

/-!
# An analytic vector field on $S^3$ whose all orbits are dense (à la Seifert conjecture, 2)

Source: https://mathoverflow.net/questions/335535
Listed on the desk as https://lefttosolve.com/p/mo-335535

The question (MathOverflow 335535): does there exist a real-analytic vector field on the
three-sphere `S³` all of whose orbits are dense? Equivalently: does `S³` carry a minimal
real-analytic flow? (Whether `S³` admits any minimal flow at all is Gottschalk's question; the
source cites Ghys' Bourbaki survey on the Seifert conjecture for a vector field with almost all
orbits dense.)

Which part is stated. The source asks two things. The main question, "Does there exist a real
analytic vector field on `S³` all of whose orbits are dense?", is open and is stated here, in its
"yes" form: a proof answers it yes, a proof of the negation answers it no. The follow-up, whether
such a field can be chosen left-invariant for the Lie group `S³ = SU(2)`, is settled in the
comments (every orbit of a left-invariant vector field is a translate of a one-parameter subgroup,
which in `SU(2)` is a circle or a point, hence closed and not dense), so it is not stated.

Conventions.
- `S³` is Mathlib's unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` with its
  real-analytic manifold structure (stereographic charts, model `𝓡 3`; the instance
  `IsManifold (𝓡 3) ω S³` is in `Mathlib.Geometry.Manifold.Instances.Sphere`).
- A vector field is a function `v : (x : S³) → TangentSpace (𝓡 3) x`; it is real-analytic when
  the section `x ↦ ⟨x, v x⟩ : S³ → TangentBundle (𝓡 3) S³` is `ContMDiff` of class `ω`
  (this is how Mathlib's integral-curve files phrase regularity of a vector field, there with `1`).
- An orbit is the image of an integral curve. Since `S³` is compact and boundaryless and an
  analytic field is `C¹`, every local integral curve extends to a global one, and through each
  point passes a global integral curve, unique up to a shift of time (`IsMIntegralCurve`,
  Mathlib's notion: `γ` has manifold derivative `v (γ t)` at every `t : ℝ`). So "all orbits are dense" is: every global
  integral curve `γ : ℝ → S³` has dense range in `S³`. The universal quantifier is not vacuous,
  because each point lies on a global integral curve.
- A field with a zero has a constant integral curve, which is not dense, so any witness has no
  zeros; this is part of the question, not an extra hypothesis.
-/

namespace OMA.S_mo_335535

open scoped Manifold ContDiff

/-- The three-sphere: the unit sphere of `ℝ⁴ = EuclideanSpace ℝ (Fin 4)`, with Mathlib's
real-analytic manifold structure modelled on `𝓡 3`. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A vector field `v` on `S³` is real-analytic: the section `x ↦ (x, v x)` of the tangent
bundle is `ContMDiff` of class `ω` (analytic) in the charts of `S³` and of its tangent bundle. -/
def IsAnalyticVectorField (v : (x : S3) → TangentSpace (𝓡 3) x) : Prop :=
  ContMDiff (𝓡 3) (𝓡 3).tangent ω (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) S3))

/-- There is a real-analytic vector field on `S³` all of whose orbits are dense: every global
integral curve `γ : ℝ → S³` of `v` has dense range in `S³`. -/
theorem main :
    ∃ v : (x : S3) → TangentSpace (𝓡 3) x, IsAnalyticVectorField v ∧
      ∀ γ : ℝ → S3, IsMIntegralCurve γ v → Dense (Set.range γ) := by
  sorry

end OMA.S_mo_335535
