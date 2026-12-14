import Mathlib

namespace OMA.S_mo_372424

open scoped Manifold ContDiff

variable {EM EP EG M P G : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace M] [ChartedSpace EM M]
  [TopologicalSpace P] [ChartedSpace EP P]
  [Group G] [TopologicalSpace G] [ChartedSpace EG G]

/-- A smooth right principal bundle, with smooth equivariant local product charts. -/
structure IsSmoothPrincipalBundle (π : P → M) (act : P → G → P) : Prop where
  smooth_proj : ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EM) ∞ π
  smooth_action :
    ContMDiff (𝓘(ℝ, EP).prod 𝓘(ℝ, EG)) 𝓘(ℝ, EP) ∞ (fun pg : P × G ↦ act pg.1 pg.2)
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p g h, act (act p g) h = act p (g * h)
  proj_action : ∀ p g, π (act p g) = π p
  local_trivial : ∀ x : M,
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ e : OpenPartialHomeomorph P (M × G),
        e.source = π ⁻¹' U ∧ e.target = U ×ˢ Set.univ ∧
        ContMDiffOn 𝓘(ℝ, EP) (𝓘(ℝ, EM).prod 𝓘(ℝ, EG)) ∞ e e.source ∧
        ContMDiffOn (𝓘(ℝ, EM).prod 𝓘(ℝ, EG)) 𝓘(ℝ, EP) ∞ e.symm e.target ∧
        (∀ p ∈ e.source, (e p).1 = π p) ∧
        (∀ p ∈ e.source, ∀ g : G, (e (act p g)).2 = (e p).2 * g)

abbrev SmoothMetric (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Type*) [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
    (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x)

variable [IsManifold 𝓘(ℝ, EM) ∞ M] [IsManifold 𝓘(ℝ, EP) ∞ P]

/-- Every right translation preserves the metric on tangent spaces. -/
def IsInvariant (act : P → G → P) (lifted : SmoothMetric EP P) : Prop :=
  ∀ (p : P) (g : G) (v w : TangentSpace 𝓘(ℝ, EP) p),
    let d := mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EP) (fun q ↦ act q g) p
    lifted.inner (act p g) (d v) (d w) = lifted.inner p v w

/-- The projection differential is an isometry from the orthogonal complement of its kernel
onto the tangent space of the base. -/
def IsRiemannianSubmersion (π : P → M) (lifted : SmoothMetric EP P)
    (base : SmoothMetric EM M) : Prop :=
  ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EM) ∞ π ∧
    ∀ p : P,
      let d := mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EM) π p
      Function.Surjective d ∧
        ∀ v w : TangentSpace 𝓘(ℝ, EP) p,
          (∀ z ∈ d.ker, lifted.inner p v z = 0) →
          (∀ z ∈ d.ker, lifted.inner p w z = 0) →
          lifted.inner p v w = base.inner (π p) (d v) (d w)

/--
Lezkus, https://mathoverflow.net/questions/372424

Every smooth Riemannian metric on the base of a smooth principal bundle with noncompact
structure group lifts to a right-invariant smooth Riemannian metric on the total space
for which the projection is a Riemannian submersion.

The opening sentence specifying a principal bundle is read in the usual category of
finite-dimensional, Hausdorff, second-countable smooth real manifolds without boundary.
The formula for the infinitesimal generators, with Ad of the inverse, uses the right
action convention. The equation π_* m̄ = m is read via the differential on the horizontal
space orthogonal to the vertical bundle, as in the opening paragraph and Igor Belegradek's
first comment.

Numerical controls used the product bundles over ℝ with the additive real group and
the orientation-preserving affine group of the real line. For each group, 36 rational
samples compared the metric before and after right translation, the horizontal
pairing with the base pairing for (1 + x²) dx², and the mixed pairing with zero.

The arbitrary-base-metric construction also appears in Theorem 3 and Corollary 1 of
https://arxiv.org/html/2511.08413v1#S3.

Not stated here: the request for a nice construction and references, since the precise
existence question is the claim being formalized.
-/
theorem main :
    ∀ [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EP] [FiniteDimensional ℝ EG]
      [T2Space M] [T2Space P] [T2Space G]
      [SecondCountableTopology M] [SecondCountableTopology P] [SecondCountableTopology G]
      [LieGroup 𝓘(ℝ, EG) ∞ G]
      (π : P → M) (act : P → G → P),
      IsSmoothPrincipalBundle (EM := EM) (EP := EP) (EG := EG) π act →
      ¬ IsCompact (Set.univ : Set G) →
      ∀ base : SmoothMetric EM M,
        ∃ lifted : SmoothMetric EP P, IsInvariant act lifted ∧ IsRiemannianSubmersion π lifted base := by
  sorry

end OMA.S_mo_372424
