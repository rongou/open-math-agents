import Mathlib

namespace OMA.S_mo_219179

open scoped ContDiff Manifold
open Bundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

noncomputable abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓘(ℝ, E)

abbrev Metric [IsManifold (Model E) ∞ M] :=
  ContMDiffRiemannianMetric (Model E) ∞ E (fun p : M ↦ TangentSpace (Model E) p)

def IsRiemannianIsometry [IsManifold (Model E) ∞ M] (g : Metric (E := E) (M := M))
    (f : M → M) : Prop :=
  Function.Bijective f ∧ ContMDiff (Model E) (Model E) ∞ f ∧
    ∀ (p : M) (u v : TangentSpace (Model E) p),
      g.inner (f p) (mfderiv (Model E) (Model E) f p u)
        (mfderiv (Model E) (Model E) f p v) = g.inner p u v

structure IsGlobalSymmetry [IsManifold (Model E) ∞ M] (g : Metric (E := E) (M := M))
    (s : M → M → M) : Prop where
  smooth : ContMDiff ((Model E).prod (Model E)) (Model E) ∞ (Function.uncurry s)
  isometry (p : M) : IsRiemannianIsometry g (s p)
  involutive (p : M) : Function.Involutive (s p)
  fixes_center (p : M) : s p p = p
  derivative_at_center (p : M) (v : TangentSpace (Model E) p) :
    mfderiv (Model E) (Model E) (s p) p v = -v
  conjugates_symmetries (p q x : M) : s p (s q x) = s (s p q) (s p x)

def IsGeodesic (s : M → M → M) (c : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ) (Model E) ∞ c ∧
    ∀ t u : ℝ, s (c t) (c u) = c (2 * t - u)

noncomputable def velocityAtZero (a : ℝ → M) : TangentBundle (Model E) M :=
  ⟨a 0, mfderiv 𝓘(ℝ) (Model E) a 0 1⟩

def IsJacobiField (s : M → M → M) (c : ℝ → M)
    (Y : ℝ → TangentBundle (Model E) M) : Prop :=
  ∃ a : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) (Model E) ∞ a ∧
    (∀ r : ℝ, IsGeodesic (E := E) s (fun t ↦ a (r, t))) ∧
    ∀ t : ℝ, a (0, t) = c t ∧ velocityAtZero (E := E) (fun r ↦ a (r, t)) = Y t

def IsTangentToIsometryOrbit [IsManifold (Model E) ∞ M] (g : Metric (E := E) (M := M))
    (c : ℝ → M) (Y : ℝ → TangentBundle (Model E) M) : Prop :=
  ∃ a : ℝ × M → M, ContMDiff (𝓘(ℝ).prod (Model E)) (Model E) ∞ a ∧
    (∀ r : ℝ, IsRiemannianIsometry g (fun p ↦ a (r, p))) ∧
    (∀ p : M, a (0, p) = p) ∧
    ∀ t : ℝ, velocityAtZero (E := E) (fun r ↦ a (r, c t)) = Y t

/--
[MathOverflow 219179](https://mathoverflow.net/questions/219179), asked by Aloizio Macedo.
On a globally symmetric Riemannian manifold, every critical submanifold of the
free-loop energy is nondegenerate without a compactness assumption on the manifold.

The question quotes Ziller, Theorem 2, and identifies the critical submanifold
through a closed geodesic with its orbit under the identity component of the
isometry group. Ziller §1.1 and the proof of Theorem 2 in §2.1 express
nondegeneracy as every periodic Jacobi field being tangent to that orbit.
The tangent vector is expressed here by differentiating a smooth family of global
isometries through the identity. The free-loop period is normalized to one,
and constant geodesics are included. [Ziller, §§1.1 and 2.1](https://doi.org/10.1007/BF01390161)

The Riemannian manifold is connected, finite dimensional, Hausdorff, second
countable, and without boundary, as in the Riemannian symmetric-space convention
of §1.3. The global symmetries are presented as the smooth multiplication of a
Riemannian symmetric space in the sense of Loos. Each involutive isometry has
differential minus the identity at its center. The conjugation identity
records that conjugating a point symmetry by an isometry gives the point symmetry
at the image point. [Tasaki, Definition 2.1](https://doi.org/10.2969/jmsj/1145287102)

An affinely parametrized geodesic is characterized by reversal under the point
symmetry at each of its points, using the symmetries of Ziller §1.3. A Jacobi field
is expressed as the variational field of a smooth family of geodesics. Global
symmetry gives geodesic completeness, so the variation can be parametrized on the
real line. The variation parameter can range over the real line by smoothly
reparametrizing a neighborhood of zero with derivative one at zero.
Periodicity is an equality in the tangent bundle, with each vector at its base
point, and the nearby geodesics in a Jacobi variation can have arbitrary
endpoints.

Numerical controls compared the nullity of the one-period Jacobi evolution
minus the identity with the rank of the initial data from infinitesimal isometries.
With 2048 fourth-order Runge–Kutta steps and rank tolerance 10⁻⁸, both dimensions
were two for a winding geodesic of the flat cylinder and three for the unit
sphere equator. The isometry generators were the two translations on the
cylinder and the three ambient rotations on the sphere. Their largest periodicity
residuals were zero and 2.91 × 10⁻¹¹, respectively.
-/
theorem main :
    ∀ [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [IsManifold (Model E) ∞ M] (g : Metric (E := E) (M := M))
      (s : M → M → M), IsGlobalSymmetry g s →
      ∀ (c : ℝ → M), IsGeodesic (E := E) s c → Function.Periodic c 1 →
      ∀ (Y : ℝ → TangentBundle (Model E) M), IsJacobiField s c Y →
        Function.Periodic Y 1 → IsTangentToIsometryOrbit g c Y := by
  sorry

end OMA.S_mo_219179
