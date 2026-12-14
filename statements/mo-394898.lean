import Mathlib

namespace OMA.S_mo_394898

open Function Set Filter
open scoped Manifold Topology

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

/-- A self-diffeomorphism with both directions of class C¹. -/
abbrev Diffeo (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M] :=
  Diffeomorph (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) M M 1

/-- Strong Whitney basic neighborhoods, specified by locally finite compact chart tests. -/
structure WhitneyData (f : Diffeo n M) where
  K : ℕ → Set M
  locallyFinite : LocallyFinite K
  compact : ∀ i, IsCompact (K i)
  sourceCenter : ℕ → M
  targetCenter : ℕ → M
  sourceContains : ∀ i, K i ⊆ (chartAt (Model n) (sourceCenter i)).source
  targetContains : ∀ i, MapsTo f (K i) (chartAt (Model n) (targetCenter i)).source
  ε : ℕ → ℝ
  positive : ∀ i, 0 < ε i

def InWhitneyNeighborhood {f : Diffeo n M} (b : WhitneyData f) (g : Diffeo n M) : Prop :=
  ∀ i,
    let φ := chartAt (Model n) (b.sourceCenter i)
    let ψ := chartAt (Model n) (b.targetCenter i)
    MapsTo g (b.K i) ψ.source ∧
      ∀ x ∈ b.K i,
        dist (ψ (g x)) (ψ (f x)) < b.ε i ∧
        dist (fderiv ℝ (ψ ∘ g ∘ φ.symm) (φ x))
          (fderiv ℝ (ψ ∘ f ∘ φ.symm) (φ x)) < b.ε i

def HyperbolicPeriod (f : Diffeo n M) (p : M) (k : ℕ) : Prop :=
  0 < k ∧ (f : M → M)^[k] p = p ∧
    (∀ j, 0 < j → j < k → (f : M → M)^[j] p ≠ p) ∧
    let A : Model n →ₗ[ℝ] Model n :=
      (mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) ((f : M → M)^[k]) p).toLinearMap
    ∀ z : ℂ, ‖z‖ = 1 → A.charpoly.eval₂ (algebraMap ℝ ℂ) z ≠ 0

def PeriodicOrbit (f : Diffeo n M) (p : M) (k : ℕ) : Set M :=
  {x | ∃ i < k, (f : M → M)^[i] p = x}

/-- A local disk through q whose iterates under F converge uniformly to p. -/
structure StableDisk (F : M → M) (p q : M) where
  dimension : ℕ
  param : Model dimension → M
  radius : ℝ
  positive : 0 < radius
  center : param 0 = q
  regular : ContMDiffOn (𝓘(ℝ, Model dimension)) (𝓘(ℝ, Model n)) 1 param
    (Metric.ball 0 radius)
  injectiveDerivative : Injective (mfderiv (𝓘(ℝ, Model dimension)) (𝓘(ℝ, Model n)) param 0)
  converges : ∀ U ∈ 𝓝 p, ∀ᶠ m : ℕ in atTop,
    MapsTo (F^[m] ∘ param) (Metric.ball 0 radius) U

noncomputable def StableDisk.tangent {F : M → M} {p q : M} (s : StableDisk (n := n) F p q) :
    Submodule ℝ (Model n) :=
  LinearMap.range
    (mfderiv (𝓘(ℝ, Model s.dimension)) (𝓘(ℝ, Model n)) s.param 0).toLinearMap

def TransverseHomoclinic (f : Diffeo n M) (p q : M) (k : ℕ) : Prop :=
  q ∉ PeriodicOrbit f p k ∧
    ∃ pₛ ∈ PeriodicOrbit f p k, ∃ pᵤ ∈ PeriodicOrbit f p k,
      ∃ (s : StableDisk (n := n) ((f : M → M)^[k]) pₛ q)
        (u : StableDisk (n := n) ((f.symm : M → M)^[k]) pᵤ q),
        s.tangent ⊔ u.tangent = ⊤

/--
Leon Staresinic, https://mathoverflow.net/questions/394898

A transverse homoclinic point of a hyperbolic periodic point of a C¹ diffeomorphism
of a noncompact manifold persists under small C¹ perturbations in the Whitney topology.

The word manifold uses the usual finite-dimensional, Hausdorff, second-countable convention
without boundary. A hyperbolic periodic point has positive least period and the derivative of
its return map has no complex eigenvalue on the unit circle. A homoclinic point lies off the
periodic orbit. As in the question's reference to the union of the two orbits, the stable and
unstable branches belong to the full periodic orbit. Their return-map limits can be different
points of that orbit. Uniform convergence under the forward and inverse returns puts each
disk, after a common number of returns for that disk, in the corresponding local stable or
unstable manifold. Conversely, sufficiently small patches of those branches have uniform
convergence. Transversality means the two tangent images together span the ambient tangent.

The usual Whitney topology means the strong C¹ topology relative to the space of C¹
self-diffeomorphisms. Its chart tests bound the change in values and first derivatives on
a locally finite family of compact sets. Compact tests can be refined into finitely many
tests in preferred charts. Countably many tests suffice by second countability, with empty
compact sets padding finite families. Persistence under small perturbations means that for
every pair of neighborhoods of the original points, all maps in some Whitney neighborhood
of the original map have a perturbed pair in those neighborhoods with the same least period.

Numerical controls used the planar saddle with multipliers 1/2 and 2 and a two-cycle
with the same linear map at both steps. The first returns gave multipliers 1/2 and 2
at period one and 1/4 and 4 at period two, with respectively one and two orbit points.
A quarter-turn gave unit-modulus roots for both return lengths. The determinant of
the coordinate-axis tangents was 1, compared with 0 for coincident tangent lines.
-/
theorem main :
    ∀ [T2Space M] [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Model n)) 1 M]
      [NoncompactSpace M],
    ∀ (f : Diffeo n M) (p q : M) (k : ℕ),
    HyperbolicPeriod f p k → TransverseHomoclinic f p q k →
    ∀ P ∈ 𝓝 p, ∀ Q ∈ 𝓝 q, ∃ b : WhitneyData f,
      ∀ g : Diffeo n M, InWhitneyNeighborhood b g →
        ∃ p' ∈ P, ∃ q' ∈ Q, HyperbolicPeriod g p' k ∧ TransverseHomoclinic g p' q' k := by
  sorry

end OMA.S_mo_394898
