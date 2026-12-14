import Mathlib

open Filter
open scoped Manifold ContDiff BigOperators

namespace OMA.S_mo_485642

abbrev E3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev Model3 := 𝓡 3
abbrev UnitSphere := Metric.sphere (0 : E3) 1
abbrev UnitBall := Metric.closedBall (0 : E3) 1
abbrev AngularCircle := AddCircle (1 : ℝ)

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold Model3 ∞ M]

/-- Every smoothly embedded 2-sphere extends over an embedded closed 3-ball. -/
def Irreducible (M : Type*) [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Model3 ∞ M] : Prop :=
  ∀ e : UnitSphere → M, ContMDiff (𝓡 2) Model3 ∞ e →
    Topology.IsEmbedding e →
    (∀ x, Function.Injective (mfderiv (𝓡 2) Model3 e x)) →
    ∃ b : UnitBall → M, Topology.IsEmbedding b ∧
      ∀ x : UnitSphere, b ⟨x.val, Metric.sphere_subset_closedBall x.property⟩ = e x

abbrev MetricOn (M : Type*) [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Model3 ∞ M] :=
  Bundle.ContMDiffRiemannianMetric Model3 ∞ E3 (TangentSpace Model3 (M := M))

noncomputable def coordinateMetric (g : MetricOn M) (x : M) (y : E3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let invChart := (extChartAt Model3 x).symm
  let coordinateVector := fun i : Fin 3 =>
    mfderiv Model3 Model3 invChart y (PiLp.single 2 i 1)
  fun i j => g.inner (invChart y) (coordinateVector i) (coordinateVector j)

/-- A smooth real lift of the angular coordinate near x, in the chart at x. -/
def IsLocalLift (f : C(M, AngularCircle)) (x : M) (u : E3 → ℝ) : Prop :=
  let chart := extChartAt Model3 x
  ContDiffAt ℝ ∞ u (chart x) ∧
    ∀ᶠ y in nhds (chart x), (u y : AngularCircle) = f (chart.symm y)

/-- The Laplace equation in divergence form, multiplied by the volume density. -/
noncomputable def laplaceTimesDensity (G : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (u : E3 → ℝ) (y : E3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun z : E3 =>
    Real.sqrt (G z).det *
      ∑ j : Fin 3, ((G z)⁻¹) i j * fderiv ℝ u z (PiLp.single 2 j 1)) y
        (PiLp.single 2 i 1)

def IsHarmonic (g : MetricOn M) (f : C(M, AngularCircle)) : Prop :=
  ∀ x : M, ∃ u : E3 → ℝ, IsLocalLift f x u ∧
    laplaceTimesDensity (coordinateMetric g x) u (extChartAt Model3 x x) = 0

def IsRegularValue (f : C(M, AngularCircle)) (θ : AngularCircle) : Prop :=
  ∀ x : M, f x = θ → ∃ u : E3 → ℝ, IsLocalLift f x u ∧
    fderiv ℝ u (extChartAt Model3 x x) ≠ 0

end Manifold

abbrev Fiber {M : Type*} [TopologicalSpace M] (f : C(M, AngularCircle))
    (θ : AngularCircle) :=
  {x : M // f x = θ}

/-- The genus of a connected closed surface from its mod-2 and mod-3 first Betti numbers.
Each Betti number is the base-p logarithm of the number of characters into the cyclic group
of prime order p. Equal ranks give the orientable case, with genus half the common rank.
Otherwise the mod-2 rank is the nonorientable genus (the number of crosscaps). -/
noncomputable def componentGenus {S : Type*} [TopologicalSpace S] (c : ConnectedComponents S) :
    ℕ :=
  let x : S := Quotient.out c
  let b₂ := Nat.log 2 (Nat.card (FundamentalGroup S x →* Multiplicative (ZMod 2)))
  let b₃ := Nat.log 3 (Nat.card (FundamentalGroup S x →* Multiplicative (ZMod 3)))
  if b₂ = b₃ then b₂ / 2 else b₂

noncomputable def totalGenus (S : Type*) [TopologicalSpace S] : ℕ :=
  ∑ᶠ c : ConnectedComponents S, componentGenus c

/-- [MathOverflow 485642](https://mathoverflow.net/questions/485642), asked by Jiahuang Chen.

Let a closed irreducible Riemannian 3-manifold carry a nonzero integral cohomology class.
If a regular fiber of the associated harmonic circle map has least genus, the inclusion
induces an injection on fundamental groups at each base point in the fiber.

* The phrase *irreducible, closed 3-manifold* uses the connected manifold convention and
  compactness without boundary. The asker's sphere-bounds-ball definition uses smooth
  spheres in this Riemannian setting and embedded balls.
* In *a nontrivial element* and *assume [v] ∈ H¹(M; ℤ)*, the class is encoded by the circle
  map to ℝ/ℤ. The class is nonzero exactly when there is no continuous global real lift.
  Its existence already implies the stated condition b₁(M) > 0. The local real lifts
  satisfy the metric Laplace equation, so their differentials give the harmonic representative.
* The phrase *a regular level set of f, minimizing the genus among all level sets* refers
  to the full regular fiber and compares it with other regular fibers, where surface genus
  is defined. The question leaves the disconnected case implicit. Chen's comment on
  attempts to realize the Thurston norm with harmonic 1-forms cites Katz's paper below.
  Section 3 of that paper gives the convention used here: sum the genera of the components
  of a disconnected fiber. Nonorientable components, if present, use their crosscap genus.
  The asker's definition of incompressibility uses the map on fundamental groups induced
  by inclusion, here at every base point.

Not stated here: which metrics or whether generic metrics have this property, since those
are separate questions in the edit.

Controls: computed the mod-2 and mod-3 character ranks for the sphere, torus,
orientable genus-two surface, projective plane and Klein bottle. The formula gives genera
0, 1, 2, 1 and 2, respectively. For the flat 3-torus, projection to one circle has linear
local lifts and its torus fiber induces the coordinate inclusion ℤ² → ℤ³.
For a disproof control, Katz's Harmonic Twister can be inserted in a fiberwise disk times
the base circle of that torus bundle. Example 8.12 gives the relative construction,
and Example 4.10 supplies the harmonicity criterion on the resulting circle graph.
The connected regular fibers have minimum genus at least two after one twist, and
their nonabelian groups cannot inject into ℤ³.
https://arxiv.org/abs/math/0107169
-/
theorem main :
    ∀ (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [CompactSpace M] [ChartedSpace E3 M] [IsManifold Model3 ∞ M],
    Irreducible M → ∀ (g : MetricOn M) (f : C(M, AngularCircle)),
    (¬ ∃ u : C(M, ℝ), ∀ x, (u x : AngularCircle) = f x) →
    IsHarmonic g f → ∀ θ : AngularCircle,
    IsRegularValue f θ →
    (∀ φ : AngularCircle, IsRegularValue f φ →
      totalGenus (Fiber f θ) ≤ totalGenus (Fiber f φ)) →
    ∀ x : Fiber f θ, Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Fiber f θ, M)) x) := by
  sorry

end OMA.S_mo_485642
