import Mathlib

namespace OMA.S_mo_249560

open MeasureTheory Set
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [MeasurableSpace M]

/-- A real two-form in complex coordinates is a signed density against planar area. -/
def IsDifferentiableTwoForm (Λ : SignedMeasure M) : Prop :=
  ∀ e ∈ atlas ℂ M, ∃ ρ : ℂ → ℝ,
    DifferentiableOn ℝ ρ e.target ∧
    IntegrableOn ρ e.target ∧
    ∀ s : Set M, MeasurableSet s → s ⊆ e.source →
      Λ s = ∫ z in e '' s, ρ z

/-- Integration against the signed measure of a real two-form. -/
noncomputable def integrateForm (Λ : SignedMeasure M) (f : M → ℝ) : ℝ :=
  (∫ y, f y ∂Λ.toJordanDecomposition.posPart) -
    (∫ y, f y ∂Λ.toJordanDecomposition.negPart)

/-- The normalized Green kernel, with its Laplace equation tested in complex charts. -/
structure IsGreenFunction (Λ : SignedMeasure M) (G : M → M → EReal) : Prop where
  continuous : Continuous (fun p : M × M ↦ G p.1 p.2)
  symmetric : ∀ x y, G x y = G y x
  diagonal : ∀ x, G x x = ⊤
  finiteOffDiagonal : ∀ x y, x ≠ y → G x y < ⊤
  boundedBelow : ∃ c : ℝ, ∀ x y, (c : EReal) ≤ G x y
  locallyIntegrable : ∀ x e, e ∈ atlas ℂ M → ∀ K : Set ℂ,
    IsCompact K → K ⊆ e.target →
      IntegrableOn (fun z ↦ (G x (e.symm z)).toReal) K
  normalized : ∀ x, integrateForm Λ (fun y ↦ (G x y).toReal) = 0
  laplaceEquation : ∀ x e, e ∈ atlas ℂ M → ∀ φ : ℂ → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ e.target →
    (∫ z in e.target, (G x (e.symm z)).toReal * Laplacian.laplacian φ z) =
      -(e.source.indicator (φ ∘ e)) x + integrateForm Λ (e.source.indicator (φ ∘ e))

/-- The signed extended integral of the kernel against the square of a probability measure. -/
noncomputable def energy (G : M → M → EReal) (μ : Measure M) : EReal :=
  ((∫⁻ p, (G p.1 p.2).toENNReal ∂(μ.prod μ)) : EReal) -
    ((∫⁻ p, (-G p.1 p.2).toENNReal ∂(μ.prod μ)) : EReal)

/--
MathOverflow question by D.E.G.Z. https://mathoverflow.net/questions/249560

The electrostatic energy of the normalized Green kernel on a compact Riemann
surface is convex on the full space of probability measures.

* The opening sentence takes a compact Riemann surface. We use the connected,
  second-countable Hausdorff convention with holomorphic charts of complex dimension
  one. This is the setting of Section 2 in the reference linked by the asker.
  https://www.math.leidenuniv.nl/~pbruin/scriptie.pdf
* The next sentence takes a differentiable real two-form of integral one. The
  complex orientation identifies it with the signed measure given in charts
  by a real differentiable density against planar area. Its total mass is one.
* The sentence defining the Green function uses the canonical pointwise kernel.
  Its continuous extended-real representative is finite off the diagonal and
  takes the value positive infinity on the diagonal. This convention follows
  from the logarithmic singularity after Lemma 2.3 in the reference linked by
  the asker, with the sign specified by the question's Laplace equation.
  Proposition 4.3 of García-Zelada's paper also uses extended-real continuity.
* The same sentence asks for section integrability against every positive
  differentiable two-form. On the compact surface this is equivalent to local
  integrability against planar area on compact subsets of charts. Chart
  densities are locally bounded, and a strictly positive density is bounded
  away from zero on compact subsets. The pole is null for these area measures,
  so the real integrals may use the value zero there.
* The displayed Laplace equation is distributional. In a holomorphic chart
  the conformal Laplacian is the Euclidean sum of second partial derivatives
  times planar area. Smooth compactly supported chart tests are extended by
  zero for the Dirac and signed-form terms.
* The question defines the energy using the product of a probability measure
  with itself. The measures are Borel. The stated lower bound on the kernel
  makes the integral of its negative part finite. We use extended-real
  arithmetic with zero times positive infinity equal to zero at the endpoints
  of the convexity inequality.

Not stated here: the midpoint cross-energy inequality and the weak approximation
with convergence of energies, which the question proposes as a route to convexity.

As a numerical control, on the unit sphere we used normalized area and the
two probability densities one plus and one minus the height. With the
azimuthal integral evaluated explicitly, midpoint quadrature on 800 heights
gave endpoint energies 0.01326320 and energy 0.00119386 at weight 0.35.
The corresponding exact values are 1/(24π) and 0.09/(24π).
For a point mass, the diagonal convention gives positive infinite energy
and zero times that energy at the zero-weight endpoint.

Proposition 4.8 proves convexity for the energy with a factor of one half.
https://arxiv.org/pdf/1703.02680#page=14
-/
theorem main : ∀ [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [CompactSpace M] [IsManifold 𝓘(ℂ) ω M] [BorelSpace M]
    (Λ : SignedMeasure M), IsDifferentiableTwoForm Λ → Λ univ = 1 →
    ∀ (G : M → M → EReal), IsGreenFunction Λ G →
    ∀ (μ ν : Measure M) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    energy G (ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν) ≤
      (t : EReal) * energy G μ + ((1 - t : ℝ) : EReal) * energy G ν := by
  sorry

end OMA.S_mo_249560
