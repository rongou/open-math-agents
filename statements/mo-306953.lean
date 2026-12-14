import Mathlib

/-!
# Representation on square integrable sections of a principal bundle

Source: https://mathoverflow.net/questions/306953, asked by geometricK.
The question asks whether the Hilbert space isomorphism can be chosen to
intertwine the fibrewise action with translation on the group factor and
the trivial action on the base factor. The clarification at
https://mathoverflow.net/questions/306953#comment764194_306953 specifies
square-integrable functions on the total space.

The opening phrase *smooth principal G-bundle for some Lie group G* is read
with the usual finite-dimensional real, Hausdorff, second-countable smooth
manifolds without boundary, and a right principal action. The local
trivializations are smooth in both directions and carry the action to
right multiplication in the fibre.

For the *natural G-action determined by fibrewise action* and the phrase
*acts on L²(G) by translation*, use complex L² with pullback by right
multiplication. Use a right Haar measure on G, a smooth positive density
on Y, and a right-invariant smooth positive density on X. These are
measure conventions for the unweighted actions in the question. Such total
space densities can be patched from local products of base densities and
right Haar density using a partition of unity on the base. The measures
on G and Y are automatically sigma finite in these conventions.

The phrase *isomorphism of Hilbert spaces* is read as a surjective complex
linear isometry. The Hilbert tensor product in that sentence is realized
as L² of the product measure on G × Y, with simple tensors represented by
the functions (g, y) ↦ f(g) h(y). Translation acts in the first coordinate.

Venkataramana points to measurable triviality in
https://mathoverflow.net/questions/306953#comment764190_306953.

Numerical controls used the circle double cover z ↦ z² with cyclic group
of order two and 32, 128, and 512 evenly spaced base samples. With
nonconstant positive densities on both circles and a complex test
function, the sampled squared norms and the two orders of applying
translation and the weighted isomorphism agreed to within 10⁻¹².
-/

namespace OMA.S_mo_306953

open MeasureTheory
open scoped Manifold ContDiff

universe u v w

abbrev EuclideanModel (n : ℕ) := Fin n → ℝ

def HasSmoothPositiveDensity {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanModel n) M] [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ x : M, ∃ d : EuclideanModel n → ℝ,
    ContDiffOn ℝ ∞ d (chartAt (EuclideanModel n) x).target ∧
    (∀ z ∈ (chartAt (EuclideanModel n) x).target, 0 < d z) ∧
    Measure.map (chartAt (EuclideanModel n) x)
      (μ.restrict (chartAt (EuclideanModel n) x).source) =
        (volume.restrict (chartAt (EuclideanModel n) x).target).withDensity
          (fun z => ENNReal.ofReal (d z))

def IsSmoothPrincipalBundle {nG nX nY : ℕ}
    {G : Type u} {X : Type v} {Y : Type w} [Group G] [MulAction Gᵐᵒᵖ X]
    [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanModel nG) G] [ChartedSpace (EuclideanModel nX) X]
    [ChartedSpace (EuclideanModel nY) Y] (π : X → Y) : Prop :=
  ∀ y : Y, ∃ e : Bundle.Trivialization G π, y ∈ e.baseSet ∧
    ContMDiffOn 𝓘(ℝ, EuclideanModel nX)
      (𝓘(ℝ, EuclideanModel nY).prod 𝓘(ℝ, EuclideanModel nG)) ∞
      (fun x : X => e x) e.source ∧
    ContMDiffOn (𝓘(ℝ, EuclideanModel nY).prod 𝓘(ℝ, EuclideanModel nG))
      𝓘(ℝ, EuclideanModel nX) ∞
      (fun p : Y × G => e.toOpenPartialHomeomorph.symm p) e.target ∧
    ∀ x ∈ e.source, ∀ g : G, MulOpposite.op g • x ∈ e.source ∧
      e (MulOpposite.op g • x) = ((e x).1, (e x).2 * g)

noncomputable abbrev SquareIntegrable {M : Type*} [MeasurableSpace M] (μ : Measure M) :=
  Lp ℂ 2 μ

noncomputable def productTranslation {G : Type u} {Y : Type w}
    [Group G] [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace Y]
    (μG : Measure G) (μY : Measure Y) [μG.IsMulRightInvariant]
    [SigmaFinite μG] [SigmaFinite μY] (g : G) :
    SquareIntegrable (μG.prod μY) →ₗ[ℂ] SquareIntegrable (μG.prod μY) :=
  Lp.compMeasurePreservingₗ ℂ _
    ((measurePreserving_mul_right μG g).prod (MeasurePreserving.id μY))

/-- There is a unitary intertwiner for the fibrewise action and translation
on the group coordinate of the Hilbert tensor product. -/
theorem main : ∀ {nG nX nY : ℕ} {G : Type u} {X : Type v} {Y : Type w}
    [Group G] [MulAction Gᵐᵒᵖ X]
    [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space G] [T2Space X] [T2Space Y]
    [SecondCountableTopology G] [SecondCountableTopology X] [SecondCountableTopology Y]
    [ChartedSpace (EuclideanModel nG) G] [ChartedSpace (EuclideanModel nX) X]
    [ChartedSpace (EuclideanModel nY) Y]
    [IsManifold 𝓘(ℝ, EuclideanModel nX) ∞ X]
    [IsManifold 𝓘(ℝ, EuclideanModel nY) ∞ Y]
    [LieGroup 𝓘(ℝ, EuclideanModel nG) ∞ G]
    [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace G] [BorelSpace X] [BorelSpace Y]
    (π : X → Y)
    (hπ : IsSmoothPrincipalBundle (nG := nG) (nX := nX) (nY := nY) (G := G) π)
    (μG : Measure G) (μX : Measure X) (μY : Measure Y)
    [μG.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μG] [μG.IsOpenPosMeasure]
    [SigmaFinite μG] [SigmaFinite μY]
    (hX : HasSmoothPositiveDensity (n := nX) μX)
    (hY : HasSmoothPositiveDensity (n := nY) μY)
    (hAction : ∀ g : G, MeasurePreserving (fun x : X => MulOpposite.op g • x) μX μX),
    letI : ContinuousMul G :=
      continuousMul_of_contMDiffMul (G := G) 𝓘(ℝ, EuclideanModel nG) ∞
    ∃ U : SquareIntegrable μX ≃ₗᵢ[ℂ] SquareIntegrable (μG.prod μY),
      ∀ (g : G) (f : SquareIntegrable μX),
        U (Lp.compMeasurePreservingₗ ℂ _ (hAction g) f) =
          productTranslation μG μY g (U f) := by
  sorry

end OMA.S_mo_306953
