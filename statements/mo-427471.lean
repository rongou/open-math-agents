import Mathlib

namespace OMA.S_mo_427471

open scoped ContDiff Manifold SchwartzMap
open MeasureTheory Set

universe u v

abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev Model (n : ℕ) := 𝓘(ℝ, Coord n)

section Ambient

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Coord n) X]

abbrev Test (n : ℕ) (X : Type u) [TopologicalSpace X] [ChartedSpace (Coord n) X] :=
  C^∞⟮Model n, X; ℝ⟯

abbrev ChartCutoff (x : X) :=
  {χ : Test n X // tsupport (χ : X → ℝ) ⊆ (chartAt (Coord n) x).source}

variable [IsManifold (Model n) ∞ X]

/-- Multiply a smooth function in coordinates by a cutoff supported inside the chart. -/
noncomputable def chartTest (x : X) (χ : ChartCutoff (n := n) x) (f : Coord n → ℝ)
    (hf : ContDiff ℝ ∞ f) : Test n X :=
  ⟨fun y => χ.val y • f (extChartAt (Model n) x y), by
    apply contMDiff_of_tsupport
    intro y hy
    have hy' := χ.property (tsupport_smul_subset_left _ _ hy)
    exact χ.val.contMDiff.contMDiffAt.smul
      (hf.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' hy'))⟩

/-- The sum of the L² norms of the derivatives through order m is an equivalent H^m norm. -/
noncomputable def sobolevTestNorm {d : ℕ} (m : ℕ) (f : SchwartzMap (Coord d) ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    Real.sqrt (∫ z : Coord d, ‖iteratedFDeriv ℝ j (f : Coord d → ℝ) z‖ ^ 2)

/-- The localized functional is bounded in the dual of H^m. -/
def ChartDualBound (F : Test n X → ℂ) (x : X) (χ : ChartCutoff (n := n) x) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SchwartzMap (Coord n) ℝ,
    ‖F (chartTest x χ f (f.smooth ⊤))‖ ≤ C * sobolevTestNorm m f

/-- Distributions in density form, acting on smooth real tests on the compact manifold.
Continuity is expressed by a finite Sobolev bound after each chart localization. -/
structure DensityDistribution where
  toLinearMap : Test n X →ₗ[ℝ] ℂ
  locallyBounded : ∀ (x : X) (χ : ChartCutoff (n := n) x),
    ∃ m : ℕ, ChartDualBound toLinearMap x χ m

/-- Fourier transform of a localized distribution in the chart at x.
The minus sign gives the phase exp(-i ⟪ξ,z⟫). -/
noncomputable def localizedFourier (u : DensityDistribution (n := n) (X := X))
    (x : X) (χ : ChartCutoff (n := n) x) (ξ : Coord n) : ℂ :=
  u.toLinearMap (chartTest x χ (fun z => Real.cos (inner ℝ ξ z))
      (Real.contDiff_cos.comp (innerSL ℝ ξ).contDiff)) -
    Complex.I * u.toLinearMap (chartTest x χ (fun z => Real.sin (inner ℝ ξ z))
      (Real.contDiff_sin.comp (innerSL ℝ ξ).contDiff))

/-- Membership in the smooth wave front set in the coordinates of the chart at x. -/
def InWaveFront (u : DensityDistribution (n := n) (X := X)) (x : X) (ξ : Coord n) : Prop :=
  ξ ≠ 0 ∧ ¬ ∃ (χ : ChartCutoff (n := n) x) (Γ : Set (Coord n)),
    χ.val x ≠ 0 ∧ IsOpen Γ ∧ ξ ∈ Γ ∧
      (∀ η ∈ Γ, ∀ r : ℝ, 0 < r → r • η ∈ Γ) ∧
      (∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Γ,
        (1 + ‖η‖) ^ N * ‖localizedFourier u x χ η‖ ≤ C)

variable {k : ℕ} {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coord k) Y]

/-- The actual image of Y supplies the base points of its conormal bundle. -/
def InConormalBundle (i : Y → X) (x : X) (ξ : Coord n) : Prop :=
  ∃ y : Y, i y = x ∧
    ∀ v : TangentSpace (Model k) y,
      inner ℝ ξ (mfderiv (Model k) (Model n) (extChartAt (Model n) x ∘ i) y v) = 0

/-- Globally smooth vector fields tangent to Y at every point of Y. -/
structure TangentField (i : Y → X) where
  field : ∀ x : X, TangentSpace (Model n) x
  smooth : ContMDiff (Model n) (Model n).tangent ∞
    (fun x => (⟨x, field x⟩ : TangentBundle (Model n) X))
  tangent : ∀ y : Y, field (i y) ∈ LinearMap.range
    (mfderiv (Model k) (Model n) i y).toLinearMap

/-- The transpose of a tangent-field Lie derivative on distributional densities. -/
noncomputable def transposeField (i : Y → X)
    (V : TangentField (n := n) (k := k) i) (φ : Test n X) : Test n X :=
  ⟨fun x => -(mfderiv (Model n) 𝓘(ℝ) (φ : X → ℝ) x (V.field x)), by
    have hφ := φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)
    have h := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).comp
      (hφ.comp V.smooth)
    exact h.neg⟩

/-- Transposes of the generators of Diff(X,Y) acting on tests. -/
noncomputable def transposeGenerator (i : Y → X)
    (g : Test n X ⊕ TangentField (n := n) (k := k) i) (φ : Test n X) : Test n X :=
  match g with
  | .inl a => a * φ
  | .inr V => transposeField (k := k) i V φ

/-- Conormality requires a single Sobolev order for all words in the generators.
Finite linear combinations then give the same order for the generated algebra. -/
def IsConormal (i : Y → X) (u : DensityDistribution (n := n) (X := X)) : Prop :=
  ∃ m : ℕ, ∀ (word : List (Test n X ⊕ TangentField (n := n) (k := k) i))
      (x : X) (χ : ChartCutoff (n := n) x),
    ChartDualBound
      (fun φ => u.toLinearMap (word.foldl (fun ψ g => transposeGenerator (k := k) i g ψ) φ))
      x χ m

end Ambient

/--
Conormal distributions and the wave front set, asked by Jesús A. Álvarez López.
Source: https://mathoverflow.net/questions/427471

Does wave front containment in the conormal bundle of Y imply that a distribution
on X is conormal at Y?

The opening sentence takes X smooth and closed, so X is modelled on Euclidean
space and is compact and Hausdorff. The usual second-countability axiom is
included. In the same sentence, regular submanifold means smoothly embedded,
with its induced topology. Its image can be nonclosed, as for a punctured circle
in a torus. Both dimensions are arbitrary. The containment in the second
sentence uses nonzero covectors, identified with Euclidean frequencies in each
point's chart, and tests annihilation of the tangent space at points of Y itself.
The wave front criterion uses a cutoff nonzero at the base point and rapid
decay in an open positive cone. The Fourier normalization uses exp(-i ⟪ξ,z⟫).

The author's definition in comment 1100860 uses one Sobolev order for the entire
algebra generated by multiplication and globally smooth vector fields tangent
to Y. Real test functions with complex values for the functional recover complex
tests by complexification. Density form corresponds to multiplying scalar
distributions by any smooth positive density. The resulting Lie derivative
differs from the scalar derivative by smooth multiplication, already a generator.
By compactness, chart-cutoff H^(-m) bounds at one fixed m give global H^(-m)
membership, using a finite partition of unity. Integer orders -m suffice in the
union over all real orders since each H^s embeds in H^(-m) for sufficiently large
m. The estimate constants can vary with the operator and the cutoff.

On the two-torus with a coordinate circle, cut off exp(i/t) in the normal
coordinate t. Integration by parts in the tangential coordinate gives rapid
decay in directions with a nonzero tangential component. A tangential cutoff
on an arc away from a puncture also gives an example for a nonclosed Y.
Phase-canceling tests supported at t comparable to ε pair
with (t∂ₜ)^k u at order ε^(1−k), against H^m test norms of order at most
ε^(1/2−2m). Taking k ≥ 2m+1 violates the estimate for each proposed m. This
agrees with numerical quadrature for m = 0, 1, 2 and k = 2m+1. Halving ε
from 2⁻⁸ to 2⁻⁹ gave pairing exponents 0, -1.9999, -3.9992, compared with
0, -2, -4, and test norm exponents 0.5, -1.4991, -3.4950, compared with
0.5, -1.5, -3.5. The posted negative answer proposes using uncontrolled
normal oscillation at a point. Its displayed example with exp(-1/t²) is
smooth after extension at zero. The torus check uses exp(i/t).
Answer: https://mathoverflow.net/a/463648
-/
theorem main :
    ∀ (n k : ℕ) (X : Type u) (Y : Type v)
      [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
      [ChartedSpace (Coord n) X] [IsManifold (Model n) ∞ X]
      [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
      [ChartedSpace (Coord k) Y] [IsManifold (Model k) ∞ Y]
      (i : Y → X), Manifold.IsSmoothEmbedding (Model k) (Model n) ∞ i →
      ∀ u : DensityDistribution (n := n) (X := X),
        (∀ (x : X) (ξ : Coord n), InWaveFront u x ξ → InConormalBundle (k := k) i x ξ) →
        IsConormal (k := k) i u := by
  sorry

end OMA.S_mo_427471
