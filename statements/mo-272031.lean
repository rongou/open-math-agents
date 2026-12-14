import Mathlib

/-!
# A cut-off function with controlled gradient

Source: https://mathoverflow.net/questions/272031

For the first question take the action of the additive real line on the plane by
translations in the first coordinate. The orbit projection is the second coordinate
and the action is proper: its action graph is a closed embedding, with inverse on
its image obtained by subtracting the first coordinates. The fixed smooth metric
is `exp (-2 * x^2) dx^2 + dy^2`. The norm of the differential in this metric
is computed on the horizontal and vertical unit vectors. Haar integration on an
orbit is integration in its first coordinate, by translation and reflection
invariance of Lebesgue measure.

For the second question the approximating functions can be taken smooth and either
constant or compactly supported. In both cases their differentials fade at infinity.
The uniform limit is itself a smooth, nonnegative, orbit-normalized cut-off.
If the approximating functions are also required to be normalized cut-offs,
the first part rules them out in the translation example.
-/

open Set MeasureTheory
open scoped ContDiff Manifold Topology

namespace OMA.S_mo_272031

/-- The support, nonnegativity, boundedness, and normalization in the translation example. -/
def TranslationCutOff (f : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x) ∧ (∃ B : ℝ, ∀ x, f x ≤ B) ∧
  (∀ K : Set ℝ, IsCompact K → IsCompact (tsupport f ∩ Prod.snd ⁻¹' K)) ∧
  ∀ y : ℝ, (∫ t : ℝ, f (t, y)) = 1

/-- The norm of the differential in the fixed Gaussian metric. -/
noncomputable def GaussianDifferentialNorm (f : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.sqrt ((Real.exp (x ^ 2) * deriv (fun t : ℝ => f (t, y)) x) ^ 2 +
    (deriv (fun t : ℝ => f (x, t)) y) ^ 2)

/-- The differential norm tends to zero outside compact sets. -/
def GaussianFades (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ K : Set (ℝ × ℝ), IsCompact K ∧
    ∀ x y : ℝ, (x, y) ∉ K → GaussianDifferentialNorm f x y < ε

/-- The action graph for translation in the horizontal coordinate. -/
def translationGraph (p : ℝ × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((p.1 + p.2.1, p.2.2), p.2)

section General

variable {G M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M]
  [MulAction G M] [MeasurableSpace G]

/-- The projection to the space of orbits. -/
abbrev orbitProjection : M → Quotient (MulAction.orbitRel G M) := @Quotient.mk' M (MulAction.orbitRel G M)

/-- The cut-off conditions for a fixed left Haar measure. -/
def IsCutOff (μ : Measure G) (f : M → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∃ B : ℝ, ∀ x, f x ≤ B) ∧
  (∀ K : Set (Quotient (MulAction.orbitRel G M)), IsCompact K →
    IsCompact (tsupport f ∩ orbitProjection (G := G) ⁻¹' K)) ∧
  ∀ x : M, (∫ g : G, f (g⁻¹ • x) ∂μ) = 1

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- A smooth cut-off in the uniform closure of smooth constants and smooth
compactly supported functions, with the initial cut-off existence as in the question. -/
def SmoothApproximation (μ : Measure G) : Prop :=
  (∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ IsCutOff μ u) →
  ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ IsCutOff μ f ∧
    ∀ ε > (0 : ℝ), ∃ v : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ v ∧ ((∃ a : ℝ, ∀ x, v x = a) ∨ HasCompactSupport v) ∧
      ∀ x, |f x - v x| < ε

end General

theorem main :
    IsProperMap translationGraph ∧
    (¬ ∃ f : ℝ × ℝ → ℝ, TranslationCutOff f ∧ GaussianFades f) ∧
    (∀ {G M E H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
      [IsManifold I ∞ M] [MulAction G M] [ProperSMul G M]
      (μ : Measure G) [Measure.IsHaarMeasure μ] [Measure.InnerRegular μ],
      (∀ g : G, ContMDiff I I ∞ (fun x : M => g • x)) → SmoothApproximation (M := M) I μ) := by
  sorry

end OMA.S_mo_272031
