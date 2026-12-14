import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Cobordism invariance of the Friedlander–Nadirashvili invariants

Source: Mikhail Karpukhin and Vladimir Medvedev,
*On the Friedlander–Nadirashvili invariants of surfaces*, Conjecture 1.8,
https://arxiv.org/html/1901.09443#S1.SS3.
Credit: @samuelmichelich

The paper starts the eigenvalue list with the simple eigenvalue zero, as on a
connected closed manifold. The cobordisms are unoriented, as in §1.3.
-/

namespace OMA.S_arxiv_1901_09443

open Bundle Manifold MeasureTheory
open scoped ContDiff

universe u

noncomputable section

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev RoundSphere (n : ℕ) := Metric.sphere (0 : Coordinates (n + 1)) 1

abbrev SmoothMetric (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] :=
  ContMDiffRiemannianMetric (𝓡 n) ∞ (Coordinates n) (fun x : M => TangentSpace (𝓡 n) x)

section Spectrum

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T3Space M] [MeasurableSpace M] [BorelSpace M]

/-- Riemannian volume is Hausdorff measure for the intrinsic distance, rescaled so
the corresponding measure on Euclidean space agrees with Lebesgue measure. -/
def volumeOfMetric (g : SmoothMetric n M) : Measure M :=
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Coordinates n) (fun x : M => TangentSpace (𝓡 n) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let B := Metric.ball (0 : Coordinates n) 1
  (volume B / Measure.hausdorffMeasure (n : ℝ) B) • Measure.hausdorffMeasure (n : ℝ)

/-- The squared length of the differential of f in the dual metric. -/
def energyDensity (g : SmoothMetric n M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (x : M) : ℝ :=
  sSup {a : ℝ | ∃ v : TangentSpace (𝓡 n) x,
    a = (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v) ^ 2 / g.inner x v v}

def rayleighQuotient (g : SmoothMetric n M) (f : C^∞⟮𝓡 n, M; ℝ⟯) : ℝ :=
  (∫ x, energyDensity g f x ∂(volumeOfMetric g)) /
    (∫ x, (f x) ^ 2 ∂(volumeOfMetric g))

/-- The eigenvalues of the nonnegative Laplacian, indexed from zero and
counted with multiplicity by the Rayleigh min–max principle. The trial
subspaces of dimension k+1 may be taken in the smooth functions. -/
def laplaceEigenvalue (g : SmoothMetric n M) (k : ℕ) : ℝ :=
  sInf {a : ℝ | ∃ U : Submodule ℝ (C^∞⟮𝓡 n, M; ℝ⟯),
    Module.finrank ℝ U = k + 1 ∧
      a = sSup {b : ℝ | ∃ f ∈ U, f ≠ 0 ∧ b = rayleighQuotient g f}}

def InConformalClass (g h : SmoothMetric n M) : Prop :=
  ∃ u : C^∞⟮𝓡 n, M; ℝ⟯, ∀ x v w, h.inner x v w = Real.exp (2 * u x) * g.inner x v w

def conformalEigenvalue (g : SmoothMetric n M) (k : ℕ) : ℝ :=
  sSup {a : ℝ | ∃ h : SmoothMetric n M, InConformalClass g h ∧
    a = laplaceEigenvalue h k * (volumeOfMetric h Set.univ).toReal ^ (2 / (n : ℝ))}

def friedlanderNadirashvili (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M] (k : ℕ) : ℝ :=
  sInf (Set.range (fun g : SmoothMetric n M => conformalEigenvalue g k))

/-- The canonical round metric is the pullback of the Euclidean inner product
under the inclusion of the unit sphere. -/
def IsRoundMetric (g : SmoothMetric n (RoundSphere n)) : Prop :=
  ∀ (x : RoundSphere n) (v w : TangentSpace (𝓡 n) x),
    let d := mfderiv (𝓡 n) (𝓘(ℝ, Coordinates (n + 1)))
      (fun y : RoundSphere n => y.val) x
    g.inner x v w = inner ℝ (d v) (d w)

end Spectrum

section Cobordism

variable {n : ℕ} {M N W : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace W] [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

/-- An injective immersion of a compact boundary component into W is a smooth
embedding. Together the images below specify the full boundary. -/
def IsBoundaryEmbedding (e : C^∞⟮𝓡 n, M; 𝓡∂ (n + 1), W⟯) : Prop :=
  Function.Injective e ∧ ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) e x)

def IsCobordant (n : ℕ) (M N : Type u) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) N] : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W)
    (_ : SecondCountableTopology W) (_ : CompactSpace W)
    (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W) (_ : IsManifold (𝓡∂ (n + 1)) ∞ W),
    ∃ (e : C^∞⟮𝓡 n, M; 𝓡∂ (n + 1), W⟯) (f : C^∞⟮𝓡 n, N; 𝓡∂ (n + 1), W⟯),
      IsBoundaryEmbedding e ∧ IsBoundaryEmbedding f ∧
        Disjoint (Set.range e) (Set.range f) ∧
        Set.range e ∪ Set.range f = (𝓡∂ (n + 1)).boundary W

def Bounds (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W)
    (_ : SecondCountableTopology W) (_ : CompactSpace W)
    (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W) (_ : IsManifold (𝓡∂ (n + 1)) ∞ W),
    ∃ e : C^∞⟮𝓡 n, M; 𝓡∂ (n + 1), W⟯,
      IsBoundaryEmbedding e ∧ Set.range e = (𝓡∂ (n + 1)).boundary W

end Cobordism

theorem main :
    ∀ (n k : ℕ), 0 < n → 0 < k →
      ∀ (M : Type u) [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
        [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates n) M]
        [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M],
        (∀ (N : Type u) [TopologicalSpace N] [T3Space N] [SecondCountableTopology N]
          [CompactSpace N] [ConnectedSpace N] [ChartedSpace (Coordinates n) N]
          [IsManifold (𝓡 n) ∞ N] [MeasurableSpace N] [BorelSpace N],
          IsCobordant n M N → friedlanderNadirashvili n M k = friedlanderNadirashvili n N k) ∧
        (Bounds n M → ∃ g : SmoothMetric n (RoundSphere n), IsRoundMetric g ∧
          friedlanderNadirashvili n M k = friedlanderNadirashvili n (RoundSphere n) k ∧
          friedlanderNadirashvili n (RoundSphere n) k = conformalEigenvalue g k) := by
  sorry

end

end OMA.S_arxiv_1901_09443
