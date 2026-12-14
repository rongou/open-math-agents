import Mathlib

/-!
# Higher order Sobolev inequality

Source: https://mathoverflow.net/questions/68893
Credit: @Eloitor

The affirmative answer is Theorem 2, (11), of S. Mazumdar,
https://arxiv.org/abs/1512.02126, with k = 3. Equations (5) and (7)
give the odd-order energy and the equivalent Sobolev norm used here.
The fourth-order inequality in the question is background.
-/

namespace OMA.S_mo_68893

open Bundle Manifold MeasureTheory
open scoped ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def critical (n : ℕ) : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 6)

noncomputable def normSq {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (q : ℝ) (u : A → ℝ) : ℝ :=
  (∫ x, |u x| ^ q ∂μ) ^ (2 / q)

/-- Best coefficient for the squared norm. Smooth compactly supported functions
are dense in the homogeneous Euclidean Sobolev space of (10). -/
noncomputable def euclideanBest (n : ℕ) : ℝ :=
  sInf {K : ℝ | 0 ≤ K ∧ ∀ f : E n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    normSq volume (critical n) f ≤
      K * ∫ x, ‖gradient (Laplacian.laplacian f) x‖ ^ 2}

section Geometry

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

abbrev MetricData (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (fun x : M => TangentSpace 𝓘(ℝ, E n) x)

abbrev FieldOn (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M] :=
  (x : M) → TangentSpace 𝓘(ℝ, E n) x

/-- Coordinate vector at the point with coordinates y. -/
noncomputable def coordVector (c : OpenPartialHomeomorph M (E n)) (y : E n) (i : Fin n) :
    TangentSpace 𝓘(ℝ, E n) (c.symm y) :=
  mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) c.symm y
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (EuclideanSpace.single i 1))

noncomputable def gram (g : MetricData n M) (c : OpenPartialHomeomorph M (E n))
    (y : E n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => g.inner (c.symm y) (coordVector c y i) (coordVector c y j)

variable [MeasurableSpace M]

/-- In each chart the Riemannian volume has density √det(gᵢⱼ) relative to dx. -/
def IsVolume (g : MetricData n M) (μ : Measure M) : Prop :=
  ∀ a : M,
    let c := chartAt (E n) a
    Measure.map c (μ.restrict c.source) =
      (volume.restrict c.target).withDensity
        (fun y => ENNReal.ofReal (Real.sqrt (gram g c y).det))

/-- Distributional derivative in direction i in an open coordinate domain.
Both integrals use ordinary Lebesgue measure in coordinates. -/
def WeakPartial (s : Set (E n)) (u v : E n → ℝ) (i : Fin n) : Prop :=
  LocallyIntegrableOn u s ∧ LocallyIntegrableOn v s ∧
  ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
    (∫ y in s, v y * φ y) =
      -(∫ y in s, u y * fderiv ℝ φ y (EuclideanSpace.single i 1))

/-- u belongs to H¹ with weak gradient X. Its coordinate partials are
the covariant components of X, obtained by pairing with coordinate vectors. -/
def HasH1Gradient (g : MetricData n M) (μ : Measure M) (u : M → ℝ)
    (X : FieldOn n M) : Prop :=
  MemLp u 2 μ ∧ Integrable (fun x => g.inner x (X x) (X x)) μ ∧
  ∀ (a : M) (i : Fin n),
    let c := chartAt (E n) a
    WeakPartial c.target (u ∘ c.symm)
      (fun y => g.inner (c.symm y) (X (c.symm y)) (coordVector c y i)) i

/-- On a closed smooth manifold, H³ is equivalently the space of u in H¹
whose weak Laplacian d is in H¹, by elliptic regularity. We take Δ = -div grad.
The last identity tests Δu = d against every smooth scalar function. -/
def HasH3Data (g : MetricData n M) (μ : Measure M) (u d : M → ℝ)
    (X Y : FieldOn n M) : Prop :=
  HasH1Gradient g μ u X ∧ HasH1Gradient g μ d Y ∧
  ∀ φ : M → ℝ, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ φ →
    (∫ x, d x * φ x ∂μ) =
      ∫ x, NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ x)
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) φ x (X x)) ∂μ

end Geometry

/-- The constant B may depend on the closed Riemannian manifold and ε.
Here d = Δu, X = ∇u and Y = ∇Δu. -/
theorem main :
    ∀ (n : ℕ), 6 < n →
    ∀ (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
      [MeasurableSpace M] [BorelSpace M] (g : MetricData n M) (μ : Measure M),
    IsVolume g μ →
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ (u d : M → ℝ) (X Y : FieldOn n M),
      HasH3Data g μ u d X Y →
      MemLp u (ENNReal.ofReal (critical n)) μ ∧
      normSq μ (critical n) u ≤
        (euclideanBest n + ε) * (∫ x, g.inner x (Y x) (Y x) ∂μ) +
        B * (∫ x, (d x ^ 2 + g.inner x (X x) (X x) + u x ^ 2) ∂μ) := by
  sorry

end OMA.S_mo_68893
