import Mathlib

/-!
# Smooth and decaying matrix coefficients

Source: https://mathoverflow.net/questions/432812

Use a continuously embedded invariant test-vector space with a topology in
which the orbit is smooth. Applying a functional from its continuous dual
commutes with differentiation, since each derivative is a limit of difference
quotients. In a Hilbert representation the smooth-vector topology can be
given by the operator norms of the orbit jets at the identity. Scalar
Hilbert smoothness implies norm smoothness, so the same smooth vectors
arise from either definition. Hilbert pairings are continuous for the
smooth-vector topology, which also admits distribution vectors. An
algebraic linear functional can destroy continuity.

For a fixed functional, the vectors with smooth scalar coefficients form an
invariant linear subspace. Smoothness by itself gives no decay on a
noncompact group. An integrable majorant of the required order, measured
with respect to Haar measure, is one sufficient condition.

For real translations on Schwartz space, the dual pairing includes all
tempered distributions. Point evaluation gives a translated Schwartz
function, whereas integration can give a nonzero constant.
-/

open MeasureTheory Set
open scoped ContDiff Manifold SchwartzMap ENNReal Topology

namespace OMA.S_mo_432812

noncomputable section

/-- Translations on real-line Schwartz test vectors. -/
def schwartzTranslate (t : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compSubConstCLM ℂ t f

/-- Iterated Fréchet differentials with values in a topological vector space, evaluated
at fixed directions. The derivatives are taken in the topology of the space itself.
For a finite-dimensional source the operator topology is determined by a finite basis. -/
def LocallyConvexSmoothOn {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (f : E → V) (s : Set E) : Prop :=
  ∃ J : (n : ℕ) → (Fin n → E) → E → V,
    (∀ x ∈ s, J 0 Fin.elim0 x = f x) ∧
    ∀ n d x, x ∈ s → ∃ D : E →L[ℝ] V,
      HasFDerivWithinAt (J n d) D s x ∧ ∀ h, D h = J (n + 1) (Fin.cons h d) x

/-- Preservation of smoothness under a scalar functional on a locally convex test space. -/
def LocalTestDualTheorem : Prop :=
  ∀ (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace V] [AddCommGroup V]
    [IsTopologicalAddGroup V] [Module ℝ V] [ContinuousSMul ℝ V]
    [LocallyConvexSpace ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
    (s : Set E) (_hs : IsOpen s) (f : E → V),
    LocallyConvexSmoothOn f s →
      ∀ a : V →L[ℂ] ℂ, ContDiffOn ℝ ∞ (fun x => a (f x)) s

/-- Weak and norm smoothness agree for Hilbert-valued maps on finite-dimensional charts. -/
def HilbertWeakTheorem : Prop :=
  ∀ (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (s : Set E) (_hs : IsOpen s) (f : E → V),
    (∀ w : V, ContDiffOn ℝ ∞ (fun x => inner ℂ w (f x)) s) ↔ ContDiffOn ℝ ∞ f s

/-- A locally convex orbit is tested in every source chart. Weak Hilbert smoothness
is tested against every Hilbert vector, and implies norm smoothness on the manifold. -/
def ManifoldBridges : Prop :=
    (∀ (E G V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G]
      [IsManifold 𝓘(ℝ, E) ∞ G] [TopologicalSpace V] [AddCommGroup V]
      [IsTopologicalAddGroup V] [Module ℝ V] [ContinuousSMul ℝ V]
      [LocallyConvexSpace ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] (orbit : G → V),
      (∀ x : G, LocallyConvexSmoothOn (orbit ∘ (extChartAt 𝓘(ℝ, E) x).symm)
        (extChartAt 𝓘(ℝ, E) x).target) →
      ∀ a : V →L[ℂ] ℂ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun g => a (orbit g))) ∧
    (∀ (E G V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G]
      [IsManifold 𝓘(ℝ, E) ∞ G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [CompleteSpace V] (orbit : G → V),
      (∀ w : V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun g => inner ℂ w (orbit g))) ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ orbit)

section SmoothVectors

variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- The smooth vectors of a continuous-linear representation, with smoothness in the norm. -/
def smoothVectors (π : G →* (V →L[ℂ] V)) : Submodule ℂ V where
  carrier := {v | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g => π g v)}
  zero_mem' := by simpa using
    (contMDiff_const : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun _ : G => (0 : V)))
  add_mem' := by
    intro v w hv hw
    exact (hv.add hw).congr fun g => map_add (π g) v w
  smul_mem' := by
    intro c v hv
    let L : V →L[ℝ] V := (c • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
    exact (L.contMDiff.comp hv).congr fun g => map_smul (π g) c v

/-- The orbit on the subspace of smooth vectors. -/
def smoothOrbit [ContMDiffMul 𝓘(ℝ, E) ∞ G] (π : G →* (V →L[ℂ] V))
    (v : smoothVectors (E := E) π) (g : G) : smoothVectors (E := E) π := by
  refine ⟨π g v, ?_⟩
  have h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun x : G => π x v) := v.property
  have hR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : G => x * g) :=
    contMDiff_id.mul contMDiff_const
  exact (h.comp hR).congr fun x => by simp [map_mul]

/-- The identity-chart orbit jet of order n, with its usual multilinear operator norm. -/
def orbitJet (π : G →* (V →L[ℂ] V)) (n : ℕ) (v : smoothVectors (E := E) π) :
    E [×n]→L[ℝ] V :=
  iteratedFDeriv ℝ n (fun u => π ((extChartAt 𝓘(ℝ, E) (1 : G)).symm u) v)
    (extChartAt 𝓘(ℝ, E) (1 : G) 1)

/-- The smooth-vector topology is generated by the norms of all identity-chart orbit jets.
The zeroth jet records the original norm and the higher jets record differentiated vectors. -/
def smoothVectorTopology (π : G →* (V →L[ℂ] V)) : TopologicalSpace (smoothVectors (E := E) π) :=
  TopologicalSpace.induced (fun v n => orbitJet π n v)
    (inferInstance : TopologicalSpace ((n : ℕ) → E [×n]→L[ℝ] V))

end SmoothVectors

/-- Every continuous linear functional for the smooth-vector topology gives a smooth
coefficient. The continuity hypothesis is on that topology, and permits distribution vectors. -/
def SmoothDistributionTheorem : Prop :=
  ∀ (E G V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [ContMDiffMul 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (π : G →* (V →L[ℂ] V)),
    letI := smoothVectorTopology (E := E) π
    Continuous (fun v : smoothVectors (E := E) π => (v : V)) ∧
    ∀ (v : smoothVectors (E := E) π) (a : smoothVectors (E := E) π →L[ℂ] ℂ),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun g => a (smoothOrbit (E := E) π v g))

/-- The coefficient can be tested on the scalar function for each test dual vector.
The distribution examples use the continuous dual of Schwartz space. -/
theorem main :
    LocalTestDualTheorem ∧ HilbertWeakTheorem ∧ ManifoldBridges ∧ SmoothDistributionTheorem ∧
    (∀ (E G H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace G] [ChartedSpace H G]
      (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
      [IsScalarTower ℝ ℂ V] (orbit : G → V),
      ContMDiff I 𝓘(ℝ, V) ∞ orbit →
      ∀ a : V →L[ℂ] ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => a (orbit g))) ∧
    (∀ (f : 𝓢(ℝ, ℂ)) (a : 𝓢'(ℝ, ℂ)),
      ContDiff ℝ ∞ (fun t => a (schwartzTranslate t f))) ∧
    (∀ (f : 𝓢(ℝ, ℂ)) (x t : ℝ),
      TemperedDistribution.delta x (schwartzTranslate t f) = f (x - t) ∧
      (volume : Measure ℝ).toTemperedDistribution (schwartzTranslate t f) = ∫ y, f y) ∧
    (∀ (f : 𝓢(ℝ, ℂ)) (x : ℝ) (p : ℝ≥0∞), p ≠ 0 →
      MemLp (fun t => TemperedDistribution.delta x (schwartzTranslate t f)) p volume) ∧
    (∀ (f : 𝓢(ℝ, ℂ)) (p : ℝ≥0∞), p ≠ 0 → p ≠ ⊤ →
      (∫ y, f y) ≠ 0 →
      ¬ MemLp (fun t => (volume : Measure ℝ).toTemperedDistribution (schwartzTranslate t f))
        p volume) ∧
    (∃ f : 𝓢(ℝ, ℂ), (∫ y, f y) = 1) ∧
    (∀ (E G H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace G] [ChartedSpace H G] [Group G]
      (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : G →* Module.End ℂ V) (a : V →ₗ[ℂ] ℂ),
      (∀ h : G, ContMDiff I I ∞ (fun g : G => g * h)) →
      ∃ W : Submodule ℂ V,
        (∀ v, v ∈ W ↔ ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => a (π g v))) ∧
        ∀ (h : G) (v : V), v ∈ W → π h v ∈ W) ∧
    (∀ (G : Type) [MeasurableSpace G] (μ : Measure G) (p : ℝ≥0∞)
      (f : G → ℂ) (bound : G → ℝ), AEStronglyMeasurable f μ →
      MemLp bound p μ → (∀ᵐ g ∂μ, ‖f g‖ ≤ bound g) → MemLp f p μ) ∧
    (∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (_ : CompleteSpace V) (π : ℝ → V →L[ℂ] V) (v : V) (a : V →ₗ[ℂ] ℂ),
      π 0 = 1 ∧ (∀ t s, π (t + s) = π t * π s) ∧
      ContDiff ℝ ∞ (fun t => π t v) ∧ ¬ Continuous (fun t => a (π t v))) := by
  sorry

end

end OMA.S_mo_432812
