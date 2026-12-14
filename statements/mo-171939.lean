import Mathlib

/-!
# Inductive and projective tensor products
Source: https://mathoverflow.net/questions/171939

For real or complex locally convex spaces, equality of the two tensor topologies can be
tested on their absolutely convex zero neighborhoods. A projective neighborhood
of this kind contains the pure tensors of a rectangle of zero neighborhoods.
An inductive neighborhood of this kind pulls back to a zero neighborhood along
each of the canonical linear maps obtained by fixing one factor.

The criterion below takes arbitrary zero neighborhoods independently at each
point of either factor. Form the algebraic absolutely convex hull of all the
resulting pure tensors. The two tensor topologies agree exactly when every
such hull contains the pure tensors of a single rectangle of zero neighborhoods.
The hull consists of finite real absolutely convex combinations taken in the
algebraic tensor product.

The Baire-space conclusion includes the example of two Fréchet spaces.
The universal mapping property uses bilinear maps into locally convex
targets. In fact, testing all seminormed targets suffices. Testing only the
scalar field gives a strictly weaker property, even over the real numbers
and with Hausdorff locally convex factors.
-/

open Set Filter TensorProduct
open scoped Topology TensorProduct

namespace OMA.S_mo_171939

universe u v w

variable {𝕜 : Type u} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {E : Type v} {F : Type w} [AddCommGroup E] [AddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
  [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]

/-- Absolutely convex zero neighborhoods for the inductive tensor topology. -/
def InductiveDisk (D : Set (E ⊗[𝕜] F)) : Prop :=
  AbsConvex ℝ D ∧
    (∀ x : E, {y : F | x ⊗ₜ[𝕜] y ∈ D} ∈ 𝓝 0) ∧
    (∀ y : F, {x : E | x ⊗ₜ[𝕜] y ∈ D} ∈ 𝓝 0)

/-- Absolutely convex zero neighborhoods for the projective tensor topology. -/
def ProjectiveDisk (D : Set (E ⊗[𝕜] F)) : Prop :=
  AbsConvex ℝ D ∧
    ∃ (A : Set E) (B : Set F), A ∈ 𝓝 0 ∧ B ∈ 𝓝 0 ∧
      ∀ x ∈ A, ∀ y ∈ B, x ⊗ₜ[𝕜] y ∈ D

/-- Equality of the two locally convex tensor topologies is equality of these
two bases of absolutely convex zero neighborhoods. -/
def TensorTopologiesAgree : Prop :=
  ∀ D : Set (E ⊗[𝕜] F), InductiveDisk D ↔ ProjectiveDisk D

/-- The pure tensors cut out by the independently assigned zero neighborhoods
of the two factors. -/
def sliceTensors (U : F → Set E) (V : E → Set F) : Set (E ⊗[𝕜] F) :=
  {z | ∃ (x : E) (y : F), (x ∈ U y ∨ y ∈ V x) ∧ z = x ⊗ₜ[𝕜] y}

/-- The rectangle condition stated purely in terms of neighborhoods in the
factors and the algebraic tensor product. -/
def HullCriterion : Prop :=
  ∀ (U : F → Set E) (V : E → Set F),
    (∀ y, U y ∈ 𝓝 0) → (∀ x, V x ∈ 𝓝 0) →
    ∃ (A : Set E) (B : Set F), A ∈ 𝓝 0 ∧ B ∈ 𝓝 0 ∧
      ∀ x ∈ A, ∀ y ∈ B, x ⊗ₜ[𝕜] y ∈ absConvexHull ℝ (sliceTensors (𝕜 := 𝕜) U V)

/-- A linear functional on the algebraic tensor product represents a scalar
bilinear form by evaluation on pure tensors. -/
def ScalarFormsAgree : Prop :=
  ∀ L : (E ⊗[𝕜] F) →ₗ[𝕜] 𝕜,
    (∀ x : E, Continuous fun y : F => L (x ⊗ₜ[𝕜] y)) →
    (∀ y : F, Continuous fun x : E => L (x ⊗ₜ[𝕜] y)) →
    Continuous fun z : E × F => L (z.1 ⊗ₜ[𝕜] z.2)

/-- The corresponding test for scalar forms. Each linear functional in the
algebraic polar of a slice hull must be in the polar of some rectangle.
Here membership in a polar means that the norm is bounded by one. -/
def PolarCriterion : Prop :=
  ∀ (U : F → Set E) (V : E → Set F),
    (∀ y, U y ∈ 𝓝 0) → (∀ x, V x ∈ 𝓝 0) →
    ∀ L : (E ⊗[𝕜] F) →ₗ[𝕜] 𝕜,
      (∀ z ∈ absConvexHull ℝ (sliceTensors (𝕜 := 𝕜) U V), ‖L z‖ ≤ 1) →
      ∃ (A : Set E) (B : Set F), A ∈ 𝓝 0 ∧ B ∈ 𝓝 0 ∧
        ∀ x ∈ A, ∀ y ∈ B, ‖L (x ⊗ₜ[𝕜] y)‖ ≤ 1

/-- Joint continuity for separately continuous bilinear maps into all
seminormed targets, expressed through their algebraic tensor lifts. -/
def SeminormedTargetsAgree : Prop :=
  ∀ (G : Type (max v w)) [SeminormedAddCommGroup G] [Module 𝕜 G]
    [NormedSpace ℝ G] [IsScalarTower ℝ 𝕜 G],
    ∀ L : (E ⊗[𝕜] F) →ₗ[𝕜] G,
      (∀ x : E, Continuous fun y : F => L (x ⊗ₜ[𝕜] y)) →
      (∀ y : F, Continuous fun x : E => L (x ⊗ₜ[𝕜] y)) →
      Continuous fun z : E × F => L (z.1 ⊗ₜ[𝕜] z.2)

/-- A real Hausdorff locally convex space, bundled to state the counterexample. -/
structure RealLCS where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℝ carrier]
  [topology : TopologicalSpace carrier]
  [topologicalAddGroup : IsTopologicalAddGroup carrier]
  [continuousSMul : ContinuousSMul ℝ carrier]
  [locallyConvex : LocallyConvexSpace ℝ carrier]
  [hausdorff : T2Space carrier]

/-- The scalar condition can hold even when the tensor topologies differ. -/
def ScalarCounterexample : Prop :=
  ∃ E F : RealLCS,
    letI := E.addCommGroup
    letI := F.addCommGroup
    letI := E.module
    letI := F.module
    letI := E.topology
    letI := F.topology
    ScalarFormsAgree (𝕜 := ℝ) (E := E.carrier) (F := F.carrier) ∧
      ¬ TensorTopologiesAgree (𝕜 := ℝ) (E := E.carrier) (F := F.carrier)

theorem main :
    ∀ [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ E] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ E] [LocallyConvexSpace ℝ F],
    (TensorTopologiesAgree (𝕜 := 𝕜) (E := E) (F := F) ↔ HullCriterion (𝕜 := 𝕜) (E := E) (F := F)) ∧
      (ScalarFormsAgree (𝕜 := 𝕜) (E := E) (F := F) ↔ PolarCriterion (𝕜 := 𝕜) (E := E) (F := F)) ∧
      (HullCriterion (𝕜 := 𝕜) (E := E) (F := F) → PolarCriterion (𝕜 := 𝕜) (E := E) (F := F)) ∧
      (BaireSpace E → FirstCountableTopology F → TensorTopologiesAgree (𝕜 := 𝕜) (E := E) (F := F)) ∧
      (TensorTopologiesAgree (𝕜 := 𝕜) (E := E) (F := F) ↔
        SeminormedTargetsAgree (𝕜 := 𝕜) (E := E) (F := F)) ∧
      ScalarCounterexample := by
  sorry

end OMA.S_mo_171939
