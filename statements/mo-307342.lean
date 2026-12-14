import Mathlib

/-!
# Transport of the support of a microlocal defect measure

Source: https://mathoverflow.net/questions/307342

These are the two flow arguments in the proof of Burq and Gerard, Theorem 6.1.
The assumptions start at the test integral identity supplied in the question;
they do not assert the existence or the transport equation of the defect measure.

The flow on the cosphere is obtained by projecting the Hamiltonian flow of the
degree-one symbol `q = |xi|^(1-m) p`. Its positive weight in the pullback of a
test of degree `1-m` is the norm of the evolved covector to that power.
Part one is about the zero extension of the pullback, not global existence of
the Hamiltonian flow. The extension is locally zero where the flow is undefined.
We use the maximal Hamiltonian flows and the radial equivariance (6.7),
which precede the steps asked about. The product rule and the positive
changes of time are conclusions, not assumptions.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace OMA.S_mo_307342

abbrev Phase (d : ℕ) := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

def cosphereSet {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Set (Phase d) :=
  {z | z.1 ∈ Ω ∧ ‖z.2‖ = 1}

abbrev Cosphere {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) := ↥(cosphereSet Ω)

def phaseSet {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Set (Phase d) :=
  {z | z.1 ∈ Ω ∧ z.2 ≠ 0}

noncomputable def normalize {d : ℕ} (z : Phase d) : Phase d :=
  (z.1, ‖z.2‖⁻¹ • z.2)

def dilate {d : ℕ} (r : ℝ) (z : Phase d) : Phase d := (z.1, r • z.2)

noncomputable def radialWeight {d : ℕ} (m : ℝ) (z : Phase d) : ℝ :=
  ‖z.2‖ ^ (1 - m)

noncomputable def reduced {d : ℕ} (m : ℝ) (p : Phase d → ℝ) : Phase d → ℝ :=
  fun z => radialWeight m z * p z

/-- The Riesz representatives of the two partial differentials, in Hamiltonian order. -/
noncomputable def hamiltonian {d : ℕ} (p : Phase d → ℝ) (z : Phase d) : Phase d :=
  let E := EuclideanSpace ℝ (Fin d)
  let D := fderiv ℝ p z
  ((InnerProductSpace.toDual ℝ E).symm (D.comp (ContinuousLinearMap.inr ℝ E E)),
   -(InnerProductSpace.toDual ℝ E).symm (D.comp (ContinuousLinearMap.inl ℝ E E)))

def trajectory {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : Phase d → ℝ)
    (I : Set ℝ) (γ : ℝ → Phase d) : Prop :=
  IsOpen I ∧ Convex ℝ I ∧ MapsTo γ I (phaseSet Ω) ∧
    ∀ t ∈ I, HasDerivAt γ (hamiltonian p (γ t)) t

def bicharacteristic {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : Phase d → ℝ)
    (I : Set ℝ) (γ : ℝ → Phase d) : Prop :=
  trajectory Ω p I γ ∧ ∀ t ∈ I, p (γ t) = 0

/-- A maximal ODE flow in the punctured cotangent bundle. The representation
property expresses uniqueness and maximality in phase space, before projection. -/
structure HamiltonFlow {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : Phase d → ℝ) where
  dom : Set (ℝ × Phase d)
  isOpen_dom : IsOpen dom
  map : ℝ × Phase d → Phase d
  map_cont : ContinuousOn map dom
  initial : ∀ z ∈ phaseSet Ω, (0, z) ∈ dom ∧ map (0, z) = z
  starts_in : ∀ y ∈ dom, y.2 ∈ phaseSet Ω
  orbit : ∀ z ∈ phaseSet Ω, trajectory Ω p {t | (t, z) ∈ dom} (fun t => map (t, z))
  represents : ∀ {I γ}, trajectory Ω p I γ → ∀ t ∈ I, ∀ u ∈ I,
    (u - t, γ t) ∈ dom ∧ map (u - t, γ t) = γ u

def HamiltonFlow.radial {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {q : Phase d → ℝ}
    (Q : HamiltonFlow Ω q) : Prop :=
  ∀ t z, (t, z) ∈ Q.dom → ∀ r > 0,
    (t, dilate r z) ∈ Q.dom ∧ Q.map (t, dilate r z) = dilate r (Q.map (t, z))

/-- A positive clock taking one full interval bijectively onto the new interval. -/
def changesTime {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : Phase d → ℝ)
    (c : Phase d → ℝ) (I : Set ℝ) (γ : ℝ → Phase d) (t₀ : ℝ) : Prop :=
  ∃ (τ : ℝ → ℝ) (η : ℝ → Phase d), τ t₀ = 0 ∧ StrictMonoOn τ I ∧
    (∀ t ∈ I, 0 < c (γ t) ∧ HasDerivAt τ (c (γ t)) t) ∧
    bicharacteristic Ω p (τ '' I) η ∧ ∀ t ∈ I, η (τ t) = γ t

/-- The domain, projection, and positive radial weight of the local flow. -/
structure LocalFlow (X : Type*) [TopologicalSpace X] where
  dom : Set (ℝ × X)
  isOpen_dom : IsOpen dom
  map : ℝ × X → X
  weight : ℝ × X → ℝ
  map_cont : ContinuousOn map dom
  weight_cont : ContinuousOn weight dom
  weight_pos : ∀ z ∈ dom, 0 < weight z
  zero_mem : ∀ x, (0, x) ∈ dom
  map_zero : ∀ x, map (0, x) = x
  inverse : ∀ t x, (t, x) ∈ dom → (-t, map (t, x)) ∈ dom ∧ map (-t, map (t, x)) = x

/-- The projected flow and its radial weight, with the underlying phase flow
specified on its natural domain. -/
structure CosphereFlow {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {q : Phase d → ℝ} (m : ℝ) (Q : HamiltonFlow Ω q) extends LocalFlow (Cosphere Ω) where
  dom_eq : ∀ t (x : Cosphere Ω), (t, x) ∈ dom ↔ (t, x.val) ∈ Q.dom
  map_eq : ∀ t (x : Cosphere Ω), (t, x) ∈ dom →
    (map (t, x)).val = normalize (Q.map (t, x.val))
  weight_eq : ∀ t (x : Cosphere Ω), (t, x) ∈ dom →
    weight (t, x) = radialWeight m (Q.map (t, x.val))

def slice {X : Type*} [TopologicalSpace X] (F : LocalFlow X) (t : ℝ) : Set X :=
  {x | (t, x) ∈ F.dom}

def runs {X : Type*} [TopologicalSpace X] (F : LocalFlow X) (K : Set X) (ε : ℝ) : Prop :=
  Ioo (-ε) ε ×ˢ K ⊆ F.dom

noncomputable def pull {X : Type*} [TopologicalSpace X] (F : LocalFlow X)
    (t : ℝ) (a : X → ℝ) (x : X) : ℝ :=
  open Classical in
  if x ∈ slice F t then F.weight (t, x) * a (F.map (t, x)) else 0

/-- The stated transport identity for nonnegative smooth tests on the cosphere.
The nonnegative integral is equivalent to the ordinary integral here:
the measure is finite on compact sets and the tests have compact support. -/
def testInvariance {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (F : LocalFlow (Cosphere Ω)) (μ : Measure (Cosphere Ω)) : Prop :=
  ∀ (K : Set (Cosphere Ω)), IsCompact K → ∀ ε > 0, runs F K ε →
    ∀ t ∈ Ioo (-ε) ε, ∀ a : Phase d → ℝ, ContDiff ℝ ∞ a →
      (∀ x : Cosphere Ω, 0 ≤ a x.val) →
      Function.support (fun x : Cosphere Ω => a x.val) ⊆ K →
      (∫⁻ x, ENNReal.ofReal (pull F t (fun y => a y.val) x) ∂μ) =
        ∫⁻ x, ENNReal.ofReal (a x.val) ∂μ

def zeroExtension {X : Type*} [TopologicalSpace X] (F : LocalFlow X) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ ε > 0, runs F K ε ∧
    ∀ t ∈ Ioo (-ε) ε, ∃ L : Set X, IsCompact L ∧ L ⊆ slice F t ∧
      ∀ a : X → ℝ, Continuous a → Function.support a ⊆ K →
        Continuous (pull F t a) ∧ Function.support (pull F t a) ⊆ L

def propagates {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (p : Phase d → ℝ)
    (S : Set (Cosphere Ω)) : Prop :=
  ∀ I γ, bicharacteristic Ω p I γ → ∀ t₀ ∈ I, normalize (γ t₀) ∈ Subtype.val '' S →
    ∀ t ∈ I, normalize (γ t) ∈ Subtype.val '' S

/-- The projection of the entire maximal trajectory from a phase point. -/
def projectedOrbit {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {p : Phase d → ℝ}
    (P : HamiltonFlow Ω p) (z : Phase d) : Set (Phase d) :=
  (fun t => normalize (P.map (t, z))) '' {t | (t, z) ∈ P.dom}

/-- The union of full projected bicharacteristics through the points of `S`.
Only characteristic starting points are included in the family. -/
def projectedUnion {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {p : Phase d → ℝ}
    (P : HamiltonFlow Ω p) (S : Set (Cosphere Ω)) : Set (Cosphere Ω) :=
  {y | ∃ x ∈ S, p x.val = 0 ∧
    ∃ t, (t, x.val) ∈ P.dom ∧ normalize (P.map (t, x.val)) = y.val}

/-- The zero extension, Hamiltonian product rule, positive reparametrizations,
and propagation and coverage by both families of projected bicharacteristics. -/
theorem main :
    ∀ {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsOpen Ω →
    ∀ (m : ℝ) (p : Phase d → ℝ), DifferentiableOn ℝ p (phaseSet Ω) →
    ∀ (P : HamiltonFlow Ω p) (Q : HamiltonFlow Ω (reduced m p)), Q.radial →
    ∀ (F : CosphereFlow m Q) (μ : Measure (Cosphere Ω)),
    [IsFiniteMeasureOnCompacts μ] → (∀ x ∈ μ.support, p x.val = 0) →
    testInvariance F.toLocalFlow μ →
    zeroExtension F.toLocalFlow ∧
    (∀ z ∈ phaseSet Ω, hamiltonian (reduced m p) z =
      radialWeight m z • hamiltonian p z + p z • hamiltonian (radialWeight m) z) ∧
    (∀ I γ, bicharacteristic Ω p I γ → ∀ t₀ ∈ I,
      changesTime Ω (reduced m p) (fun z => (radialWeight m z)⁻¹) I γ t₀) ∧
    (∀ I γ, bicharacteristic Ω (reduced m p) I γ → ∀ t₀ ∈ I,
      changesTime Ω p (radialWeight m) I γ t₀) ∧
    (∀ z ∈ phaseSet Ω, p z = 0 → projectedOrbit P z = projectedOrbit Q z) ∧
    (∀ t (x : Cosphere Ω), (t, x) ∈ F.dom →
      (F.map (t, x) ∈ μ.support ↔ x ∈ μ.support)) ∧
    propagates (reduced m p) μ.support ∧ propagates p μ.support ∧
    μ.support = projectedUnion Q μ.support ∧ μ.support = projectedUnion P μ.support := by sorry

end OMA.S_mo_307342
