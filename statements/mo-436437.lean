import Mathlib

/-!
# Gauge-natural lifts of principal connections

Bence Racskó, https://mathoverflow.net/questions/436437

Does a principal connection on P and a torsion-free connection on its base frame bundle
induce a unique principal connection on the order (r,s) gauge-natural prolongation?

The question calls the proposed construction a gauge-natural lift in its last sentence.
Here this means a regular operation commuting with local principal bundle isomorphisms,
for each base dimension, real Lie group and pair of orders. We use smooth finite-dimensional
manifolds without boundary and Hausdorff second-countable Lie groups, as in the smooth
principal fibre bundle setting of the opening sentence. Regularity means smooth dependence
on smooth finite-dimensional families. The isomorphisms fix the structure group.
In the question's order (r,s) gauge-natural prolongation we use r for the order of the jets
of local sections and s for the order of frame jets, with r ≤ s.

We use local coordinates and local sections of P. Changes of these are precisely local
diffeomorphisms f of the base and changes of trivialization (x,h) ↦ (f(x),g(x)h).
Naturality for all such changes, including restrictions to smaller open sets, is the
descent condition that identifies these local operations with operations on all principal
bundles. The symmetric coefficients represent the connection on LM by its covariant
derivative on TM. In the chosen local section the principal connection is represented
by the right-trivialized vertical component of a horizontal lift.

The local form of a principal connection on the prolongation assigns to each base
tangent vector the s-jet of a base vector field and the r-jet of a Lie algebra valued
function. Differentiating a curve of jets of principal automorphisms through the identity
jet gives precisely these two jets of its infinitesimal generator. Evaluation of the base
jet gives the given tangent vector. Equivariance of a principal horizontal lift lets one
specify it at the identity jet in each local trivialization. Changes of trivialization
push these generators forward and automatically transport their base tangent vector.

Controls. For orders (1,1) on the trivial additive real bundle over ℝ², use the flat
frame connection and vertical coefficient x dy. At three rational points, compare the
transformed coefficients under (x,y) ↦ (2x,3y + x²) and additive gauge xy with the
ordinary chain rule for the affine and principal connections. The transformed exterior
derivative has coefficient 1/6 and evaluates to 1 on the pushed forward coordinate basis,
as dx ∧ dy does on the original basis. This checks the nonzero curvature term that
distinguishes the first-order lifts in Proposition 5 of Kolář and Virsik.
https://www.dml.cz/bitstream/handle/10338.dmlcz/701583/WSGP_15-1995-1_12.pdf#page=16

Not stated here: The induced connection on the affine bundle of connections and the
comparison of its covariant derivative with curvature are the subsequent special case.
-/

namespace OMA.S_mo_436437

open scoped Manifold ContDiff
open TopologicalSpace Set

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

section

variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def extendByZero (U : Opens X) {Y : Type*} [Zero Y] (b : U → Y)
    (x : X) : Y := by
  classical
  exact if hx : x ∈ U then b ⟨x, hx⟩ else 0

def SmoothFamily {T Y : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : Opens T) (U : Opens X)
    (b : D → U → Y) : Prop :=
  ContDiffOn ℝ ∞
    (fun z : T × X => extendByZero D (fun t => extendByZero U (b t) z.2) z.1)
    ((D : Set T) ×ˢ (U : Set X))

structure LocalConnections (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens X) where
  christoffel : U → X →L[ℝ] X →L[ℝ] X
  vertical : U → X →L[ℝ] E
  smoothChristoffel : ContDiffOn ℝ ∞ (extendByZero U christoffel) U
  smoothVertical : ContDiffOn ℝ ∞ (extendByZero U vertical) U
  symmetric : ∀ x v w, christoffel x v w = christoffel x w v

structure LiftCoefficients (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r s : ℕ) (U : Opens X) where
  base : (k : Fin (s + 1)) → U → X →L[ℝ] (X [×k.val]→L[ℝ] X)
  gauge : (k : Fin (r + 1)) → U → X →L[ℝ] (X [×k.val]→L[ℝ] E)
  smoothBase : ∀ k, ContDiffOn ℝ ∞ (extendByZero U (base k)) U
  smoothGauge : ∀ k, ContDiffOn ℝ ∞ (extendByZero U (gauge k)) U
  realizes : ∀ (x : U) (v : X), ∃ (ξ : X → X) (a : X → E),
    ContDiffOn ℝ ∞ ξ U ∧ ContDiffOn ℝ ∞ a U ∧ ξ x = v ∧
      (∀ k, iteratedFDerivWithin ℝ k.val ξ U x = base k x v) ∧
      (∀ k, iteratedFDerivWithin ℝ k.val a U x = gauge k x v)

variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- The gauge component of the pushforward of a right-invariant vector field. -/
noncomputable def pushGauge (g : G) (dg : X →L[ℝ] E) (v : X) (a : E) : E :=
  let rightTranslated : E :=
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => h * g⁻¹) g) (dg v)
  let conjugated : E :=
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => g * h * g⁻¹) 1) a
  rightTranslated + conjugated

def RelatedInputs {U V : Opens X} (A : LocalConnections E U)
    (B : LocalConnections E V) (f : OpenPartialHomeomorph X X) (g : X → G)
    (hU : f.source ⊆ U) (hV : f.target ⊆ V) : Prop :=
  ∀ (x : X) (hx : x ∈ f.source) (v w : X),
    let y : V := ⟨f x, hV (f.map_source hx)⟩
    let xU : U := ⟨x, hU hx⟩
    let df := fderivWithin ℝ f f.source x
    B.christoffel y (df v) (df w) =
      df (A.christoffel xU v w) -
        iteratedFDerivWithin ℝ 2 f f.source x ![v, w] ∧
    B.vertical y (df v) =
      pushGauge (X := X) (E := E) (g x) (mfderivWithin 𝓘(ℝ, X) 𝓘(ℝ, E) g f.source x)
        v (A.vertical xU v)

def RelatedLifts {r s : ℕ} {U V : Opens X}
    (A : LiftCoefficients E r s U) (B : LiftCoefficients E r s V)
    (f : OpenPartialHomeomorph X X) (g : X → G)
    (hU : f.source ⊆ U) (hV : f.target ⊆ V) : Prop :=
  ∀ (x : X) (hx : x ∈ f.source) (v : X) (ξ : X → X) (a : X → E),
    ContDiffOn ℝ ∞ ξ f.source → ContDiffOn ℝ ∞ a f.source →
    (∀ k, iteratedFDerivWithin ℝ k.val ξ f.source x = A.base k ⟨x, hU hx⟩ v) →
    (∀ k, iteratedFDerivWithin ℝ k.val a f.source x = A.gauge k ⟨x, hU hx⟩ v) →
    let y : V := ⟨f x, hV (f.map_source hx)⟩
    let v' := fderivWithin ℝ f f.source x v
    let ξ' := fun z : X =>
      fderivWithin ℝ f f.source (f.symm z) (ξ (f.symm z))
    let a' := fun z : X =>
      let p := f.symm z
      pushGauge (X := X) (E := E) (g p) (mfderivWithin 𝓘(ℝ, X) 𝓘(ℝ, E) g f.source p) (ξ p) (a p)
    (∀ k, iteratedFDerivWithin ℝ k.val ξ' f.target y = B.base k y v') ∧
    (∀ k, iteratedFDerivWithin ℝ k.val a' f.target y = B.gauge k y v')

def IsGaugeNatural (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {r s : ℕ} (lift : ∀ U : Opens X, LocalConnections E U → LiftCoefficients E r s U) :
    Prop :=
  (∀ (U V : Opens X) (A : LocalConnections E U) (B : LocalConnections E V)
      (f : OpenPartialHomeomorph X X) (g : X → G)
      (hU : f.source ⊆ U) (hV : f.target ⊆ V),
    ContDiffOn ℝ ∞ f f.source → ContDiffOn ℝ ∞ f.symm f.target →
    ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ g f.source →
    RelatedInputs A B f g hU hV → RelatedLifts (lift U A) (lift V B) f g hU hV) ∧
  (∀ (p : ℕ) (D : Opens (Coordinates p)) (U : Opens X) (A : D → LocalConnections E U),
    SmoothFamily D U (fun t => (A t).christoffel) →
    SmoothFamily D U (fun t => (A t).vertical) →
      (∀ k, SmoothFamily D U (fun t => (lift U (A t)).base k)) ∧
      (∀ k, SmoothFamily D U (fun t => (lift U (A t)).gauge k)))

end

theorem main : ∀ (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G : Type*) [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (r s : ℕ), r ≤ s →
    ∃! lift : ∀ U : Opens (Coordinates n), LocalConnections E U → LiftCoefficients E r s U,
      IsGaugeNatural G lift := by
  sorry

end OMA.S_mo_436437
