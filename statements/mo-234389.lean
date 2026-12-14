import Mathlib

open scoped ContDiff Manifold Topology
open Filter

namespace OMA.S_mo_234389

noncomputable section

variable {S X : Type*} {E : Type*}
variable [TopologicalSpace S] [ChartedSpace ℂ S]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace X] [ChartedSpace E X]

/-- The tangent coordinate change from the chart at `a` to the chart at `b`. -/
def coordinateChange {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] (a b x : M) : V →L[ℝ] V :=
  fderiv ℝ (chartAt V b ∘ (chartAt V a).symm) (chartAt V a x)

def localSection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : S → S → F →L[ℝ] F) (a : S) (s : S → F) (z : ℂ) : F :=
  let x := (chartAt ℂ a).symm z
  L a x (s x)

def smoothSections {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : S → S → F →L[ℝ] F) : Submodule ℝ (S → F) where
  carrier := {s | ∀ a, ContDiffAt ℝ ∞ (localSection L a s) (chartAt ℂ a a)}
  zero_mem' := by
    intro a
    change ContDiffAt ℝ ∞ (localSection L a 0) (chartAt ℂ a a)
    rw [show localSection L a (0 : S → F) = (fun _ => 0) by
      funext z
      simp [localSection]]
    exact contDiffAt_const
  add_mem' := by
    intro s t hs ht a
    change ContDiffAt ℝ ∞ (localSection L a (s + t)) (chartAt ℂ a a)
    rw [show localSection L a (s + t) = (fun z => localSection L a s z + localSection L a t z) by
      funext z
      simp [localSection]]
    exact (hs a).add (ht a)
  smul_mem' := by
    intro r s hs a
    change ContDiffAt ℝ ∞ (localSection L a (r • s)) (chartAt ℂ a a)
    rw [show localSection L a (r • s) = (fun z => r • localSection L a s z) by
      funext z
      simp [localSection]]
    exact (hs a).const_smul r

/-- Smooth sections of the twist, in their image in the untwisted sections. -/
def twistedSections {k : ℕ} (p : Fin k → S)
    (L : S → S → ℂ →L[ℝ] ℂ) : Submodule ℝ (S → ℂ) where
  carrier := {s | s ∈ smoothSections L ∧ ∀ i,
    ∃ h : ℂ → ℂ, ContDiffAt ℝ ∞ h (chartAt ℂ (p i) (p i)) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ (p i) (p i)),
        localSection L (p i) s z = (z - chartAt ℂ (p i) (p i)) * h z}
  zero_mem' := by
    refine ⟨(smoothSections L).zero_mem, fun i => ⟨fun _ => 0, contDiffAt_const, ?_⟩⟩
    exact Filter.Eventually.of_forall fun z => by simp [localSection]
  add_mem' := by
    intro s t hs ht
    refine ⟨(smoothSections L).add_mem hs.1 ht.1, ?_⟩
    intro i
    obtain ⟨h, hh, he⟩ := hs.2 i
    obtain ⟨g, hg, ge⟩ := ht.2 i
    refine ⟨fun z => h z + g z, hh.add hg, ?_⟩
    filter_upwards [he, ge] with z hz gz
    simpa only [localSection, Pi.add_apply, map_add, mul_add] using congrArg₂ (· + ·) hz gz
  smul_mem' := by
    intro r s hs
    refine ⟨(smoothSections L).smul_mem r hs.1, ?_⟩
    intro i
    obtain ⟨h, hh, he⟩ := hs.2 i
    refine ⟨fun z => r • h z, hh.const_smul r, ?_⟩
    filter_upwards [he] with z hz
    simpa only [localSection, Pi.smul_apply, map_smul, mul_smul_comm] using
      congrArg (r • ·) hz

def tangentCoordinates (a x : S) : ℂ →L[ℝ] ℂ :=
  coordinateChange x a x

def pullbackCoordinates (u : S → X) (a x : S) : E →L[ℝ] E :=
  coordinateChange (u x) (u a) (u x)

/-- Transform the coefficient of a (0,1)-form by changing both charts. -/
def formCoordinates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : S → S → F →L[ℝ] F) (J : S → F →L[ℝ] F) (a x : S) : F →L[ℝ] F :=
  let w := coordinateChange a x x (1 : ℂ)
  (L a x).comp (w.re • ContinuousLinearMap.id ℝ F - w.im • J x)

def timesI : ℂ →L[ℝ] ℂ :=
  (Complex.reCLM.smulRight Complex.I) - (Complex.imCLM.smulRight (1 : ℂ))

def targetComplexCoordinates (J : X → E →L[ℝ] E) (b : X) (y : E) : E →L[ℝ] E :=
  let x := (chartAt E b).symm y
  (coordinateChange x b x).comp ((J x).comp (coordinateChange b x x))

def mapDerivative (u : S → X) (x : S) : ℂ →L[ℝ] E :=
  fderiv ℝ (chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

def domainDolbeault (s : S → ℂ) (x : S) : ℂ :=
  let d := fderiv ℝ (localSection tangentCoordinates x s) (chartAt ℂ x x)
  (2 : ℝ)⁻¹ • (d 1 + Complex.I * d Complex.I)

/-- The first variation of the map Cauchy–Riemann operator in target coordinates. -/
def mapDolbeault (u : S → X) (J : X → E →L[ℝ] E) (s : S → E) (x : S) : E :=
  let d := fderiv ℝ (localSection (pullbackCoordinates u) x s) (chartAt ℂ x x)
  let dJ := fderiv ℝ (targetComplexCoordinates J (u x)) (chartAt E (u x) (u x))
  (2 : ℝ)⁻¹ • (d 1 + J (u x) (d Complex.I) + dJ (s x) (mapDerivative u x Complex.I))

def IsAlmostComplex (J : X → E →L[ℝ] E) : Prop :=
  (∀ x v, J x (J x v) = -v) ∧
    ∀ x, ContDiffAt ℝ ∞ (targetComplexCoordinates J x) (chartAt E x x)

def IsPseudoHolomorphic (J : X → E →L[ℝ] E) (u : S → X) : Prop :=
  Continuous u ∧ ∀ x,
    ContDiffAt ℝ ∞ (chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ∧
      ∀ v, mapDerivative u x (Complex.I * v) = J (u x) (mapDerivative u x v)

def IsStableDomain {k : ℕ} (p : Fin k → S) : Prop :=
  ∀ v : twistedSections p tangentCoordinates,
    (∀ x, domainDolbeault v.val x = 0) → v = 0

section

variable {P₀ P₁ U₀ U₁ : Type*}
variable [AddCommGroup P₀] [Module ℝ P₀] [AddCommGroup P₁] [Module ℝ P₁]
variable [AddCommGroup U₀] [Module ℝ U₀] [AddCommGroup U₁] [Module ℝ U₁]

def HasDeformationExactSequence (d : P₀ →ₗ[ℝ] P₁) (D : U₀ →ₗ[ℝ] U₁)
    (a : P₀ →ₗ[ℝ] U₀) (b : P₁ →ₗ[ℝ] U₁) : Prop :=
  let total := D.comp (LinearMap.fst ℝ U₀ P₁) - b.comp (LinearMap.snd ℝ U₀ P₁)
  let cycles := LinearMap.ker total
  let boundaries := (LinearMap.range (a.prod d)).comap cycles.subtype
  let defCurve := P₁ ⧸ LinearMap.range d
  let defMap := cycles ⧸ boundaries
  let obsFixed := U₁ ⧸ LinearMap.range D
  let obsMap := U₁ ⧸ LinearMap.range total
  D.comp a = b.comp d ∧
    ∃ (includeFixed : LinearMap.ker D →ₗ[ℝ] defMap)
      (forgetMap : defMap →ₗ[ℝ] defCurve)
      (connect : defCurve →ₗ[ℝ] obsFixed)
      (quotientObstructions : obsFixed →ₗ[ℝ] obsMap),
      (∀ s : LinearMap.ker D, ∃ z : cycles,
        z.val = (s.val, 0) ∧ includeFixed s = boundaries.mkQ z) ∧
      (∀ z : cycles, forgetMap (boundaries.mkQ z) = (LinearMap.range d).mkQ z.val.2) ∧
      (∀ η : P₁, connect ((LinearMap.range d).mkQ η) = (LinearMap.range D).mkQ (b η)) ∧
      (∀ ξ : U₁, quotientObstructions ((LinearMap.range D).mkQ ξ) =
        (LinearMap.range total).mkQ ξ) ∧
      Function.Injective includeFixed ∧ Function.Exact includeFixed forgetMap ∧
      Function.Exact forgetMap connect ∧ Function.Exact connect quotientObstructions ∧
      Function.Surjective quotientObstructions

end

/--
For every pseudoholomorphic map from a stable smooth marked curve, the sequence
from the fixed-domain deformations through the full deformations, domain
deformations, fixed-domain obstructions, and full obstructions is exact,
including the two zero endpoints. This is Question 0 of
https://mathoverflow.net/questions/234389 by Mohammad Farajzadeh-Tehrani.

The moduli space in the opening sentence is the smooth-domain space
`𝓜_{g,k}(X,A,J)`. The domain is a compact connected Riemann surface, and the
marks are distinct. The target carries the smooth almost complex structure
`J` in that sentence. Quantifying over those maps covers every genus and
homology class, with genus and degree determined by the map and its domain.
The sentence assuming the marked curve is stable is expressed by the vanishing
of its holomorphic vector fields vanishing at the marks. These are the
infinitesimal automorphisms identified in Jason Starr's comment.

The formula identifying the domain deformations with
`H¹(TΣ(-p₁-…-pₖ))` is expressed via its Dolbeault resolution. The twist is
local divisibility by the holomorphic mark coordinate, as specified in Starr's
clarification about smooth sections of the twisted bundle. We use real vector
spaces, since the question's fixed-domain linearization is real-linear for a
general almost complex target. Smooth sections are specified in coordinates,
with (0,1)-forms represented by their value on the real coordinate vector.
The factor of one-half is the usual normalization of the anti-complex-linear
part of the differential. The two full-map spaces are the cohomologies of
the three-term complex in Starr's comment, with (0,1) as in the question.
The maps in the sequence are the induced inclusion, projection, connecting
map, and quotient.

As local numerical controls, central differences at four points gave errors
below `2 × 10⁻¹⁰` for `Dᵤ(du v) = du(∂̄v)` in the chart
`u(x,y) = (x,y+x²)` with the transported complex structure. The same controls
compared `∂̄(zh)` with `z ∂̄h` for a polynomial smooth germ `h` at a mark.

Not stated here: Questions 1 and 2 as separate descriptions, because their
operators and spaces are used to express Question 0, and Question 3, which
asks for references.
-/
theorem main :
    ∀ [T2Space S] [CompactSpace S] [ConnectedSpace S] [IsManifold 𝓘(ℂ, ℂ) ∞ S]
      [T2Space X] [SecondCountableTopology X] [FiniteDimensional ℝ E]
      [IsManifold 𝓘(ℝ, E) ∞ X]
      (k : ℕ) (p : Fin k → S) (J : X → E →L[ℝ] E) (u : S → X),
    Function.Injective p → IsStableDomain p → IsAlmostComplex J → IsPseudoHolomorphic J u →
    let P₀ := twistedSections p tangentCoordinates
    let P₁ := twistedSections p (formCoordinates tangentCoordinates (fun _ => timesI))
    let U₀ := smoothSections (pullbackCoordinates u)
    let U₁ := smoothSections (formCoordinates (pullbackCoordinates u) (J ∘ u))
    ∃ (d : P₀ →ₗ[ℝ] P₁) (D : U₀ →ₗ[ℝ] U₁)
      (a : P₀ →ₗ[ℝ] U₀) (b : P₁ →ₗ[ℝ] U₁),
      (∀ (v : P₀) x, (d v).val x = domainDolbeault v.val x) ∧
      (∀ (s : U₀) x, (D s).val x = mapDolbeault u J s.val x) ∧
      (∀ (v : P₀) x, (a v).val x = mapDerivative u x (v.val x)) ∧
      (∀ (η : P₁) x, (b η).val x = mapDerivative u x (η.val x)) ∧
      HasDeformationExactSequence (P₀ := ↥P₀) (P₁ := ↥P₁) (U₀ := ↥U₀) (U₁ := ↥U₁)
        d D a b := by
  sorry

end

end OMA.S_mo_234389
