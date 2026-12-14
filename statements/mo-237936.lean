import Mathlib

namespace OMA.S_mo_237936

open Bundle Set
open scoped Manifold ContDiff

section

variable {EV EX EF : Type*}
  [NormedAddCommGroup EV] [NormedSpace ℝ EV]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {V X : Type*} [TopologicalSpace V] [TopologicalSpace X]
  [ChartedSpace EV V] [ChartedSpace EX X]

/-- Local smooth product trivializations for a smooth projection onto the base. -/
def HasSmoothTrivializations (p : X → V)
    (F : Type*) [TopologicalSpace F] [ChartedSpace EF F] : Prop :=
  ∀ v : V, ∃ (U : Set V) (e : OpenPartialHomeomorph X (V × F)),
    IsOpen U ∧ v ∈ U ∧
    e.source = p ⁻¹' U ∧ e.target = U ×ˢ (univ : Set F) ∧
    (∀ x ∈ e.source, (e x).1 = p x) ∧
    ContMDiffOn 𝓘(ℝ, EX) (𝓘(ℝ, EV).prod 𝓘(ℝ, EF)) ∞ e e.source ∧
    ContMDiffOn (𝓘(ℝ, EV).prod 𝓘(ℝ, EF)) 𝓘(ℝ, EX) ∞ e.symm e.target

variable (p : ContMDiffMap 𝓘(ℝ, EX) 𝓘(ℝ, EV) X V ∞)

/-- The additive group in a pulled-back tangent fiber is the original one. -/
noncomputable instance pullbackTangentAddCommGroup (f : X → V) (x : X) :
    AddCommGroup ((f *ᵖ (TangentSpace 𝓘(ℝ, EV) : V → Type _)) x) :=
  inferInstanceAs (AddCommGroup (TangentSpace 𝓘(ℝ, EV) (f x)))

/-- The ambient hom bundle over X, with fiber Hom(T_{p(x)}V, T_x X). -/
abbrev JetAmbient :=
  Bundle.TotalSpace (EV →L[ℝ] EX)
    (fun x : X ↦ ((p : X → V) *ᵖ (TangentSpace 𝓘(ℝ, EV) : V → Type _)) x
      →L[ℝ] TangentSpace 𝓘(ℝ, EX) x)

/-- A first jet of a local section is a point of X and a right inverse to dp there. -/
abbrev FirstJet :=
  { z : JetAmbient p //
    (mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, EV) (p : X → V) z.proj).comp z.snd =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EV) (p z.proj)) }

/-- The projection from first jets to their zero jets. -/
def zeroJet (z : FirstJet p) : X := z.val.proj

/-- The value and differential of a map at a point, in the ambient hom bundle. -/
noncomputable def jetOf (h : V → X) (v : V) : JetAmbient p :=
  ⟨h v, mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EX) h v⟩

/--
Shen, Smoothing a continuous section in 1-jet bundle.
https://mathoverflow.net/questions/237936

A continuous first-jet section in an open relation, over a section h that is smooth
off the closed set K₀, admits an arbitrarily small homotopy to a first-jet section
smooth off K₀. Every stage covers h, stays in the relation, and fixes K₀. The
hypotheses retain the C¹ regularity near K₀ and agreement with the jet of h on K₀
from the opening paragraph.

The smooth fiber bundle uses finite-dimensional, Hausdorff, second-countable real
manifolds. Shen asks about the second paragraph of the proof of Theorem 4.2,
whose setup in Spring, chapter IV, section 1 specifies dim V = n ≥ 1.
The boundaryless convention comes from Spring, chapter I, section 2,
which adopts it throughout. The local smooth product trivializations encode the
question's smooth fiber bundle. The bundle of right inverses to dp is the first-jet
bundle of local sections by the chain rule and the local product description.
It carries the subspace topology from the ambient hom bundle. Smoothness of a
jet map is measured in that ambient bundle, since in product coordinates the
right-inverse condition fixes the base component of the derivative to the identity.

The quoted small homotopy is measured by an arbitrary open neighborhood N of the
image of φ within the relation, the fine C⁰ convention from the paragraph of
Spring's proof cited by Shen. The requirement to fix K₀ comes from Shen's
observation that φ cannot be deformed over K₀. The continuous product map on
the unit interval times V gives the homotopy of sections.

Not stated here: the preceding smoothing of h, which Shen takes as given, or
the additional endpoint agreement with j¹h near K₀ in Spring's full proof,
which is outside the step quoted in the question.

Controls: in the product projection (x, y) ↦ x, the right-inverse equation
reduces to derivatives of the form v ↦ (v, A v). For the real product bundle
with h(x) = (x, x |x|) and K₀ = {0}, interpolated from A(x) = |x - 1| - 1 to
√((x - 1)² + δ(x)²) - 1 with δ(x) = x² / (8 (1 + x²)). On 121 points of
[-3, 3] and five equally spaced times, checked projection on three tangent
vectors, agreement at zero, and displacement below 1/8 (maximum 1/16).
Also checked directly the constant homotopy for K₀ = V and the vacuous
relative conditions for K₀ empty.
-/
theorem main :
    ∀ [FiniteDimensional ℝ EV] [FiniteDimensional ℝ EX] [FiniteDimensional ℝ EF]
    (hVdim : 1 ≤ Module.finrank ℝ EV)
    [T2Space V] [SecondCountableTopology V] [IsManifold 𝓘(ℝ, EV) ∞ V]
    [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ, EX) ∞ X]
    (F : Type*) [TopologicalSpace F] [ChartedSpace EF F]
    [T2Space F] [SecondCountableTopology F] [IsManifold 𝓘(ℝ, EF) ∞ F]
    (p : ContMDiffMap 𝓘(ℝ, EX) 𝓘(ℝ, EV) X V ∞)
    (hp : HasSmoothTrivializations (EV := EV) (EX := EX) (EF := EF) (p : X → V) F)
    (R : Set (FirstJet p)) (hR : IsOpen R)
    (h : V → X) (hh : Continuous h) (hsection : ∀ v, p (h v) = v)
    (φ : V → FirstJet p) (hφ : Continuous φ)
    (hcover : ∀ v, zeroJet p (φ v) = h v) (hφR : range φ ⊆ R)
    (K₀ : Set V) (hK₀ : IsClosed K₀)
    (hnear : ∃ U : Set V, IsOpen U ∧ K₀ ⊆ U ∧ ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EX) 1 h U)
    (hjet : ∀ v ∈ K₀, (φ v).val = jetOf p h v)
    (hsmooth : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EX) ∞ h K₀ᶜ),
    ∀ N : Set (FirstJet p), IsOpen N → range φ ⊆ N → N ⊆ R →
      ∃ H : unitInterval × V → FirstJet p,
        Continuous H ∧
        (∀ v, H (0, v) = φ v) ∧
        (∀ t v, zeroJet p (H (t, v)) = h v) ∧
        (∀ t v, v ∈ K₀ → H (t, v) = φ v) ∧
        range H ⊆ N ∧
        ContMDiffOn 𝓘(ℝ, EV) (𝓘(ℝ, EX).prod 𝓘(ℝ, EV →L[ℝ] EX)) ∞
          (fun v ↦ (H (1, v)).val) K₀ᶜ := by
  sorry

end

end OMA.S_mo_237936
