import Mathlib

/-!
# Finite covers of hyperbolic 3-manifolds with totally geodesic boundary

Source: https://mathoverflow.net/questions/76989
Asker: strygwyr

Does every connected hyperbolic 3-manifold with nonempty totally geodesic
boundary have a connected finite-sheeted cover with at least two boundary components?

The covering question places no compactness or finite-volume restriction on the
base. The request for a connected cover requires a connected base, and doubling
along the boundary in the question means there is a boundary to double along.
The hyperbolic structure
is understood to be complete, as in Ian Agol's comment about volume and peripheral
separability. The question imposes no orientability condition.

We use the universal-cover description of this geometry. The base is a quotient
of a relatively closed convex region in the open Klein ball by a free, properly
discontinuous group of hyperbolic isometries. At each boundary point the region
locally agrees with a closed half-space bounded by a geodesic plane. Geodesic
planes in the Klein ball are sections by affine planes. The quotient boundary is
the image of the region's frontier inside the ball. The cover carries the lifted
manifold structure, so its boundary is the preimage of that quotient boundary.
A finite cover is surjective with finite fibers, and its boundary has at least two
components if two points lie in distinct connected components of the preimage.

Not stated here: the motivating rank question about the double, since the title
and final sentence ask specifically about a finite cover with multiple boundary components.

Ian Agol discusses peripheral separability for the compact case and limits the
techniques cited in the thread to finite volume.
https://mathoverflow.net/questions/76989#comment-196715

Controls: checked preservation of the Lorentz form and its projective scaling
identity under the boost with coefficients 5/4 and 3/4 on 33 rational points
in the closed unit ball. For the identity cover of a Klein half-ball and a slab
with faces at first coordinate ±1/2, checked on rational points that midpoints
stay on the boundary exactly when both endpoints belong to the same face. Each
face is convex, and in the slab the first coordinate separates the two faces.
For the unrestricted scope, checked the quotient of a hyperbolic half-space by
the action of a closed hyperbolic surface group that preserves the bounding
plane and the inward normal coordinate. In normal coordinates the quotient is
the product of that surface and the closed ray, with boundary at zero. The
deformation retraction onto the boundary lifts to every cover, so a connected
cover has connected boundary.
-/

namespace OMA.S_mo_76989

open Set Topology

abbrev Spatial := Fin 3 → ℝ

abbrev LorentzSpace := ℝ × Spatial

def lorentzForm (v : LorentzSpace) : ℝ :=
  v.1 ^ 2 - ∑ i : Fin 3, v.2 i ^ 2

def kleinBall : Set Spatial :=
  {x | 0 < lorentzForm (1, x)}

noncomputable def projectivize (v : LorentzSpace) : Spatial :=
  fun i => v.2 i / v.1

def IsGeodesicRegion (D : Set Spatial) : Prop :=
  D ⊆ kleinBall ∧
    IsClosed (Subtype.val ⁻¹' D : Set kleinBall) ∧
    Convex ℝ D ∧
    (interior D).Nonempty ∧
    ∀ x ∈ D ∩ frontier D,
      ∃ (ℓ : Spatial →ₗ[ℝ] ℝ), ℓ ≠ 0 ∧
        ∃ U : Set Spatial, IsOpen U ∧ x ∈ U ∧
          U ∩ D = U ∩ {y | ℓ y ≤ ℓ x}

def IsHyperbolicAction (D : Set Spatial) (Γ : Type) [Group Γ] [MulAction Γ D] : Prop :=
  ∃ ρ : Γ →* (LorentzSpace ≃ₗ[ℝ] LorentzSpace),
    (∀ g v, lorentzForm (ρ g v) = lorentzForm v) ∧
    (∀ (g : Γ) (v : LorentzSpace), 0 < v.1 → 0 < lorentzForm v → 0 < (ρ g v).1) ∧
    ∀ (g : Γ) (x : D), (↑(g • x) : Spatial) = projectivize (ρ g (1, (x : Spatial)))

abbrev ManifoldQuotient (D : Set Spatial) (Γ : Type) [Group Γ] [MulAction Γ D] :=
  MulAction.orbitRel.Quotient Γ D

def quotientBoundary (D : Set Spatial) (Γ : Type) [Group Γ] [MulAction Γ D] :
    Set (ManifoldQuotient D Γ) :=
  (Quotient.mk (MulAction.orbitRel Γ D)) '' {x : D | (x : Spatial) ∈ frontier D}

theorem main :
    ∀ (D : Set Spatial) (Γ : Type) [Group Γ] [MulAction Γ D]
      [ContinuousConstSMul Γ D] [ProperlyDiscontinuousSMul Γ D] [IsCancelSMul Γ D],
    IsGeodesicRegion D → IsHyperbolicAction D Γ → (quotientBoundary D Γ).Nonempty →
    ∃ (X : Type) (t : TopologicalSpace X),
      letI := t
      ∃ p : X → ManifoldQuotient D Γ,
        ConnectedSpace X ∧ Function.Surjective p ∧ IsCoveringMap p ∧
          (∀ y, Finite (p ⁻¹' {y} : Set X)) ∧
          ∃ x ∈ p ⁻¹' quotientBoundary D Γ,
            ∃ y ∈ p ⁻¹' quotientBoundary D Γ,
              y ∉ connectedComponentIn (p ⁻¹' quotientBoundary D Γ) x := by
  sorry

end OMA.S_mo_76989
