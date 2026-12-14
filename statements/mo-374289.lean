import Mathlib
open Set Topology Filter Metric
noncomputable section
namespace OMA.S_mo_374289
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-!
MathOverflow 374289, https://mathoverflow.net/questions/374289 (no replies).

The earliest explicit C¹ formulation located here is Lanzani and Stein,
Cauchy-type integrals in several complex variables, Definitions 2 and 4,
published online 9 June 2013 (doi:10.1007/s13373-013-0038-y, arXiv:1311.5175).
Their arXiv:1201.4148v1 already mentions the term in 2012. Their companion
paper arXiv:1311.5167, Section 3.1, Definition 1 also gives the geometric
formulation in terms of distance to the complex tangent hyperplane.
For the older smooth notion see Lempert, Intrinsic distances and holomorphic
retracts (1984), discussed by Kosinski and Warszawski, arXiv:1204.4434.
The historical distinction is bibliographic, not a Lean proposition.

We use finite-dimensional complex normed spaces. In particular one may
take EuclideanSpace ℂ (Fin n). The real derivative extended complex linearly
in the sense dρ(h) - i dρ(ih) is twice the contraction with ∂ρ. The local
conditions below impose regularity only on a neighborhood of the boundary.

We use the holomorphic convexity characterization of pseudoconvexity for
domains in complex Euclidean space. Hull is the usual holomorphic hull,
testing every real upper bound on the compact set. We also give the
continuity principle directly for all closed analytic discs. For a bounded open
plane section, simple connectivity of a nonempty connected section is
equivalently connectedness of its plane complement. Thus both connectedness
conditions are stated directly in the affine parameter. Empty sections
satisfy both conditions. We derive boundedness for proper domains directly
from the estimate and also cover the whole space. The dimension-one exception is the round annulus.
-/

def Defining (D : Set E) (r : E → ℝ) : Prop :=
  ∀ w ∈ frontier D, ContDiffAt ℝ 1 r w ∧ fderiv ℝ r w ≠ 0 ∧
    (∀ᶠ x in 𝓝 w, (x ∈ D ↔ r x < 0) ∧ (x ∈ frontier D ↔ r x = 0))

/-- Twice the Wirtinger differential, evaluated on a vector. -/
def L (r : E → ℝ) (w : E) : E →L[ℂ] ℂ :=
  StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r w)

def Strong (D : Set E) : Prop :=
  (∃ r, Defining D r) ∧ ∀ r, Defining D r → ∃ C : ℝ, 0 < C ∧
    ∀ w ∈ frontier D, ∀ z ∈ closure D, C * ‖w - z‖ ^ 2 ≤ ‖L r w (w - z)‖ / 2

def Hull (D K : Set E) : Set E :=
  {z ∈ D | ∀ f : E → ℂ, DifferentiableOn ℂ f D →
    ∀ b : ℝ, (∀ x ∈ K, ‖f x‖ ≤ b) → ‖f z‖ ≤ b}

def line (p v : E) (t : ℂ) := p + t • v


theorem main :
    (∀ (n : ℕ) (r : EuclideanSpace ℂ (Fin n) → ℝ) (w z : EuclideanSpace ℂ (Fin n)),
      L r w (w - z) / 2 =
        ∑ i : Fin n, (let e := EuclideanSpace.single i (1:ℂ); ((fderiv ℝ r w e : ℂ) - Complex.I *
                         (fderiv ℝ r w (Complex.I • e) : ℂ)) / 2) * (w i - z i)) ∧
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
        (D : Set X), IsOpen D → IsConnected D → Strong D →
      (∀ K ⊆ D, IsCompact K → IsCompact (Hull D K)) ∧
      (∀ K ⊆ D, IsCompact K → ∃ B ⊆ D, IsCompact B ∧
        ∀ g : ℂ → X, DiffContOnCl ℂ g (ball 0 1) →
          MapsTo g (closedBall 0 1) D → MapsTo g (sphere 0 1) K →
          MapsTo g (closedBall 0 1) B) ∧
      ∀ p v : X, v ≠ 0 → IsPreconnected (line p v ⁻¹' D) ∧
        (1 < Module.finrank ℂ X → IsPreconnected (line p v ⁻¹' D)ᶜ)) ∧
    (let A := {z : ℂ | ‖z‖ ∈ Ioo (1:ℝ) 2}
     IsOpen A ∧ IsConnected A ∧ Bornology.IsBounded A ∧ Strong A ∧
       ¬ IsPreconnected (line (0:ℂ) 1 ⁻¹' A)ᶜ) := by
  sorry

end OMA.S_mo_374289
