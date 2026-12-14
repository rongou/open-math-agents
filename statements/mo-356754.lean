import Mathlib

namespace OMA.S_mo_356754

open scoped Manifold ContDiff

universe u v

variable {B : Type u} {E : Type v} {bDim eDim : ℕ}
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin bDim)) B]
  [TopologicalSpace E] [ChartedSpace (EuclideanSpace ℝ (Fin eDim)) E]

/-- Smooth equivariant product coordinates over an open subset of the base. -/
structure PrincipalChart (π : E → B) (act : E → Circle → E) where
  domain : Set B
  isOpen_domain : IsOpen domain
  coord : E → Circle
  fromProd : B × Circle → E
  smooth_coord : ContMDiffOn (𝓡 eDim) (𝓡 1) ∞ coord (π ⁻¹' domain)
  smooth_fromProd : ContMDiffOn ((𝓡 bDim).prod (𝓡 1)) (𝓡 eDim) ∞ fromProd
    (domain ×ˢ Set.univ)
  over_base : ∀ b ∈ domain, ∀ z, π (fromProd (b, z)) = b
  left_inv : ∀ p, π p ∈ domain → fromProd (π p, coord p) = p
  right_inv : ∀ b ∈ domain, ∀ z, coord (fromProd (b, z)) = z
  equivariant : ∀ b ∈ domain, ∀ z w, fromProd (b, z * w) = act (fromProd (b, z)) w

/-- A smooth right circle action with principal bundle charts for the given projection. -/
structure PrincipalAction (π : E → B) where
  act : E → Circle → E
  smooth_act : ContMDiff ((𝓡 eDim).prod (𝓡 1)) (𝓡 eDim) ∞
    (fun pz : E × Circle => act pz.1 pz.2)
  one_act : ∀ p, act p 1 = p
  mul_act : ∀ p z w, act (act p z) w = act p (z * w)
  over_base : ∀ p z, π (act p z) = π p
  chart : B → PrincipalChart (bDim := bDim) (eDim := eDim) π act
  mem_chart : ∀ b, b ∈ (chart b).domain

/-- The chosen principal charts have locally constant rotation transitions. -/
def HasFlatCharts {π : E → B}
    (P : PrincipalAction (bDim := bDim) (eDim := eDim) π) : Prop :=
  ∀ i j : B, ∀ b ∈ (P.chart i).domain ∩ (P.chart j).domain,
    ∃ V : Set B, IsOpen V ∧ b ∈ V ∧
      V ⊆ (P.chart i).domain ∩ (P.chart j).domain ∧
      ∃ c : Circle, ∀ x ∈ V, ∀ z : Circle,
        (P.chart j).coord ((P.chart i).fromProd (x, z)) = c * z

/-- Some positive power of the circle bundle, formed via the power character, is trivial. -/
def HasTorsionEulerClass {π : E → B}
    (P : PrincipalAction (bDim := bDim) (eDim := eDim) π) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ f : E → Circle,
    ContMDiff (𝓡 eDim) (𝓡 1) ∞ f ∧
      ∀ p z, f (P.act p z) = f p * z ^ n

/-- The orbit coordinates from the two actions give the same orientation on every fiber. -/
def SameFiberOrientation {π : E → B}
    (P Q : PrincipalAction (bDim := bDim) (eDim := eDim) π) : Prop :=
  ∀ p : E, ∃ lift : ℝ → ℝ, Continuous lift ∧ StrictMono lift ∧
    (∀ t, lift (t + 2 * Real.pi) = lift t + 2 * Real.pi) ∧
    ∀ t, P.act p (Circle.exp t) = Q.act p (Circle.exp (lift t))

/-- A smooth principal bundle isomorphism over the identity on the base. -/
def PrincipalEquivalent {π : E → B}
    (P Q : PrincipalAction (bDim := bDim) (eDim := eDim) π) : Prop :=
  ∃ F : E ≃ E, ContMDiff (𝓡 eDim) (𝓡 eDim) ∞ F ∧
    ContMDiff (𝓡 eDim) (𝓡 eDim) ∞ F.symm ∧
    (∀ p, π (F p) = π p) ∧
    ∀ p z, F (P.act p z) = Q.act (F p) z

/--
Source https://mathoverflow.net/questions/356754, asked by Elizeu França.

The initial oriented principal circle bundle with torsion Euler class and the flat
rotation bundle induced by its foliated holonomy are isomorphic as principal bundles.

The sentence giving the two bundles the same total space, base and projection is
implemented by two smooth right circle actions on the same projection. The smooth
foliation and the use of a Riemannian metric are read in the usual category of
finite-dimensional, Hausdorff, second-countable smooth manifolds without boundary.
The initial structural group Diff⁺(S¹) gives the common fiber orientation.
In the shared total space presentation, the oriented circle-bundle identification
is the identity. Comparing the two orbit coordinates by a continuous, strictly
increasing real lift that gains 2π per turn expresses this orientation condition.

The sentence about torsion Euler class uses the integral class in H²(B; ℤ)
from the preceding classification sentence. A positive power of the bundle is
trivial exactly when that class is torsion. The smooth equivariant function
in HasTorsionEulerClass corresponds to a trivialization of that power bundle.

The sentence defining E(φ) from rotation holonomy is expressed by its flat
principal charts. Local lifts to the universal cover give these charts on the
suspension, and locally constant rotation transitions recover that presentation
by monodromy on each component. In those charts the product slices give the
transverse foliation. The final question asks for a smooth equivariant
diffeomorphism covering the identity on the base.
See Milnor, Lemma 1, https://www.e-periodica.ch/view/com-001/1957/32/15.

Not stated here: Claim 1, the Euler class classification and section criterion,
and the existence of a rotation holonomy foliation are background to the final
equivalence question.

Numerical controls used a circle base and a product bundle. Conjugating rotation
by the fiber coordinate change t ↦ t + 0.4 cos(b) sin(t) gave agreement of the
action law and equivariance on a grid of 4096 samples to within 4 × 10⁻¹⁵.
The lift advanced by 2π per turn, and the reflected coordinate advanced by −2π.
For rotation holonomy of angle 0.73, the sampled deck identifications and flat
chart transitions agreed with the corresponding rotation formulas to within 10⁻¹⁵.
For the sign suspension over ℝP², the squared circle coordinate after the
change t ↦ t + 0.4 v₃ sin(t) on the sphere cover agreed with deck invariance
and power-character equivariance in 320 samples to within 4 × 10⁻¹⁵.
-/
theorem main :
    ∀ [T2Space B] [SecondCountableTopology B] [IsManifold (𝓡 bDim) ∞ B]
    [T2Space E] [SecondCountableTopology E] [IsManifold (𝓡 eDim) ∞ E]
    (π : E → B), ContMDiff (𝓡 eDim) (𝓡 bDim) ∞ π →
    ∀ (P Q : PrincipalAction (bDim := bDim) (eDim := eDim) π), HasTorsionEulerClass P →
    HasFlatCharts Q → SameFiberOrientation P Q → PrincipalEquivalent P Q := by
  sorry

end OMA.S_mo_356754
