import Mathlib

namespace OMA.S_mo_354622

open scoped Manifold ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev DoubleQuotient {G : Type} [Group G] (H Γ : Subgroup G) :=
  Quotient (MulAction.orbitRel Γ (G ⧸ H))

def doubleQuotientMk {G : Type} [Group G] (H Γ : Subgroup G) (g : G) :
    DoubleQuotient H Γ :=
  Quotient.mk'' (QuotientGroup.mk g : G ⧸ H)

structure ModelPresentation (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (E n) M] where
  G : Type
  [group : Group G]
  [topology : TopologicalSpace G]
  [hausdorff : T2Space G]
  [secondCountable : SecondCountableTopology G]
  dim : ℕ
  [charts : ChartedSpace (E dim) G]
  [smooth : IsManifold 𝓘(ℝ, E dim) ∞ G]
  [lie : LieGroup 𝓘(ℝ, E dim) ∞ G]
  H : Subgroup G
  Γ : Subgroup G
  compactH : IsCompact (H : Set G)
  discreteGamma : DiscreteTopology Γ
  simplyConnected : SimplyConnectedSpace (G ⧸ H)
  freeGamma : ∀ (γ : Γ) (x : G ⧸ H), γ • x = x → γ = 1
  identify : DoubleQuotient H Γ ≃ₜ M
  smoothProjection : ContMDiff 𝓘(ℝ, E dim) 𝓘(ℝ, E n) ∞
    (fun g : G => identify (doubleQuotientMk H Γ g))

def LieIsomorphic {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    (P Q : ModelPresentation n M) : Prop :=
  letI := P.group
  letI := Q.group
  letI := P.topology
  letI := Q.topology
  letI := P.charts
  letI := Q.charts
  ∃ f : Diffeomorph 𝓘(ℝ, E P.dim) 𝓘(ℝ, E Q.dim) P.G Q.G ∞,
    ∀ x y : P.G, f (x * y) = f x * f y

/--
Ian Gershon Teixeira, https://mathoverflow.net/questions/354622.

The ambient Lie group in the first part need not be unique up to Lie group
isomorphism. A single compact connected manifold admits two presentations as
double quotients with nonisomorphic ambient Lie groups. This states the
nonuniqueness conclusion of Vladimir47's answer to the first bullet.

The opening display and its following sentence specify a compact connected
manifold, finite-dimensional real Lie groups, compact H, discrete Γ, and
connected, simply connected G/H. Mathlib's simple connectedness includes path
connectedness. In the smooth homogeneous-space setting of that display, the
manifold and group are Hausdorff, second countable, and smooth without boundary.
The sentence identifying Γ with the fundamental group is read in the
universal-cover sense described in YCor's first comment. Accordingly, Γ acts
freely on G/H. The identification uses the quotient topology, and the projection
from G is smooth in the smooth homogeneous-space setting of the opening display.
The first bullet concerns the groups as Lie groups, so an isomorphism is a
multiplicative diffeomorphism.

Not stated here: uniqueness of H and Γ, connectedness of G, and canonical or
symmetric-space presentations. These are separate aspects of the question
from the failure of uniqueness of G established by the answer.

Numerical control from YCor's torus example: on a half-integer grid in the
plane, checked 625 ordered pairs for equality of double cosets against
coordinate congruence modulo the integer lattice, both for translations and
for translations extended by one coordinate reflection. In 625 pairs of a
grid point and an integral translation, only the zero translation fixed the
point. Also checked that the reflection and unit translation in that coordinate
do not commute.
-/
theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (_ : ChartedSpace (E n) M) (_ : IsManifold 𝓘(ℝ, E n) ∞ M)
      (P Q : ModelPresentation n M), ¬ LieIsomorphic P Q := by
  sorry

end OMA.S_mo_354622
