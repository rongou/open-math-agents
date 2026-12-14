import Mathlib

/-!
# The equivariant basic Oka principle with approximation and jet interpolation

Source: Kutzschebauch, Lárusson and Schwarz, https://arxiv.org/abs/1912.07129,
Main Theorem and the conjecture following it in §1.
Credit: @gearashi

The source distinguishes the maximal compact subgroup K from its complexification G.
The homotopy is K-equivariant and its holomorphic endpoint is G-equivariant.
The fixed-point definition of G-Oka in §2 uses every closed subgroup of K.
We use convex approximation as the standard characterization of an Oka manifold.
An empty fixed-point locus imposes no condition for nonempty approximation sets.

We use the matrix realization of complex reductive groups: after a choice of
faithful representation and Hermitian inner product they are precisely the
adjoint-stable algebraic subgroups of GL. The compact real form in this model
is the intersection with the unitary group. Conjugacy of maximal compact
subgroups allows this choice of K. The Stein hypotheses use holomorphic
separation and holomorphic convexity on a second countable complex manifold.

For interpolation of order l, each target coordinate of the difference belongs
locally to the (l+1)-st power of the ideal of the subvariety. We write this out
as a finite sum of products of local holomorphic functions vanishing there.
The additional parametric strengthening mentioned by the authors is a separate
conjecture; the theorem here is the proposed extension of their Main Theorem.
-/

namespace OMA.S_arxiv_1912_07129

open Set
open scoped Manifold ContDiff

abbrev V (d : ℕ) := Fin d → ℂ
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

/-- The defining polynomials cut out the image inside the invertible matrices.
Regular functions on GL can have powers of the determinant as denominators,
which can be cleared on this open set. -/
def reductiveModel {d m : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (V d) G] (ρ : G →* Mat m) : Prop :=
  Topology.IsEmbedding ρ ∧
    (∀ i j, MDifferentiable 𝓘(ℂ, V d) 𝓘(ℂ) (fun g => ρ g i j)) ∧
    (∀ g : G, ∃ k : G, ρ k = (ρ g).conjTranspose) ∧
    ∃ eqs : Set (MvPolynomial (Fin m × Fin m) ℂ), ∀ A : Mat m,
      (∃ g : G, ρ g = A) ↔ IsUnit A ∧
        ∀ p ∈ eqs, MvPolynomial.eval (fun ij => A ij.1 ij.2) p = 0

def compactForm {m : ℕ} {G : Type*} [Group G] (ρ : G →* Mat m) (K : Subgroup G) : Prop :=
  ∀ g : G, g ∈ K ↔ (ρ g).conjTranspose * ρ g = 1

def holAction {d n : ℕ} {G X : Type*} [TopologicalSpace G] [TopologicalSpace X]
    [ChartedSpace (V d) G] [ChartedSpace (V n) X] [SMul G X] : Prop :=
  MDifferentiable ((𝓘(ℂ, V d)).prod 𝓘(ℂ, V n)) 𝓘(ℂ, V n)
    (fun p : G × X => p.1 • p.2)

def holHull {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (V n) X]
    (A : Set X) : Set X :=
  {x | ∀ f : X → ℂ, MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f →
    ∃ y ∈ A, ‖f x‖ ≤ ‖f y‖}

def stein {n : ℕ} (X : Type*) [TopologicalSpace X] [ChartedSpace (V n) X] : Prop :=
  (∀ A : Set X, IsCompact A → IsCompact (holHull (n := n) A)) ∧
    ∀ x y : X, x ≠ y → ∃ f : X → ℂ, MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f ∧ f x ≠ f y

def subvariety {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (V n) X]
    (Z : Set X) : Prop :=
  IsClosed Z ∧ ∀ z ∈ Z, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧
    ∃ (k : ℕ) (h : Fin k → X → ℂ),
      (∀ i, MDifferentiableOn 𝓘(ℂ, V n) 𝓘(ℂ) (h i) U) ∧
        ∀ x ∈ U, x ∈ Z ↔ ∀ i, h i x = 0

def fixedOka {m : ℕ} {G Y : Type*} [Group G] [MetricSpace Y]
    [ChartedSpace (V m) Y] [MulAction G Y] (L : Subgroup G) : Prop :=
  let fixed : Set Y := {y | ∀ g ∈ L, g • y = y}
  ∀ (d : ℕ) (A U : Set (V d)), A.Nonempty → IsCompact A → Convex ℝ A →
    IsOpen U → A ⊆ U → ∀ f : V d → Y,
    MDifferentiableOn 𝓘(ℂ, V d) 𝓘(ℂ, V m) f U → MapsTo f U fixed →
    ∀ ε : ℝ, 0 < ε → ∃ h : V d → Y, MDifferentiable 𝓘(ℂ, V d) 𝓘(ℂ, V m) h ∧
      range h ⊆ fixed ∧ ∀ z ∈ A, dist (h z) (f z) < ε

def nearHol {n m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (V n) X] [ChartedSpace (V m) Y] (f : X → Y) (Z : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ Z ⊆ U ∧ MDifferentiableOn 𝓘(ℂ, V n) 𝓘(ℂ, V m) f U

def jetsAgree {n m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (V n) X] [ChartedSpace (V m) Y] (f h : X → Y) (Z : Set X) (l : ℕ) : Prop :=
  ∀ z ∈ Z, f z = h z ∧ ∃ U : Set X, IsOpen U ∧ z ∈ U ∧
    let c := chartAt (V m) (f z)
    MapsTo f U c.source ∧ MapsTo h U c.source ∧
    ∀ i : Fin m, ∃ (k : ℕ) (b : Fin k → Fin (l + 1) → X → ℂ),
      (∀ a j, MDifferentiableOn 𝓘(ℂ, V n) 𝓘(ℂ) (b a j) U ∧
        ∀ x ∈ U ∩ Z, b a j x = 0) ∧
      ∀ x ∈ U, c (h x) i - c (f x) i = ∑ a, ∏ j, b a j x

theorem main : ∀ (d n m : ℕ) (G X Y : Type*)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (V d) G] [LieGroup 𝓘(ℂ, V d) ω G]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace (V n) X]
    [IsManifold 𝓘(ℂ, V n) ω X] [MetricSpace Y] [SecondCountableTopology Y]
    [ChartedSpace (V m) Y] [IsManifold 𝓘(ℂ, V m) ω Y] [MulAction G X] [MulAction G Y]
    (t : ℕ) (ρ : G →* Mat t) (K : Subgroup G),
    reductiveModel (d := d) ρ → compactForm ρ K → stein (n := n) X →
    holAction (G := G) (X := X) (d := d) (n := n) →
    holAction (G := G) (X := Y) (d := d) (n := m) →
    (∀ L : Subgroup G, L ≤ K → IsClosed (L : Set G) → fixedOka (Y := Y) (m := m) L) →
    ∀ (Z A : Set X) (l : ℕ) (f : X → Y) (ε : ℝ),
    subvariety (n := n) Z → (∀ g : G, ∀ x ∈ Z, g • x ∈ Z) → IsCompact A →
    holHull (n := n) A = A → (∀ g ∈ K, ∀ x ∈ A, g • x ∈ A) →
    Continuous f → (∀ g ∈ K, ∀ x : X, f (g • x) = g • f x) →
    nearHol (n := n) (m := m) f (A ∪ Z) → 0 < ε →
    ∃ H : unitInterval × X → Y, Continuous H ∧ (∀ x, H (0, x) = f x) ∧
      (∀ s : unitInterval, ∀ g ∈ K, ∀ x : X, H (s, g • x) = g • H (s, x)) ∧
      MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ, V m) (fun x => H (1, x)) ∧
      (∀ (g : G) (x : X), H (1, g • x) = g • H (1, x)) ∧
      ∀ s : unitInterval,
        nearHol (n := n) (m := m) (fun x => H (s, x)) (A ∪ Z) ∧
        jetsAgree (n := n) (m := m) f (fun x => H (s, x)) Z l ∧
        ∀ x ∈ A, dist (H (s, x)) (f x) < ε := by
  sorry

end OMA.S_arxiv_1912_07129
