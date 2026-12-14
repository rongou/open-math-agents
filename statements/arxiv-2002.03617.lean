import Mathlib

/-!
# Holomorphic reflexivity for compactly generated Stein groups

Source: O. Yu. Aristov, https://arxiv.org/abs/2002.03617, Conjecture 1.5.
Credit: @gearashi

We use two equivalent formulations proved in the same paper. The generalized
linearizer is trivial exactly when the exponential-type holomorphic functions
separate the identity from every other group element (Corollary 3.5 and the
matrix-coefficient characterization in its proof). Proposition 3.6 identifies
holomorphic reflexivity with the inclusion of the exponential-type algebra
into the algebra of holomorphic functions being its Arens–Michael envelope.

We express that envelope using density and its defining seminorm topology.
The topology on the exponential-type algebra is the locally convex inductive
limit of the weighted supremum spaces (§3), so a seminorm is continuous iff
it is bounded on each weighted unit ball. Compact supremum seminorms are
submultiplicative and continuous on every weighted step, and the compact-open
space of holomorphic functions is complete. Thus the additional seminorm
condition needed for this completion is precisely domination by a compact
supremum seminorm. Each holomorphic function attains its maximum modulus
on a nonempty compact set, allowing us to write the domination pointwise.
-/

namespace OMA.S_arxiv_2002_03617

open Set
open scoped Manifold ContDiff

abbrev V (n : ℕ) := Fin n → ℂ

variable {G : Type*} [TopologicalSpace G] [Group G]

/-- The locally bounded submultiplicative weights of §3. -/
structure Weight (G : Type*) [TopologicalSpace G] [Group G] where
  val : G → ℝ
  one_le : ∀ x, 1 ≤ val x
  mul_le : ∀ x y, val (x * y) ≤ val x * val y
  locBound : ∀ x : G, ∃ U : Set G, IsOpen U ∧ x ∈ U ∧ ∃ C : ℝ, ∀ y ∈ U, val y ≤ C

variable {n : ℕ} [ChartedSpace (V n) G]

def expType (f : G → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f ∧ ∃ w : Weight G, ∀ x, ‖f x‖ ≤ w.val x

/-- The exponential-type functions form an algebra: the sum of two bounding
weights bounds a sum, their product bounds a product, and a constant is
bounded by the constant weight equal to the maximum of one and its modulus. -/
def expAlgebra : Subalgebra ℂ (G → ℂ) :=
  Algebra.adjoin ℂ {f | expType (n := n) f}

def holHull (K : Set G) : Set G :=
  {x | ∀ f : G → ℂ, MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f →
    ∃ y ∈ K, ‖f x‖ ≤ ‖f y‖}

def stein (n : ℕ) (G : Type*) [TopologicalSpace G] [ChartedSpace (V n) G] : Prop :=
  (∀ K : Set G, IsCompact K → IsCompact (holHull (n := n) K)) ∧
    ∀ x y : G, x ≠ y → ∃ f : G → ℂ, MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f ∧ f x ≠ f y

def separatesIdentity : Prop :=
  ∀ x : G, x ≠ 1 → ∃ f : G → ℂ, expType (n := n) f ∧ f x ≠ f 1

def compactOpenDense : Prop :=
  ∀ f : G → ℂ, MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f →
    ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ h : G → ℂ, expType (n := n) h ∧ ∀ x ∈ K, ‖f x - h x‖ < ε

def envelopeSeminorms : Prop :=
  ∀ p : Seminorm ℂ (expAlgebra (G := G) (n := n)),
    (∀ f g, p (f * g) ≤ p f * p g) →
    (∀ w : Weight G, ∃ C : ℝ, 0 < C ∧ ∀ f : expAlgebra (G := G) (n := n),
      (∀ x, ‖(f : G → ℂ) x‖ ≤ w.val x) → p f ≤ C) →
    ∃ K : Set G, IsCompact K ∧ K.Nonempty ∧ ∃ C : ℝ, 0 < C ∧
      ∀ f : expAlgebra (G := G) (n := n), ∃ x ∈ K, p f ≤ C * ‖(f : G → ℂ) x‖

theorem main : ∀ (n : ℕ) (G : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [ChartedSpace (V n) G]
    [LieGroup 𝓘(ℂ, V n) ω G], stein n G →
    (∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤) →
    (separatesIdentity (G := G) (n := n) ↔
      compactOpenDense (G := G) (n := n) ∧ envelopeSeminorms (G := G) (n := n)) := by
  sorry

end OMA.S_arxiv_2002_03617
