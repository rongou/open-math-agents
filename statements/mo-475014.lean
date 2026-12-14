import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homotopy.Equiv

namespace OMA.S_mo_475014

open scoped BigOperators

/-!
# MO 475014, Question 1: the affine totally singular poset
This file concerns the homotopy question only, not the requested structure
of the top homology as a translation module.

The form with `minus = false` is split, with Witt index `n`; the form with
`minus = true` has one anisotropic binary plane and Witt index `n - 1`.
The hemisphere proof uses the classical affine chart of the polar building
for the orthogonal sum with a hyperbolic plane and Schulz's Theorem B
(Geometry & Topology 17 (2013), 531–562, doi:10.2140/gt.2013.17.531).
-/

abbrev V (n : ℕ) := Fin n → ZMod 2 × ZMod 2

def quadratic (n : ℕ) (minus : Bool) (x : V n) : ZMod 2 :=
  ∑ i : Fin n, ((x i).1 * (x i).2 +
    if minus = true ∧ i.val + 1 = n then (x i).1 + (x i).2 else 0)

def IsSingularAffine (n : ℕ) (minus : Bool) (s : Finset (V n)) : Prop :=
  s.Nonempty ∧
  (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x + y + z ∈ s) ∧
  ∀ x ∈ s, ∀ y ∈ s, quadratic n minus (x + y) = 0

abbrev AffinePoset (n : ℕ) (minus : Bool) :=
  {s : Finset (V n) // IsSingularAffine n minus s}

noncomputable instance affinePosetFintype (n : ℕ) (minus : Bool) :
    Fintype (AffinePoset n minus) := Fintype.ofFinite _

/-- Barycentric realization of the chain complex of the inclusion poset. -/
def OrderRealization (n : ℕ) (minus : Bool) :=
  {f : AffinePoset n minus → ℝ //
    (∀ s, 0 ≤ f s) ∧ (∑ s, f s) = 1 ∧
    ∀ s t, f s ≠ 0 → f t ≠ 0 → s.val ⊆ t.val ∨ t.val ⊆ s.val}

noncomputable instance orderRealizationSpace (n : ℕ) (minus : Bool) :
    TopologicalSpace (OrderRealization n minus) :=
  inferInstanceAs (TopologicalSpace
    {f : AffinePoset n minus → ℝ //
      (∀ s, 0 ≤ f s) ∧ (∑ s, f s) = 1 ∧
      ∀ s t, f s ≠ 0 → f t ≠ 0 → s.val ⊆ t.val ∨ t.val ⊆ s.val})

/-- The unit r-sphere in r+1 real coordinates. -/
abbrev Sphere (r : ℕ) := {f : Fin (r+1) → ℝ // (∑ i, (f i)^2) = 1}

noncomputable def pole (r : ℕ) : Sphere r :=
  ⟨fun i => if i = (0 : Fin (r+1)) then 1 else 0, by classical simp⟩

/-- The disjoint union of m spheres with their basepoints identified. -/
noncomputable def wedgeRel (m r : ℕ) (a b : Fin m × Sphere r) : Prop :=
  a = b ∨ (a.2 = pole r ∧ b.2 = pole r)

def Wedge (m r : ℕ) := Quot (wedgeRel m r)

noncomputable instance wedgeSpace (m r : ℕ) : TopologicalSpace (Wedge m r) :=
  TopologicalSpace.coinduced (Quot.mk (wedgeRel m r)) inferInstance

def wittIndex (n : ℕ) (minus : Bool) : ℕ := if minus then n-1 else n

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (minus : Bool), ∃ m : ℕ, 0 < m ∧
    Nonempty (ContinuousMap.HomotopyEquiv (OrderRealization n minus) (Wedge m (wittIndex n minus))) := by sorry

end OMA.S_mo_475014
