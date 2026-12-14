import Mathlib

/-!
# Surjective equivariant maps from spheres to complexes

Source: https://mathoverflow.net/questions/271189

The author asks in the comments whether a map from real projective space whose
entire homotopy class consists of surjections restricts the target's homotopy
type. For dimension at least two, such a target cannot be homotopy equivalent
to a circle or to any space with a contractible regular cover whose deck group
is nontrivial and has no element of order two.

In the original equivariant setting, assuming an equivariant map exists, the
orbit space has a fundamental group with a split quotient of order two.
The dimension-one statement in the post is background.

A free continuous action of the group of order two represents a fixed-point-free
continuous involution. The target below is allowed to be any locally compact
Hausdorff space, which includes every finite CW complex.
-/

open scoped ContinuousMap
open Function Topology

namespace OMA.S_mo_271189

noncomputable section

abbrev C₂ := Multiplicative (ZMod 2)

def c₂Generator : C₂ := Multiplicative.ofAdd 1

abbrev Sphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- The action of the nonidentity element on the sphere is the antipodal map. -/
instance sphereAction (d : ℕ) : MulAction C₂ (Sphere d) where
  smul g x := if g = 1 then x else -x
  one_smul _ := if_pos rfl
  mul_smul g h x := by
    have generator_ne_one : c₂Generator ≠ 1 := by decide
    have generator_square : c₂Generator * c₂Generator = 1 := by decide
    have cases_group (a : C₂) : a = 1 ∨ a = c₂Generator := by
      change a.toAdd = (0 : ZMod 2) ∨ a.toAdd = 1
      generalize a.toAdd = b
      fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
    change (if g * h = 1 then x else -x) =
      (if g = 1 then (if h = 1 then x else -x) else -(if h = 1 then x else -x))
    rcases cases_group g with rfl | rfl <;> rcases cases_group h with rfl | rfl <;>
      simp [generator_ne_one, generator_square]

/-- The orbit space with its quotient topology. -/
abbrev Orbit (X : Type*) [MulAction C₂ X] := Quotient (MulAction.orbitRel C₂ X)

abbrev Projective (d : ℕ) := Orbit (Sphere d)

/-- The continuous orbit projection. -/
def π (X : Type*) [TopologicalSpace X] [MulAction C₂ X] : C(X, Orbit X) :=
  ⟨@Quotient.mk' X (MulAction.orbitRel C₂ X), continuous_quotient_mk'⟩

/-- A continuous map that commutes with the antipodal and target involutions. -/
def Equivariant {d : ℕ} {X : Type*} [TopologicalSpace X] [MulAction C₂ X]
    (f : C(Sphere d, X)) : Prop :=
  ∀ x, f (-x) = c₂Generator • f x

universe u v w t

/-- A restriction from a single homotopy class of maps from real projective space. -/
def ProjectiveRestriction (d : ℕ) (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ q : C(Projective d, Y),
    (∀ g : C(Projective d, Y), q.Homotopic g → Surjective g) →
    PathConnectedSpace Y ∧ IsEmpty (Y ≃ₕ UnitAddCircle) ∧
    ∀ (Z : Type v) [TopologicalSpace Z]
      (E : Type w) [TopologicalSpace E] [ContractibleSpace E]
      (G : Type t) [Group G] [MulAction G E] (p : E → Z),
      IsQuotientCoveringMap p G → (∀ g : G, g * g = 1 → g = 1) →
      Nontrivial G → IsEmpty (Y ≃ₕ Z)

/-- Connectivity, surjectivity in the orbit map's homotopy class, and a split
index-two fundamental group extension in the equivariant setting. -/
def EquivariantRestriction : Prop :=
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [MulAction C₂ X] [ContinuousConstSMul C₂ X] [IsCancelSMul C₂ X],
    ∀ (f : C(Sphere d, X)), Equivariant f →
    (∀ g : C(Sphere d, X), Equivariant g → Surjective g) →
    PathConnectedSpace X ∧ PathConnectedSpace (Orbit X) ∧
    (∃ q : C(Projective d, Orbit X), (∀ x, q (π (Sphere d) x) = π X (f x)) ∧
      (∀ g : C(Projective d, Orbit X), q.Homotopic g → Surjective g)) ∧
    (∀ u : C(Orbit X, Orbit X), (ContinuousMap.id (Orbit X)).Homotopic u → Surjective u) ∧
    (∀ u : C(X, X), (∀ x, u (c₂Generator • x) = c₂Generator • u x) → Surjective u) ∧
    ∃ x : X, ∃ χ : FundamentalGroup (Orbit X) (π X x) →* C₂ᵐᵒᵖ,
      Injective (FundamentalGroup.map (π X) x) ∧
      χ.ker = (FundamentalGroup.map (π X) x).range ∧
      ∃ γ : FundamentalGroup (Orbit X) (π X x), χ γ ≠ 1 ∧ γ * γ = 1

/-- The independent projective-space restriction and the equivariant conclusions. -/
theorem main :
    (∀ (d : ℕ), 2 ≤ d → ∀ (Y : Type u) [TopologicalSpace Y],
      ProjectiveRestriction.{u, v, w, t} d Y) ∧ EquivariantRestriction := by sorry

end

end OMA.S_mo_271189
