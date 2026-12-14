import Mathlib
/-! # Axiomatizing projective Hilbert spaces
Source: https://mathoverflow.net/questions/406661

An infinitary frame-and-phase axiom system for abstract ray products. Its conditions
use only points, a frame index set and complex scalars, not a representing Hilbert space.
-/
namespace OMA.S_mo_406661
universe u v
abbrev UnitVec (H : Type u) [NormedAddCommGroup H] := {z : H // ‖z‖ = 1}

/-- A presentation of the quotient by unit representatives: each point has a representative,
and two representatives determine the same point exactly when they differ by a nonzero scalar. -/
def Represents {X : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : X → X → ℝ) (p : UnitVec H → X) : Prop :=
  Function.Surjective p ∧
  (∀ x y, f (p x) (p y) = ‖inner ℂ x.val y.val‖) ∧
  (∀ x y, p x = p y ↔ ∃ a : ℂ, a ≠ 0 ∧ y.val = a • x.val)

def RayLaws {X : Type u} (f : X → X → ℝ) : Prop :=
  (∀ x y, f x y ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x y, f x y = f y x) ∧
  (∀ x y, f x y = 1 ↔ x = y) ∧
  (∀ x y, f x y = 0 → ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
    a ^ 2 + b ^ 2 = 1 → ∃ z, f x z = a ∧ f y z = b)

def Frame {X : Type u} (f : X → X → ℝ) : Prop :=
  ∃ (I : Type u) (basis : I → X) (c : X → I → ℂ),
    (∀ x i, ‖c x i‖ = f (basis i) x) ∧
    (∀ x, Memℓp (c x) 2 ∧ ∑' i, ‖c x i‖ ^ 2 = 1) ∧
    (∀ x y, f x y = ‖∑' i, star (c x i) * c y i‖) ∧
    (∀ d : I → ℂ, Memℓp d 2 → (∑' i, ‖d i‖ ^ 2) = 1 →
      ∃ x, ‖∑' i, star (c x i) * d i‖ = 1)

theorem main : ∀ (X : Type u) (f : X → X → ℝ),
  ((∀ x y, f x y = 1 ↔ x = y) ∧ Frame f) ↔
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (p : UnitVec H → X), Represents f p ∧ RayLaws f := by sorry
end OMA.S_mo_406661
