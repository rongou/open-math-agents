import Mathlib

/-! # Non-homotopic cdga maps with same effect on cohomology
https://mathoverflow.net/questions/242958 -/
namespace OMA.S_mo_242958
noncomputable section
open Polynomial
/-- Normal form `p(x) + q(x)y` in the free graded commutative algebra on x₂,y₃. -/
abbrev Source := ℚ[X] × ℚ[X]
def d (a : Source) : Source := (a.2 * X ^ 2, 0)
/-- Λ(z₃), with zero differential; normal form `a + b z`. -/
abbrev Target := ℚ × ℚ
/-- The algebra map x ↦ 0, y ↦ c z, in normal coordinates. -/
def f (c : ℚ) (a : Source) : Target := (a.1.eval 0, c * a.2.eval 0)
/-- Coordinate order 1, dt, z, dt z in Λ(z) ⊗ ℚ[t,dt]. -/
structure Path where
  scalar : ℚ[X]
  dt : ℚ[X]
  z : ℚ[X]
  dtz : ℚ[X]
def homogeneous (n : ℕ) (a : Path) : Prop :=
  (n ≠ 0 → a.scalar = 0) ∧ (n ≠ 1 → a.dt = 0) ∧
  (n ≠ 3 → a.z = 0) ∧ (n ≠ 4 → a.dtz = 0)
def diff (a : Path) : Path := ⟨0, a.scalar.derivative, 0, a.z.derivative⟩
def prod (a b : Path) : Path := ⟨a.scalar*b.scalar, a.scalar*b.dt+a.dt*b.scalar,
  a.scalar*b.z+a.z*b.scalar, a.scalar*b.dtz+a.dtz*b.scalar+a.dt*b.z-a.z*b.dt⟩
def endpoint (s : ℚ) (a : Path) : Target := (a.scalar.eval s, a.z.eval s)
/-- A Sullivan homotopy is specified on the two free generators, respecting
    degrees, dx = 0, dy = x², and both endpoint maps. -/
def Homotopic (c e : ℚ) : Prop := ∃ x y : Path,
  homogeneous 2 x ∧ homogeneous 3 y ∧ diff x = ⟨0,0,0,0⟩ ∧ diff y = prod x x ∧
  endpoint 0 x = (0,0) ∧ endpoint 1 x = (0,0) ∧
  endpoint 0 y = (0,c) ∧ endpoint 1 y = (0,e)

theorem main :
    (∀ a : Source, d a = 0 → f 0 a = f 1 a) ∧
    ¬ Homotopic 0 1 ∧
    (∀ a : Source, d a = 0 → ∃ (u v : ℚ) (b : Source),
      a = (C u + C v * X, 0) + d b) := by sorry
end
end OMA.S_mo_242958
