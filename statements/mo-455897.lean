import Mathlib

/-! Basic obstruction to holomorphic symmetric functions of infinitely many variables.
https://mathoverflow.net/questions/455897 -/
namespace OMA.S_mo_455897
open Set Metric

def disk : Set ℂ := ball 0 1

/-- Multiplicity functions of locally finite effective divisors in the disk. -/
def Divisor (D : ℂ → ℕ) : Prop := (∀ z ∉ disk, D z = 0) ∧
  ∀ r : ℝ, r < 1 → {z : ℂ | ‖z‖ ≤ r ∧ D z ≠ 0}.Finite

noncomputable def insertPoint (D : ℂ → ℕ) (z x : ℂ) : ℕ := D x + if x = z then 1 else 0

/-- Even locally around any infinite divisor, just the moving-point slices and
continuity of evaluation as the added point escapes suffice for an obstruction. -/
theorem main : ∀ (D : ℂ → ℕ), Divisor D → {z | D z ≠ 0}.Infinite →
  ∀ w ∈ disk, D w = 0 → ¬ ∃ F : (ℂ → ℕ) → ℂ → ℂ,
    (∀ E, Divisor E → {z | E z ≠ 0}.Infinite → DifferentiableOn ℂ (F E) disk ∧
      ∀ x ∈ disk, F E x = 0 ↔ E x ≠ 0) ∧
    DifferentiableOn ℂ (fun z => F (insertPoint D z) w) disk ∧
    (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, r < 1 ∧ ∀ E, Divisor E →
      {z | E z ≠ 0}.Infinite → (∀ x : ℂ, ‖x‖ ≤ r → E x = D x) →
      ‖F E w - F D w‖ < ε) := by sorry

end OMA.S_mo_455897
