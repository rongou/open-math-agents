import Mathlib

namespace OMA.S_mo_335985

/-- The smooth projective plane conic `V(x^2 + y^2 + z^2) ⊂ P^2_k` over a commutative ring `k`,
represented by nonzero homogeneous triples `(x, y, z) ∈ k^3` satisfying `x^2 + y^2 + z^2 = 0`. -/
def ConicPoints (k : Type) [CommRing k] : Set (k × k × k) :=
  { p | (p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2 ≠ 0) ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 0 }

/-- Projective line `P^1(k)` represented by nonzero homogeneous pairs `(u, v) ∈ k^2`. -/
def ProjLinePoints (k : Type) [CommRing k] : Set (k × k) :=
  { q | q.1 ≠ 0 ∨ q.2 ≠ 0 }

/-- Over `ℝ`, the smooth projective morphism `C × P^1 → P^1` (where `C = V(x^2 + y^2 + z^2) ⊂ P^2`)
admits no section on `ℝ`-points, whereas over `ℂ` it is smooth (its Jacobian vanishes only at `0`)
and admits a section on `ℂ`-points. -/
theorem main :
    (∀ x y z : ℂ, 2 * x = 0 ∧ 2 * y = 0 ∧ 2 * z = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∃ s : ProjLinePoints ℂ → ConicPoints ℂ × ProjLinePoints ℂ, ∀ q, (s q).2 = q) ∧
    ¬ (∃ s : ProjLinePoints ℝ → ConicPoints ℝ × ProjLinePoints ℝ, ∀ q, (s q).2 = q) := by
  sorry

end OMA.S_mo_335985
