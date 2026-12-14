import Mathlib

namespace OMA.S_mo_382684

/-- Kihara's family of elliptic curves `y² = x³ + A x² + B x` with `A = (1 + 6c - 3c²)/4`
and `B = -c³`, which generically carry a rational point of order 6. -/
def kiharaCurve (c : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0
    a₂ := (1 + 6 * c - 3 * c ^ 2) / 4
    a₃ := 0
    a₄ := -c ^ 3
    a₆ := 0 }

/-- For every rational parameter `c ∉ {0, -1, -1/9}`, the Kihara curve `kiharaCurve c`
is nonsingular (`Δ ≠ 0`) and has a rational point `R` of exact order `6`
(`6 • R = 0`, `2 • R ≠ 0`, `3 • R ≠ 0`). -/
theorem main :
    ∀ c : ℚ, c ≠ 0 → c ≠ -1 → 1 + 9 * c ≠ 0 →
      (kiharaCurve c).Δ ≠ 0 ∧
      ∃ R : (kiharaCurve c).toAffine.Point,
        6 • R = 0 ∧ 2 • R ≠ 0 ∧ 3 • R ≠ 0 := by
  sorry

end OMA.S_mo_382684
