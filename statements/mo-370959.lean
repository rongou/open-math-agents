import Mathlib

namespace OMA.S_mo_370959

/-- The `(ℂˣ)³`-action on `ℂ⁶` from the toric GIT quotient problem. -/
noncomputable def torusAct (g : ℂˣ × ℂˣ × ℂˣ) (p : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) :
    ℂ × ℂ × ℂ × ℂ × ℂ × ℂ :=
  let (l0, l1, l2) := g
  let (x0, x1, x2, y0, y1, y2) := p
  ((l0 : ℂ) * x0, (l1 : ℂ) * x1, (l2 : ℂ) * x2,
   (l0 : ℂ) ^ 2 / ((l1 : ℂ) * (l2 : ℂ)) * y0,
   (l1 : ℂ) ^ 2 / ((l0 : ℂ) * (l2 : ℂ)) * y1,
   (l2 : ℂ) ^ 2 / ((l0 : ℂ) * (l1 : ℂ)) * y2)

/-- The invariant quotient map from the open locus `{x₀ x₁ x₂ ≠ 0} ⊂ ℂ⁶` to `ℂ³`. -/
noncomputable def quotMap (p : ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  let (x0, x1, x2, y0, y1, y2) := p
  (x1 * x2 / x0 ^ 2 * y0, x0 * x2 / x1 ^ 2 * y1, x0 * x1 / x2 ^ 2 * y2)

/-- On the open locus `U = {x₀ ≠ 0, x₁ ≠ 0, x₂ ≠ 0} ⊂ ℂ⁶`, the `(ℂˣ)³`-action is free,
and `quotMap` identifies the geometric quotient `U / (ℂˣ)³` with `ℂ³`. -/
theorem main :
    (∀ (g : ℂˣ × ℂˣ × ℂˣ) (x0 x1 x2 y0 y1 y2 : ℂ),
      x0 ≠ 0 → x1 ≠ 0 → x2 ≠ 0 →
      quotMap (torusAct g (x0, x1, x2, y0, y1, y2)) = quotMap (x0, x1, x2, y0, y1, y2)) ∧
    (∀ (u0 u1 u2 : ℂ),
      ∃ (x0 x1 x2 y0 y1 y2 : ℂ), x0 ≠ 0 ∧ x1 ≠ 0 ∧ x2 ≠ 0 ∧
      quotMap (x0, x1, x2, y0, y1, y2) = (u0, u1, u2)) ∧
    (∀ (x0 x1 x2 y0 y1 y2 x0' x1' x2' y0' y1' y2' : ℂ),
      x0 ≠ 0 → x1 ≠ 0 → x2 ≠ 0 → x0' ≠ 0 → x1' ≠ 0 → x2' ≠ 0 →
      (quotMap (x0, x1, x2, y0, y1, y2) = quotMap (x0', x1', x2', y0', y1', y2') ↔
        ∃ g : ℂˣ × ℂˣ × ℂˣ,
          torusAct g (x0, x1, x2, y0, y1, y2) = (x0', x1', x2', y0', y1', y2'))) ∧
    (∀ (g : ℂˣ × ℂˣ × ℂˣ) (x0 x1 x2 y0 y1 y2 : ℂ),
      x0 ≠ 0 → x1 ≠ 0 → x2 ≠ 0 →
      torusAct g (x0, x1, x2, y0, y1, y2) = (x0, x1, x2, y0, y1, y2) →
      g = (1, 1, 1)) := by
  sorry

end OMA.S_mo_370959
