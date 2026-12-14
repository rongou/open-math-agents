import Mathlib

/-! # Tropical Properties From Algebraic Geometry
https://mathoverflow.net/questions/58984

A property pair for the affine line: the first-order equation `x + y = 1`
forces the bend condition on its coordinatewise valuation image. The
comparisons in the bend condition are expressible by valuation-ring divisibility.
-/
namespace OMA.S_mo_58984

theorem main :
    ∀ {K Γ₀ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
      (v : Valuation K Γ₀),
    (∀ x y : K, v y ≤ v x ↔ ∃ z : K, v z ≤ 1 ∧ x * z = y) ∧
    Set.MapsTo (fun p : K × K => (v p.1, v p.2))
      {p | p.1 + p.2 = 1}
      {q : Γ₀ × Γ₀ | (q.1 = q.2 ∧ 1 ≤ q.1) ∨
        (q.1 = 1 ∧ q.2 ≤ 1) ∨ (q.2 = 1 ∧ q.1 ≤ 1)} := by sorry

end OMA.S_mo_58984
