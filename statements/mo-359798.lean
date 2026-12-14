import Mathlib

namespace OMA.S_mo_359798

/-- The open upper half-plane in `ℂ`. -/
def upperHalfPlane : Set ℂ := {z : ℂ | 0 < z.im}

/-- No nonzero holomorphic function on the upper half-plane can decompose as
`m(z) = m₁(z) χ₁(Re z) + m₂(z) χ₂(Re z)` when the supports `S₁, S₂ ⊆ ℝ` leave
a nonempty open interval `(a, b)` uncovered: by the identity theorem, `m` must
vanish identically on the upper half-plane. -/
theorem main :
    ∀ (m m₁ m₂ : ℂ → ℂ) (S₁ S₂ : Set ℝ) (a b : ℝ),
      a < b →
      Disjoint (Set.Ioo a b) (S₁ ∪ S₂) →
      DifferentiableOn ℂ m upperHalfPlane →
      (∀ z ∈ upperHalfPlane,
        m z = m₁ z * (Set.indicator S₁ (fun _ => (1 : ℂ)) z.re) +
              m₂ z * (Set.indicator S₂ (fun _ => (1 : ℂ)) z.re)) →
      ∀ z ∈ upperHalfPlane, m z = 0 := by sorry

end OMA.S_mo_359798
