import Mathlib

namespace OMA.S_mo_137760

/-- A finite subset `D ⊂ ℕ × ℕ` is a Young diagram (order ideal) if whenever `(a, b) ∈ D`
and `a' ≤ a`, `b' ≤ b`, we also have `(a', b') ∈ D`. -/
def IsYoungDiagram (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ a b a' b' : ℕ, (a, b) ∈ D → a' ≤ a → b' ≤ b → (a', b') ∈ D

/-- The length `ν_b` of row `b` in a Young diagram `D`. -/
def rowLen (D : Finset (ℕ × ℕ)) (b : ℕ) : ℕ :=
  (D.filter (fun p => p.2 = b)).card

/-- The length `ν'_a` of column `a` in a Young diagram `D`. -/
def colLen (D : Finset (ℕ × ℕ)) (a : ℕ) : ℕ :=
  (D.filter (fun p => p.1 = a)).card

/-- Nakajima's character identity (Lectures on Hilbert Schemes of Points on Surfaces, Prop. 5.8)
for the tangent space to `Hilb^n(ℂ²)` at a monomial ideal corresponding to a Young diagram `D`:
for `t₁, t₂ ∈ ℂˣ`, setting `Q = ∑_{(a, b) ∈ D} t₁^a t₂^b` and `Q̄ = ∑_{(a, b) ∈ D} t₁^{-a} t₂^{-b}`,
`Q̄ + t₁ t₂ Q - (1 - t₁)(1 - t₂) Q Q̄ = ∑_{(a, b) ∈ D} (t₁^{ν_b - a} t₂^{b - ν'_a + 1} + t₁^{a - ν_b + 1} t₂^{ν'_a - b})`. -/
theorem main : ∀ (D : Finset (ℕ × ℕ)), IsYoungDiagram D →
    ∀ (t₁ t₂ : ℂ), t₁ ≠ 0 → t₂ ≠ 0 →
      (∑ p ∈ D, t₁ ^ (-(p.1 : ℤ)) * t₂ ^ (-(p.2 : ℤ))) +
        t₁ * t₂ * (∑ p ∈ D, t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)) -
        (1 - t₁) * (1 - t₂) * (∑ p ∈ D, t₁ ^ (p.1 : ℤ) * t₂ ^ (p.2 : ℤ)) *
          (∑ p ∈ D, t₁ ^ (-(p.1 : ℤ)) * t₂ ^ (-(p.2 : ℤ))) =
      ∑ p ∈ D, (t₁ ^ ((rowLen D p.2 : ℤ) - p.1) * t₂ ^ ((p.2 : ℤ) - colLen D p.1 + 1) +
        t₁ ^ ((p.1 : ℤ) - rowLen D p.2 + 1) * t₂ ^ ((colLen D p.1 : ℤ) - p.2)) := by
  sorry

end OMA.S_mo_137760
