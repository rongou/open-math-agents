import Mathlib

/-! # Approximation to a certain Weyl-sum
Source: https://mathoverflow.net/questions/210037

The proposed uniform major-arc error estimate, with an unspecified exponent θ.
The integral has lower endpoints 1 as in the question.
-/
namespace OMA.S_mo_210037

noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

noncomputable def S (α X Y : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 ⌊X⌋₊, ∑ y ∈ Finset.Icc 1 ⌊Y⌋₊, e (α * x * (y : ℝ)^3)

noncomputable def major (a : ℤ) (q : ℕ) (β X Y : ℝ) : ℂ :=
  (q : ℂ)⁻¹ ^ 2 * (∑ x ∈ Finset.Icc 1 q, ∑ y ∈ Finset.Icc 1 q,
    e ((a : ℝ) / q * x * (y : ℝ)^3)) *
  (∫ x in (1 : ℝ)..X, ∫ y in (1 : ℝ)..Y, e (β * x * y^3))

theorem main : ∃ θ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ (a : ℤ) (q : ℕ), 0 < q →
    a.natAbs.Coprime q → ∀ β : ℝ,
    ‖S ((a : ℝ) / q + β) X Y - major a q β X Y‖ ≤
      C * (q : ℝ)^(θ + ε) * (1 + X * Y^3 * |β|)^θ := by sorry

end OMA.S_mo_210037
