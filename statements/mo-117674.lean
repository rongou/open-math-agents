import Mathlib

namespace OMA.S_mo_117674

/-- Indicator kernel of Elkies's triangle `conv{(0,0), (1,0), (0,1)}` on `[0, 1] × [0, 1]`. -/
noncomputable def elkiesKernel (x y : ℝ) : ℝ :=
  if x + y ≤ 1 then 1 else 0

/-- The integral operator `f ↦ (y ↦ ∫₀¹ Δ(x, y) f(x) dx)` associated with `elkiesKernel`. -/
noncomputable def elkiesOp (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(1 : ℝ), elkiesKernel x y * f x

/-- The `k`-th cosine eigenfunction of `elkiesOp` on `[0, 1]`. -/
noncomputable def elkiesEigenfunc (k : ℤ) (x : ℝ) : ℝ :=
  Real.cos (Real.pi * (4 * (k : ℝ) + 1) / 2 * x)

/-- The `k`-th eigenvalue `2 / (π (4k + 1))` of `elkiesOp`. -/
noncomputable def elkiesEigenval (k : ℤ) : ℝ :=
  2 / (Real.pi * (4 * (k : ℝ) + 1))

/-- Every `elkiesEigenfunc k` is an eigenfunction of `elkiesOp` on `[0, 1]`
with eigenvalue `elkiesEigenval k`. -/
theorem main :
    ∀ (k : ℤ) (y : ℝ), 0 ≤ y → y ≤ 1 →
      elkiesOp (elkiesEigenfunc k) y = elkiesEigenval k * elkiesEigenfunc k y := by
  sorry

end OMA.S_mo_117674
