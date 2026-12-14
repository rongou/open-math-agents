import Mathlib
/-! # Eta quotient and order of a cuspidal divisor
https://mathoverflow.net/questions/338302 -/
namespace OMA.S_mo_338302
abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ
/-- Weight-zero invariance and meromorphic extension in a local parameter at every cusp
(allowing a multiple of the cusp width). -/
def Modular (p : ℕ) (f : UpperHalfPlane → ℂ) : Prop :=
  (∀ γ ∈ CongruenceSubgroup.Gamma0 p, ∀ z, f (γ • z) = f z) ∧
  ∀ γ : SL, ∃ w : ℕ, 0 < w ∧ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
    ∃ Y : ℝ, ∀ z : UpperHalfPlane, Y < z.im →
      f (γ • z) = F (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / w))
noncomputable def quotient (L : UpperHalfPlane → ℂ) (r : ℚ) (z : UpperHalfPlane) := Complex.exp ((r : ℂ) * L z)
/-- The final step, given the stated minimal positive modular exponent and the
power identity obtained by comparing divisors. L fixes a holomorphic-log branch
of the eta ratio on the upper half-plane (continuity suffices). -/
theorem main : ∀ (p : ℕ), p.Prime → 7 < p → ∀ L : UpperHalfPlane → ℂ, Continuous L →
  (∀ z : UpperHalfPlane, Complex.exp (L z) = ModularForm.eta z / ModularForm.eta ((p : ℂ) * z)) →
  ∀ a : ℚ, 0 < a → (∀ r : ℚ, 0 < r → Modular p (quotient L r) → a ≤ r) →
  ∀ (k : ℕ), 0 < k → ∀ (A : ℂ), A ≠ 0 → ∀ f : UpperHalfPlane → ℂ,
  Continuous f → Modular p f → (∀ z, f z ^ k = A * quotient L a z) → k = 1 := by sorry
end OMA.S_mo_338302
