import Mathlib

namespace OMA.S_mo_385231

/-- The unit cube `[0, 1]^n` in `ℝ^n`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)

/-- Evaluate a complex multivariate polynomial at a real point `x : Fin n → ℝ`. -/
noncomputable def evalReal {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℝ) : ℂ :=
  MvPolynomial.eval (fun i => (x i : ℂ)) p

/-- The supremum norm `‖p‖_∞` on `[0, 1]^n`. -/
noncomputable def supNorm {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : ℝ :=
  sSup ((fun x => ‖evalReal p x‖) '' unitCube n)

/-- The `L¹` norm `‖p‖₁ = ∫_{[0,1]^n} ‖p(x)‖ dx` on `[0, 1]^n`. -/
noncomputable def l1Norm {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : ℝ :=
  ∫ x in unitCube n, ‖evalReal p x‖

/-- The norm `‖p‖ = ‖p‖_∞ + ∑_{k=1}^n ‖∂p/∂x_k‖₁` on complex polynomials over `[0, 1]^n`. -/
noncomputable def polyNorm {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : ℝ :=
  supNorm p + ∑ k : Fin n, l1Norm (MvPolynomial.pderiv k p)

/-- The norm `‖p‖ = ‖p‖_∞ + ∑_k ‖∂p/∂x_k‖₁` is submultiplicative on complex polynomials
over `[0, 1]^n`, making the polynomial algebra a normed algebra whose completion is a
Banach algebra. -/
theorem main :
    ∀ (n : ℕ) (p q : MvPolynomial (Fin n) ℂ),
      polyNorm (p * q) ≤ polyNorm p * polyNorm q := by
  sorry

end OMA.S_mo_385231
