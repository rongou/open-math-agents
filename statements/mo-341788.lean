import Mathlib
/-! # The Riemann zeta function and differential operators
https://mathoverflow.net/questions/341788

Another example: the Dirichlet Laplacian on the interval of length π.
Its Fourier sine modes have eigenvalues k², whose spectral zeta series is ζ(2s).
-/
namespace OMA.S_mo_341788
noncomputable def mode (k : ℕ) (x : ℝ) := Real.sin ((k : ℝ) * x)
noncomputable def lap (f : ℝ → ℝ) (x : ℝ) := -deriv (deriv f) x

theorem main : (∀ k : ℕ, 0 < k → mode k 0 = 0 ∧ mode k Real.pi = 0 ∧
    (∀ x : ℝ, lap (mode k) x = (k : ℝ)^2 * mode k x)) ∧
    (∀ s : ℂ, 1 / 2 < s.re → HasSum (fun n : ℕ =>
      (((n + 1 : ℂ)^2) ^ (-s))) (riemannZeta (2*s))) := by sorry
end OMA.S_mo_341788
