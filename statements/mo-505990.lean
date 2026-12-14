import Mathlib
/-! # Balanced + Pluriclosed implies Kähler
https://mathoverflow.net/questions/505990

The proposed pointwise identity, tested on the compact Hermitian surfaces
`(ℝ / 2πℤ)^4` with standard complex structure `z₁=x+iy`, `z₂=u+iv`
and metric `f(x) g₀` for arbitrary smooth positive periodic `f`.
Here `ω = f(x) (dx ∧ dy + du ∧ dv)`. A universal identity must hold
on this whole family; a disproof on it refutes the source identity.
-/
namespace OMA.S_mo_505990
noncomputable section
-- dω = θ ∧ ω, with θ = thetaX dx.
def thetaX (f : ℝ → ℝ) (x : ℝ) := deriv f x / f x
-- For dᶜ = i(∂bar - ∂), dᶜf = f' dy; ddᶜω = ddCtop dx ∧ dy ∧ du ∧ dv.
def ddCtop (f : ℝ → ℝ) (x : ℝ) := deriv (deriv f) x
-- *dx = f dy ∧ du ∧ dv and *(dx ∧ dy ∧ du ∧ dv) = 1/f².
def codiffLee (f : ℝ → ℝ) (x : ℝ) := - deriv (fun t => f t * thetaX f t) x / (f x)^2
-- A coordinate k-form of coefficient a has squared norm a²/f^k.
-- ω ∧ ω has coefficient 2f²; dω has only coefficient f' in dx ∧ du ∧ dv.
theorem main : ∀ f : ℝ → ℝ, ContDiff ℝ ⊤ f → Function.Periodic f (2 * Real.pi) →
    (∀ x, 0 < f x) → ∀ x,
    ddCtop f x * (2 * (f x)^2) / (f x)^4 =
      2 * (thetaX f x)^2 / f x - 2 * (deriv f x)^2 / (f x)^3 + 2 * codiffLee f x := by sorry
end
end OMA.S_mo_505990
