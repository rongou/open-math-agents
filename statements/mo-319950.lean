import Mathlib

/-! # Conceptual meaning of generalized Kloosterman sums
Source: https://mathoverflow.net/questions/319950

Radial part of the normalized additive Fourier transform on the quadratic plane.
Write an input as `ν(y) f(N y)` off zero, extending it by zero at the origin.
On nonzero frequencies the trace-pairing Fourier transform of this input is the
oppositely twisted radial function given by the kernel `j(N x * u)`.
Thus the norm-fiber sum is the Fourier matrix in norm coordinates, rather than
an independently chosen coefficient. This calculation does not need regularity
of the torus character.
-/
namespace OMA.S_mo_319950

variable {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L]
  [DecidableEq K] [DecidableEq L] [Algebra K L]

noncomputable def j (ψ : AddChar K ℂ) (ν : Lˣ →* ℂˣ) (u : Kˣ) : ℂ :=
  (Fintype.card K : ℂ)⁻¹ * ∑ t : Lˣ, if Units.map (Algebra.norm K) t = u then
    ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) else 0

theorem main : ∀ {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L]
  [DecidableEq K] [DecidableEq L] [Algebra K L],
  Module.finrank K L = 2 → (ψ : AddChar K ℂ) → (ν : Lˣ →* ℂˣ) →
  (f : Kˣ → ℂ) → (x : Lˣ) →
    (Fintype.card K : ℂ)⁻¹ * ∑ y : Lˣ, ψ (Algebra.trace K L ((x : L) * y)) *
      (ν y : ℂ) * f (Units.map (Algebra.norm K) y) =
    ((ν x : ℂ)⁻¹) * ∑ u : Kˣ, j ψ ν (Units.map (Algebra.norm K) x * u) * f u := by sorry

end OMA.S_mo_319950
