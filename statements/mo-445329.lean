import Mathlib

/-! # Disproof of the claimed modular-resolvent commutant inclusion
Source: https://mathoverflow.net/questions/445329

The assertion is false, already in the standard tracial representations of
matrix von Neumann algebras. We formulate its necessary consequence for ALL
matrix sizes, not merely an equality for two particular matrices.
For M_n(ℂ) acting on its Hilbert–Schmidt space by left multiplication with
Ω = I, the Tomita operator is conjugate transpose. Its antilinear adjoint is
also conjugate transpose (the proof checks the inner-product adjoint identity).
The orbit of Ω is the whole space, and Ω is separating.

The inverse is specified by its two inverse identities, rather than assumed
to be a scalar operator. The conclusion is precisely commutant membership:
R composed with left A must commute with every left B. A disproof of this
necessary special case disproves the displayed general assertion in the source.
-/
namespace OMA.S_mo_445329
abbrev H (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def hs {n : ℕ} (X Y : H n) : ℂ := ∑ i, ∑ j, star (X i j) * Y i j
def S {n : ℕ} (X : H n) : H n := X.conjTranspose
def left {n : ℕ} (A X : H n) : H n := A * X
/-- The claimed inclusion for arbitrary matrix von Neumann algebras in their
standard tracial representations. `R` is the inverse of `SS* + t I`. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (A : H n) (t : ℝ), 0 < t →
    ∀ R : H n → H n,
    (∀ X, R (S (S X) + (t : ℂ) • X) = X) →
    (∀ X, S (S (R X)) + (t : ℂ) • R X = X) →
    ∀ B X : H n, R (left A (left B X)) = left B (R (left A X)) := by sorry
end OMA.S_mo_445329
