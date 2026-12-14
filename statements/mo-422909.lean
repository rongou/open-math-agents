import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.Ring

/-!
# Reduced structure of the set of Hermitian matrices with multiple eigenvalues

Source: https://mathoverflow.net/questions/422909
Credit: @marcusbuffett
-/

namespace OMA.S_mo_422909

open scoped BigOperators

open Matrix

/-- One maximal minor of the matrix whose columns are the entries of
the successive powers from the identity through the (n-1)st power. -/
def powerMinor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin n → Fin n × Fin n) : ℂ :=
  (Matrix.of fun (i j : Fin n) => (A ^ j.val) (r i).1 (r i).2).det

/-- Real coordinates for the full complex matrix space. -/
def fromCoordinates {n : ℕ} (p : Fin n × Fin n × Bool → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ⟨p (i, j, false), p (i, j, true)⟩

/-- Global equations for the repeated-eigenvalue locus. Its reduced real
ideal is the ideal of real polynomials vanishing on the common real
zeros of the Hermitian equations and the real and imaginary parts of
all the displayed power minors. -/
theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian),
      (∃ i j, hA.eigenvalues i = hA.eigenvalues j ∧ i ≠ j) ↔
        ∀ r, powerMinor A r = 0) ∧
    ∀ n : ℕ,
      MvPolynomial.vanishingIdeal ℝ
        {p : Fin n × Fin n × Bool → ℝ | ∃ h : (fromCoordinates p).IsHermitian,
          ∃ i j, h.eigenvalues i = h.eigenvalues j ∧ i ≠ j} =
      MvPolynomial.vanishingIdeal ℝ
        {p : Fin n × Fin n × Bool → ℝ | (fromCoordinates p).IsHermitian ∧
          ∀ r, powerMinor (fromCoordinates p) r = 0} := by
  sorry

end OMA.S_mo_422909
