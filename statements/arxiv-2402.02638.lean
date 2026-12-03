import Mathlib

/-!
# Similarity formula for the matrix Mittag-Leffler function

Sabir Umarov, *Representations of solutions of time-fractional multi-order systems
of differential-operator equations*, Theorem 2.4(1).
https://arxiv.org/abs/2402.02638

For constant index vectors, the coefficients in the series of Definition 2.3
are scalar matrices, giving the scalar-weighted powers of equation (33).
Consequently the matrix function commutes with similarity, in particular with
the similarity from the Jordan form Λ + N to Z used in the theorem.
-/

namespace OMA.S_arxiv_2402_02638

noncomputable def mittagLeffler {m : ℕ} (β ν : ℝ)
    (Z : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑' n : ℕ, (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • Z ^ n

theorem main : ∀ {m : ℕ} (β ν : ℝ) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hν : 0 < ν)
    (M : (Matrix (Fin m) (Fin m) ℂ)ˣ) (J Z : Matrix (Fin m) (Fin m) ℂ)
    (hZ : Z = (M : Matrix (Fin m) (Fin m) ℂ) * J * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ)),
    mittagLeffler β ν Z =
      (M : Matrix (Fin m) (Fin m) ℂ) * mittagLeffler β ν J * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ) := by
  sorry

end OMA.S_arxiv_2402_02638
