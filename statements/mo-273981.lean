import Mathlib

/-!
# MathOverflow 273981

Source: https://mathoverflow.net/questions/273981

Let `V_N^σ` be the scheme of `r × r` matrices `M` with entries in `ℂ[X]`
of degree at most `N` satisfying `ᵗM(-X) M(X) = 1`. Is this scheme reduced?
-/

open Matrix Polynomial MvPolynomial

namespace OMA.S_mo_273981

/-- Indices for the coefficients of an `r × r` matrix of polynomials of
degree at most `N`. -/
abbrev CoeffIdx (r N : ℕ) := Fin r × Fin r × Fin (N + 1)

/-- The generic `r × r` matrix with polynomial entries of degree at most `N`,
whose coefficients are the variables of the polynomial ring on `CoeffIdx`. -/
noncomputable def genericMatrix (r N : ℕ) :
    Matrix (Fin r) (Fin r) (Polynomial (MvPolynomial (CoeffIdx r N) ℂ)) :=
  fun i j =>
    ∑ k : Fin (N + 1), monomial k.val (MvPolynomial.X (i, j, k))

/-- The matrix `ᵗM(-X) M(X) - 1` for the generic matrix `M`. -/
noncomputable def involutionEq (r N : ℕ) :
    Matrix (Fin r) (Fin r) (Polynomial (MvPolynomial (CoeffIdx r N) ℂ)) :=
  let M := genericMatrix r N
  (M.transpose.map (fun p => p.comp (-Polynomial.X))) * M - 1

/-- The ideal of coefficient relations cutting out `V_N^σ`. -/
noncomputable def involutionIdeal (r N : ℕ) :
    Ideal (MvPolynomial (CoeffIdx r N) ℂ) :=
  Ideal.span { z | ∃ (i j : Fin r) (d : ℕ), z = Polynomial.coeff (involutionEq r N i j) d }

theorem main :
    ∀ (r N : ℕ),
      IsReduced (MvPolynomial (CoeffIdx r N) ℂ ⧸ involutionIdeal r N) := by
  sorry

end OMA.S_mo_273981
