import Mathlib

/-!
# A005164 and the Hagendorf–Liénardy contour formula

Source: https://oeis.org/A005164
Credit: @SantaDemolisher

The erratum (doi:10.1088/1742-5468/ac650d) gives the specialization of Conjecture 5.5
as A_TS(2N+1) = S_N(0,1). We express the multiple contour integral by its residues.
In arXiv:2008.03220 equation (195), S_N is the sum over 1 ≤ a₁ < ⋯ < aₙ ≤ N,
where n = floor(N/2). Equation (178) gives each summand at τ=1. Set x=0.
The integrand is the polynomial below divided by the product of the uₖ^aₖ, with
measure ∏ duₖ/(2πi) on positively oriented contours around zero. Its residue is
the coefficient of the monomial with exponents aₖ−1. The indices in Fin N already
give these zero-based exponents. Transposition and reflection in the vertical axis
generate all square symmetries (equation (196)).
-/

namespace OMA.S_oeis_a005164

def alternatingLine {m : ℕ} (row : Fin m → ℤ) : Prop :=
  (∑ j, row j) = 1 ∧ ∀ k : Fin m, (∑ j ∈ Finset.Iic k, row j) ∈ ({0, 1} : Set ℤ)

noncomputable def countTS (m : ℕ) : ℕ :=
  Set.ncard {A : Matrix (Fin m) (Fin m) ℤ |
    (∀ i, alternatingLine (A i)) ∧ (∀ j, alternatingLine (fun i => A i j)) ∧
    ∀ i j, A i j = A j i ∧ A i j = A i j.rev}

noncomputable def numerator (N : ℕ) : MvPolynomial (Fin (N / 2)) ℤ :=
  let u := fun i : Fin (N / 2) => (MvPolynomial.X i : MvPolynomial (Fin (N / 2)) ℤ)
  (∏ k, (1 + u k + u k ^ 2) ^ (N % 2)) *
    (∏ j, ∏ i ∈ Finset.Iic j, (1 - u i * u j)) *
    (∏ j, ∏ i ∈ Finset.Iio j,
      (u j - u i) * (1 + u j + u i * u j) * (1 + u i + u j))

noncomputable def componentSum (N : ℕ) : ℤ := by
  classical
  exact ∑ a ∈ (Finset.univ : Finset (Fin (N / 2) → Fin N)).filter StrictMono,
    (numerator N).coeff (Finsupp.equivFunOnFinite.symm (fun k => (a k).val))

theorem main : ∀ N : ℕ, (countTS (2 * N + 1) : ℤ) = componentSum N := by
  sorry

end OMA.S_oeis_a005164
