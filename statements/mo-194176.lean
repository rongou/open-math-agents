import Mathlib

/-!
# double coset decomposition of $U_\beta\setminus GL_n(E)/ U_\beta$ over p-adic field

Source: https://mathoverflow.net/questions/194176
Credit: @bry789123-star

The post recalls the archimedean case `E/F = ℂ/ℝ`, `β = 1_n`, where `U_β` is the unitary group
`U(n)`: there one can choose diagonal matrices as a set of representatives of the double cosets
`U(n) \ GL_n(ℂ) / U(n)`. Stated here: every double coset `U(n) g U(n)` with `g ∈ GL_n(ℂ)`
contains a diagonal matrix.
The post's actual question (an explicit double coset decomposition over a p-adic field, and
whether symmetric matrices give representatives there) is not what is stated.
-/

namespace OMA.S_mo_194176

theorem main : ∀ (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ),
    ∃ u ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ v ∈ Matrix.unitaryGroup (Fin n) ℂ,
      ∃ d : Fin n → ℂ, u * (g : Matrix (Fin n) (Fin n) ℂ) * v = Matrix.diagonal d := by
  sorry

end OMA.S_mo_194176
