import Mathlib

/-!
# Special irreducible polynomials in $k[x,y]$

Source: https://mathoverflow.net/questions/352518
Credit: @bry789123-star

The post calls a nonzero polynomial `f` always irreducible if `f + c` is irreducible for
every scalar `c`, never irreducible if `f + c` is irreducible for no scalar `c`, and calls
the scalars `c` with `f + c` irreducible the good scalars of `f`.
Stated here are its two examples (i) and (ii): in `ℝ[x]`, `x` is always irreducible and the
good scalars of `x^2` are exactly the elements of `(0, ∞)`; in `ℂ[x]`, `x` is always
irreducible and `x^2` is never irreducible.
The post's wider question (a characterisation of the always irreducible polynomials in
`ℂ[x, y]`) is not what is stated.
-/

namespace OMA.S_mo_352518

theorem main :
    (∀ c : ℝ, Irreducible (Polynomial.X + Polynomial.C c : Polynomial ℝ)) ∧
    (∀ c : ℝ, Irreducible (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℝ) ↔ 0 < c) ∧
    (∀ c : ℂ, Irreducible (Polynomial.X + Polynomial.C c : Polynomial ℂ)) ∧
    (∀ c : ℂ, ¬ Irreducible (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℂ)) := by
  sorry

end OMA.S_mo_352518
