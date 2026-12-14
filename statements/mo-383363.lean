import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Failure of completion to commute with localization (k[[x]][y, y⁻¹] vs (k[y, y⁻¹])[[x]])

Source: https://mathoverflow.net/questions/383363
Credit: @yhay81

The question asks whether the colimit of nilpotent thickenings of a closed
subscheme `Z ⊆ X` is given by `Spec(Â)` on affine charts. As pointed out in
Piotr Achinger's comment, the answer is negative because adic completion does
not commute with localization: `Â[1/f] ≠ (A[1/f])^`.

Taking `A = k[x, y]`, `I = (x)`, and `f = y`, we model `k[[x]][y, y⁻¹]` as
`LaurentPolynomial (PowerSeries k)` and `(k[y, y⁻¹])[[x]]` as
`PowerSeries (LaurentPolynomial k)`, with the canonical comparison map
`canonicalMap k : LaurentPolynomial (PowerSeries k) → PowerSeries (LaurentPolynomial k)`
collecting the coefficient of `x^n` in each term `a_m(x) y^m` into the
Laurent polynomial `∑_m coeff_n(a_m) y^m`.

We state the claim that there exists a nontrivial commutative ring `k` for
which `canonicalMap k` is surjective, and disprove it (`OMA.disproof`) using
the power series `∑_{n ≥ 0} y^{-n} x^n`, which has unbounded negative
`y`-degrees and therefore cannot lie in the image of `canonicalMap k`.
-/

namespace OMA.S_mo_383363

/-- The canonical comparison map `k[[x]][y, y⁻¹] → (k[y, y⁻¹])[[x]]`,
sending `∑_m a_m(x) y^m` to `∑_{n ≥ 0} (∑_m coeff_n(a_m) y^m) x^n`. -/
noncomputable def canonicalMap (k : Type) [CommRing k]
    (f : LaurentPolynomial (PowerSeries k)) : PowerSeries (LaurentPolynomial k) :=
  PowerSeries.mk fun n =>
    AddMonoidAlgebra.ofCoeff
      (Finsupp.mapRange (PowerSeries.coeff (R := k) n) (map_zero _) f.coeff)

theorem main :
    ∃ (k : Type) (_ : CommRing k) (_ : Nontrivial k),
      Function.Surjective (canonicalMap k) := by
  sorry

end OMA.S_mo_383363
