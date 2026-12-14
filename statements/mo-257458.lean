import Mathlib.Algebra.Polynomial.Laurent

/-!
# Characterization of intervals `[i, j]` for which truncation preserves unital associative ring structures

Source: https://mathoverflow.net/questions/257458

Credit: @yhay81

The question asks for which intervals `[i, j]` the truncation functor `X_{[i, j]}` takes
ring spectra to ring spectra. As explained in Tyler Lawson's comment, on the level of
`ℤ`-graded homotopy rings (tested on the universal graded ring `ℤ[t, t⁻¹]` with a unit
in degree `1` and inverse in degree `-1`), the interval `[i, j]` (with `i ≤ j`) preserves
unital associative ring structure under degree truncation if and only if `0 ∈ [i, j]` and
`0` is one of the endpoints, i.e., `(i = 0 ∧ 0 ≤ j) ∨ (i ≤ 0 ∧ j = 0)`:
- If `0 ∉ [i, j]`, the truncated multiplication has no two-sided unit.
- If `i < 0 < j`, truncated multiplication on `ℤ[t, t⁻¹]_{[i, j]}` fails associativity:
  `(t⁻¹ · t) · t^j = t^j ≠ 0 = t⁻¹ · (t · t^j)`.
- If `i = 0 ≤ j` or `i ≤ 0 = j`, truncated multiplication on `ℤ[t, t⁻¹]_{[i, j]}` is
  associative with unit `1 = t^0`.
-/

namespace OMA.S_mo_257458

open LaurentPolynomial

/-- Degree truncation of a Laurent polynomial to the integer interval `[i, j]`. -/
noncomputable def degTrunc (i j : ℤ) (p : ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  ∑ n ∈ p.coeff.support.filter (fun n => i ≤ n ∧ n ≤ j), C (p.coeff n) * T n

/-- The truncated multiplication `p ⋆ q := degTrunc i j (p * q)` on `ℤ[T;T⁻¹]_{[i, j]}`. -/
noncomputable def truncMul (i j : ℤ) (p q : ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  degTrunc i j (p * q)

/-- Submodule of Laurent polynomials supported in `[i, j]`. -/
def InRange (i j : ℤ) (p : ℤ[T;T⁻¹]) : Prop :=
  ∀ n : ℤ, p.coeff n ≠ 0 → i ≤ n ∧ n ≤ j

theorem main :
    ∀ (i j : ℤ), i ≤ j →
      (((∀ a b c : ℤ[T;T⁻¹], InRange i j a → InRange i j b → InRange i j c →
          truncMul i j (truncMul i j a b) c = truncMul i j a (truncMul i j b c)) ∧
        ∃ u : ℤ[T;T⁻¹], InRange i j u ∧ ∀ a : ℤ[T;T⁻¹], InRange i j a → truncMul i j u a = a) ↔
      (i = 0 ∧ 0 ≤ j) ∨ (i ≤ 0 ∧ j = 0)) := by
  sorry

end OMA.S_mo_257458
