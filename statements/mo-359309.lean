import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option

/-!
# Number of squares in a finite field of odd order and in P¹(F)

Source: https://mathoverflow.net/questions/359309 (question body, Edit 1:
"For instance, the number of squares in P¹ is (q-1)/2 + 2").

For a finite field `F` of odd cardinality (`Odd (Fintype.card F)`), we model
`ℙ¹(F)` as `Option F` (with `none` representing `∞` and squaring sending
`none ↦ none`, `some x ↦ some (x ^ 2)`). We prove:
1. the number of nonzero squares in `F` is `(Fintype.card F - 1) / 2`;
2. the number of squares in `F` is `(Fintype.card F + 1) / 2`;
3. the number of squares in `Option F` (`ℙ¹(F)`) is `(Fintype.card F - 1) / 2 + 2`.

Credit: @yhay81

Not stated: constructing an étale `ℚ_ℓ`-sheaf counting image points via the
Grothendieck-Lefschetz trace formula, or `ℓ^n`-th powers in `𝔽_{q^r}`.
-/

namespace OMA.S_mo_359309

/-- Over a finite field `F` of odd cardinality `q`, there are `(q - 1) / 2`
nonzero squares in `F`, `(q + 1) / 2` squares in `F`, and `(q - 1) / 2 + 2`
squares in `ℙ¹(F) = Option F`. -/
theorem main :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Odd (Fintype.card F) →
      let squaresF : Finset F := Finset.univ.image (fun x : F => x ^ 2)
      let squaresP1 : Finset (Option F) :=
        Finset.univ.image (Option.map (fun x : F => x ^ 2))
      (squaresF.erase 0).card = (Fintype.card F - 1) / 2 ∧
      squaresF.card = (Fintype.card F + 1) / 2 ∧
      squaresP1.card = (Fintype.card F - 1) / 2 + 2 := by
  sorry

end OMA.S_mo_359309
