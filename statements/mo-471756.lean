import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# What algebras generate polynomial count varieties as their representation spaces?

Source: https://mathoverflow.net/questions/471756 (question body: the Feit–Fine theorem that the
number of commuting pairs of `n × n` matrices over a finite field `𝔽_q` is a polynomial in `q`).
Credit: @yhay81

In the `2 × 2` case, for any finite field `F` with `q := Fintype.card F`, we state the exact
Feit–Fine count of commuting pairs of `2 × 2` matrices over `F`:
`Fintype.card {p : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F // p.1 * p.2 = p.2 * p.1} = q ^ 6 + q ^ 5 - q ^ 3`
(stated using `Nat.card` so no `DecidableEq` instance needs to be threaded through `main`).

Not stated here: the general `n × n` Feit–Fine generating function, Koszul duality, or Manin
endomorphism algebras.
-/

namespace OMA.S_mo_471756

theorem main :
    ∀ (F : Type) [Field F] [Fintype F],
      Nat.card {p : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F // p.1 * p.2 = p.2 * p.1} =
        (Fintype.card F) ^ 6 + (Fintype.card F) ^ 5 - (Fintype.card F) ^ 3 := by
  sorry

end OMA.S_mo_471756
