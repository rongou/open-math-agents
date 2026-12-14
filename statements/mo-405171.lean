import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# Power map surjectivity and Frobenius bijectivity over finite fields

Source: https://mathoverflow.net/questions/405171 (sixth comment on the question).

The question asks over which fields every smooth projective geometrically connected curve of
genus one has a rational point. The sixth comment notes that this holds for finite fields and
mentions the condition that every element has roots of arbitrary degree for infinite fields.

We formalize the exact criterion for when every element of a finite field `F` has a `d`-th root:
for `1 ≤ d`, the power map `x ↦ x ^ d` on `F` is surjective if and only if
`Nat.Coprime d (Fintype.card F - 1)`. In particular, when `F` has prime characteristic `p`, the
Frobenius map `x ↦ x ^ p` is bijective.

Conventions: `F` is a finite field (`[Field F] [Fintype F]`), `CharP F p` gives characteristic `p`,
and `Nat.Coprime` is coprimality in `ℕ`.

Credit: @yhay81

Not stated here: genus-one curves, `H¹(K, E)`, pseudo-algebraically closed fields, or the
necessary condition for infinite fields.
-/

namespace OMA.S_mo_405171

theorem main :
    ∀ (F : Type) [Field F] [Fintype F],
      (∀ d : ℕ, 1 ≤ d →
        (Function.Surjective (fun x : F => x ^ d) ↔ Nat.Coprime d (Fintype.card F - 1))) ∧
      (∀ (p : ℕ) [Fact p.Prime] [CharP F p],
        Function.Bijective (fun x : F => x ^ p)) := by
  sorry

end OMA.S_mo_405171
