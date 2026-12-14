import Mathlib

/-!
# Vaught conjecture for uncountable languages

Source: https://mathoverflow.net/questions/146261/vaught-conjecture-for-uncountable-languages
Credit: @Williamnowak

Question (user39869, MathOverflow 146261, 2013; CC BY-SA 3.0). Let `λ` be an uncountable
cardinal. Is the following version of Vaught's conjecture true: if `T` is a complete theory in a
language of size `λ`, and `T` has more than `λ` many non-isomorphic models of size `λ`, then `T`
has `2^λ` many non-isomorphic models of size `λ`?

`main` states that the answer is yes, for every uncountable cardinal `λ` (written `κ` below,
since `λ` is reserved in Lean). A disproof is an uncountable `κ`, a language of size `κ` and a
complete theory with more than `κ` but not `2^κ` isomorphism classes of models of size `κ`.
(An answer on the post sketches such an example under `2^ℵ₁ > 2^ℵ₀ > ℵ₂`, so the question may
be independent of ZFC; this file asserts neither answer as a theorem.)

Translation choices:
* "language of size `λ`" is `L.card = κ`, Mathlib's cardinality of the set of all function and
  relation symbols. For uncountable `κ` this agrees with the convention `|L| + ℵ₀`.
* "complete theory" is `T.IsComplete` (satisfiable, and every sentence or its negation is a
  consequence of `T`).
* "number of non-isomorphic models of size `λ`" is `numModelsOfCard T κ`: the cardinality of the
  set of isomorphism classes (`equivSetoid`, i.e. `L`-isomorphism) of models of `T` whose
  underlying set has cardinality `κ`. This follows the `numberOfCountableModels` definition of
  formal-conjectures' `Wikipedia/VaughtConjecture.lean`.
* Universes: the language's symbols, the models and `κ` all live in one universe `u`. Every
  model of size `κ` is isomorphic to one carried by a type in `Type u` (`κ : Cardinal.{u}`), so
  no isomorphism class is missed. The count lives in `Cardinal.{u+1}`, so `κ` and `2 ^ κ` are
  lifted for comparison.
* Scope: the post also asks a second, separate question (a "Morley theorem" variant with
  `λ⁺` in place of `λ`). Only the title question, the Vaught version, is formalized here.
-/

namespace OMA.S_mo_146261

open FirstOrder FirstOrder.Language Cardinal

universe u

/-- The number of models of `T` of cardinality `κ`, counted up to isomorphism. -/
noncomputable def numModelsOfCard {L : FirstOrder.Language.{u, u}} (T : L.Theory)
    (κ : Cardinal.{u}) : Cardinal.{u + 1} :=
  #(Quotient (Setoid.comap
    (fun M : {M : T.ModelType.{u, u, u} // #M.Carrier = κ} =>
      (CategoryTheory.Bundled.mk M.val.Carrier M.val.struc : CategoryTheory.Bundled L.Structure))
    equivSetoid))

/-- Vaught conjecture for uncountable languages (MathOverflow 146261): for every uncountable
cardinal `κ`, every complete theory `T` in a language of size `κ` with more than `κ`
non-isomorphic models of size `κ` has exactly `2 ^ κ` non-isomorphic models of size `κ`. -/
theorem main :
    ∀ (κ : Cardinal.{u}), ℵ₀ < κ →
      ∀ (L : FirstOrder.Language.{u, u}), L.card = κ →
        ∀ (T : L.Theory), T.IsComplete →
          Cardinal.lift.{u + 1} κ < numModelsOfCard T κ →
            numModelsOfCard T κ = Cardinal.lift.{u + 1} (2 ^ κ) := by
  sorry

end OMA.S_mo_146261
