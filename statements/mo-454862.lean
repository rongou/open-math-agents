import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Reconstruction of commutative differential graded algebras

Source: https://mathoverflow.net/questions/454862 (comment by Qiaochu Yuan on unanswered question).
Credit: @yhay81

In the discussion of whether derived Morita equivalence can produce non-isomorphic commutative
dg-algebras, Qiaochu Yuan remarks that ordinary commutative rings (or commutative `k`-algebras)
are Morita equivalent if and only if they are isomorphic, because the module category determines
the center of a ring (as the endomorphism ring of the identity functor).

We state this theorem for commutative rings `R` and `S` (in `Type`): their categories of modules
`ModuleCat.{0} R` and `ModuleCat.{0} S` are equivalent if and only if `R` and `S` are
ring-isomorphic (`R ≃+* S`).

Not stated here: commutative differential graded algebras, dg-categories, `E_∞`-ring spectra,
or the open reconstruction question for connective cdgas.
-/

namespace OMA.S_mo_454862

open CategoryTheory

/-- Two commutative rings `R` and `S` are Morita equivalent (`ModuleCat.{0} R ≌ ModuleCat.{0} S`)
if and only if they are ring-isomorphic (`R ≃+* S`). -/
theorem main :
    ∀ (R S : Type) [CommRing R] [CommRing S],
      Nonempty (ModuleCat.{0} R ≌ ModuleCat.{0} S) ↔ Nonempty (R ≃+* S) := by
  sorry

end OMA.S_mo_454862
