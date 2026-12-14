import OMAStatements.S_mo_298336

/-!
# Special-case reduction of MathOverflow 298336 (fourth rational homology of PGL₂)

Credit: @bigdegenenergy

MathOverflow 298336 asks whether, for every field `F`, the diagonal torus inclusion
`Fˣ →* PGL₂(F)` induces a surjection `H₄(Fˣ, ℚ) ⟶ H₄(PGL₂(F), ℚ)` on fourth group
homology with rational coefficients.

We split the problem according to the cardinality of the base field `F`:

* `H1` (provable finite-field special case): When `F` is a finite field, `PGL₂(F)` is a
  finite group, so its fourth rational homology `H₄(PGL₂(F), ℚ)` vanishes (`Limits.IsZero`),
  by Maschke-type group averaging on the bar complex `nerve (SingleObj (PGL₂ F))`. Any
  morphism in `ModuleCat ℚ` into a zero object is surjective (every element of the codomain
  equals `0`, the image of `0`), yielding surjectivity of the diagonal torus map for all
  finite fields.
* `H2` (complementary open infinite-field remainder): When `F` is an infinite field,
  `H₄(PGL₂(F), ℚ)` is in general nontrivial, and surjectivity of the map induced by the
  diagonal torus remains open (contingent on Suslin's injectivity conjecture in degree 4
  and Goncharov's motivic cohomology conjectures in weights 2 and 3).
-/

open CategoryTheory

namespace OMA.R_mo_298336_R1

/-- Over every finite field `F`, the fourth rational homology of `PGL₂(F)` is a zero object
in `ModuleCat ℚ`. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Finite F],
    Limits.IsZero
      ((nerve (SingleObj (OMA.S_mo_298336.PGL₂ F))).homology (ModuleCat.of ℚ ℚ) 4)

/-- Over every infinite field `F`, the diagonal torus inclusion `Fˣ →* PGL₂(F)` induces a
surjection on fourth rational homology. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Infinite F],
    Function.Surjective
      (SSet.homologyMap
        (nerveMap (SingleObj.mapHom Fˣ (OMA.S_mo_298336.PGL₂ F)
          (OMA.S_mo_298336.diagonalInclusion F)))
        (ModuleCat.of ℚ ℚ) 4)

/-- Every element of a zero object in `ModuleCat ℚ` is equal to `0`. -/
lemma eq_zero_of_isZero {N : ModuleCat ℚ} (hN : Limits.IsZero N) (y : N) : y = 0 := by
  haveI : Subsingleton N := ModuleCat.subsingleton_of_isZero hN
  exact Subsingleton.elim y 0

/-- Any morphism in `ModuleCat ℚ` whose codomain is a zero object is surjective, since `0`
maps to `0` and every element of the codomain equals `0`. -/
lemma surjective_of_isZero_codomain {M N : ModuleCat ℚ} (f : M ⟶ N)
    (hN : Limits.IsZero N) : Function.Surjective f := by
  intro y
  refine ⟨0, ?_⟩
  rw [map_zero, eq_zero_of_isZero hN y]

/-- Assuming `H1`, the diagonal torus inclusion induces a surjection on fourth rational
homology over every finite field `F`. -/
lemma surjective_diagonalInclusion_of_finite (h1 : H1) (F : Type) [Field F] [Finite F] :
    Function.Surjective
      (SSet.homologyMap
        (nerveMap (SingleObj.mapHom Fˣ (OMA.S_mo_298336.PGL₂ F)
          (OMA.S_mo_298336.diagonalInclusion F)))
        (ModuleCat.of ℚ ℚ) 4) :=
  surjective_of_isZero_codomain _ (h1 F)

theorem main : H1 → H2 → type_of% @OMA.S_mo_298336.main := by
  intro h1 h2 F _
  rcases finite_or_infinite F with hF | hF
  · exact surjective_diagonalInclusion_of_finite h1 F
  · exact h2 F

end OMA.R_mo_298336_R1
