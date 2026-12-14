import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.Ideal.Operations

/-!
# Local monogenicity by Nakayama's lemma

Source: https://mathoverflow.net/questions/222839 (comment on the unanswered question).
Credit: @yhay81

In the comments on the question, the commenter deduces that a coherent sheaf is locally
monogenic by Nakayama's lemma from a single generator modulo the maximal ideal of the local
ring. This statement formalizes that commutative-algebra fact: for any commutative local ring
`R` with maximal ideal `m = IsLocalRing.maximalIdeal R`, any finitely generated `R`-module `M`,
and any `x : M`, if `Submodule.span R {x} ⊔ (m • ⊤) = ⊤`, then `Submodule.span R {x} = ⊤`.

Not stated here: flat Cohen–Macaulay morphisms, the relative dualizing sheaf $\omega_{X/Y}$,
or local freeness of $f_* \omega_{X/Y}$.
-/

namespace OMA.S_mo_222839

open scoped Pointwise

/-- Over a commutative local ring `R`, if an element `x` of a finitely generated `R`-module `M`
generates `M` modulo `m • ⊤`, then `x` generates `M`. -/
theorem main :
    ∀ (R M : Type) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
      [Module.Finite R M] (x : M),
      Submodule.span R {x} ⊔ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) = ⊤ →
        Submodule.span R {x} = ⊤ := by
  sorry

end OMA.S_mo_222839
