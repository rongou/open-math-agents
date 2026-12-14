import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Semisimple Commutative Algebras and Nilpotent Elements

Source: https://mathoverflow.net/questions/98068

Comments 4 and 5 state that a finite-dimensional commutative algebra over a field
is non-semisimple if and only if it contains a nonzero nilpotent element (equivalently,
it is semisimple if and only if it is reduced).

Calling a commutative ring `R` semisimple when every ideal `I : Ideal R` is a direct
summand (`∃ J : Ideal R, I ⊓ J = ⊥ ∧ I ⊔ J = ⊤`), we prove:
1. Every semisimple commutative ring `R` is reduced (`IsReduced R`).
2. For any field `k` and finite-dimensional commutative `k`-algebra `R`, `R` is
   semisimple if and only if `R` is reduced (`IsReduced R`).

Credit: @yhay81
-/

namespace OMA.S_mo_98068

/-- A commutative ring `R` is semisimple if every ideal has a complementary ideal. -/
def IsSemisimpleRing (R : Type) [CommRing R] : Prop :=
  ∀ I : Ideal R, ∃ J : Ideal R, I ⊓ J = ⊥ ∧ I ⊔ J = ⊤

theorem main :
    (∀ (R : Type) [CommRing R], IsSemisimpleRing R → IsReduced R) ∧
    (∀ (k R : Type) [Field k] [CommRing R] [Algebra k R] [Module.Finite k R],
      IsSemisimpleRing R ↔ IsReduced R) := by
  sorry

end OMA.S_mo_98068
