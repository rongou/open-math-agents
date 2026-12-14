import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Non-integrality of proper overrings of integrally closed domains and non-faithful flatness when PB = B

Source: https://mathoverflow.net/questions/200140 (comment on the unanswered question).
Credit: @yhay81

In the first comment on the question, the commenter constructs a subalgebra $B$ between a
Dedekind domain $A$ and its fraction field and justifies two claims:
1. $B$ is not integral over $A$, because $A$ is integrally closed and $B$ is a strictly larger
   subalgebra inside the fraction field $K$ of $A$;
2. $B$ is not faithfully flat over $A$, because $PB = B$ for a proper (prime) ideal $P$ of $A$.

Both general commutative-algebra facts are stated here.

Not stated here: the existence of a finite-type overring $B = \bigcap_{Q \neq P} A_Q$ of a
Dedekind domain with non-torsion class group, or the going-down factorization question.
-/

namespace OMA.S_mo_200140

/-- A proper `A`-subalgebra of the fraction field of an integrally closed domain `A` is not
integral over `A`, and an `A`-algebra `B` in which a proper ideal `P` expands to `⊤` is not
faithfully flat over `A`. -/
theorem main :
    (∀ (A K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
        [Field K] [Algebra A K] [IsFractionRing A K] (B : Subalgebra A K),
      B ≠ ⊥ → ¬ Algebra.IsIntegral A B) ∧
    (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (P : Ideal A),
      P ≠ ⊤ → Ideal.map (algebraMap A B) P = ⊤ → ¬ Module.FaithfullyFlat A B) := by
  sorry

end OMA.S_mo_200140
