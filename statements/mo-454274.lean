import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finite.Defs

/-!
# Possible questions about the Tate-Shafarevich subgroup of a Galois hypercohomology group?

Source: https://mathoverflow.net/questions/454274 (question body, Q3 / A3 for `n = 2`).
Credit: @yhay81

In Q3/A3 of the question, the author asks whether a nonzero finite subgroup `Sha^n ⊂ H^n`
can be a direct factor of the abelian group `H^n`, and states that for `n = 2` the answer
is never, because there is a divisible subgroup `D ⊆ H^2` containing `Sha^2`.

We state this general abelian-group fact: if `S` is a finite nontrivial subgroup of an
additive abelian group `H` contained in a divisible subgroup `D ≤ H` (meaning every element
of `D` is divisible in `D` by every nonzero natural number), then `S` is not a direct
summand of `H` — neither via an additive retraction `r : H →+ S` nor via a complementary
subgroup `K : AddSubgroup H` with `S ⊓ K = ⊥` and `S ⊔ K = ⊤`.

Not stated here: the open-ended question asking for further reasonable questions about the
pair `(Sha^n, H^n)` for connected reductive groups over number fields.
-/

namespace OMA.S_mo_454274

/-- A finite nontrivial subgroup `S` of an abelian group `H` contained in a divisible
subgroup `D ≤ H` admits neither an additive retraction `H →+ S` nor a complementary
subgroup `K ≤ H`. -/
theorem main :
    ∀ (H : Type) [AddCommGroup H] (S D : AddSubgroup H),
      Finite S → Nontrivial S → S ≤ D →
      (∀ d ∈ D, ∀ n : ℕ, n ≠ 0 → ∃ d' ∈ D, n • d' = d) →
      (¬ ∃ r : H →+ S, ∀ s : S, r s.val = s) ∧
      (¬ ∃ K : AddSubgroup H, S ⊓ K = ⊥ ∧ S ⊔ K = ⊤) := by
  sorry

end OMA.S_mo_454274
