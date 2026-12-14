import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Ideal.Operations

/-!
# Nilpotent ideals versus elementwise nilpotent ideals

Source: https://mathoverflow.net/questions/511413, question body.

In the question's discussion of closed immersions defined by an ideal sheaf `ℐ` on a scheme,
the author distinguishes between a nilpotent ideal (`ℐ^N = 0` for some `N`) and an elementwise
nilpotent ideal (every element is nilpotent), noting that these are equivalent under Noetherian
hypotheses, but not in general.

We formalize the affine/ring-theoretic content of this comparison:
1. For any Noetherian commutative ring `R` and ideal `I : Ideal R`, `I` is nilpotent
   (`∃ N : ℕ, I ^ N = ⊥`) if and only if every element `x ∈ I` is nilpotent (`IsNilpotent x`).
2. Without the Noetherian hypothesis, there exist a commutative ring `R` and an ideal
   `I : Ideal R` such that every `x ∈ I` is nilpotent, yet `I ^ N ≠ ⊥` for every `N : ℕ`.

Credit: @yhay81

Not stated here: Zariski-locally nilpotent ideal sheaves on non-Noetherian schemes and the
question's bibliographic query about page 52 of Rapoport-Zink's *Period Spaces for p-divisible
Groups*.
-/

namespace OMA.S_mo_511413

/-- In a Noetherian commutative ring, an ideal is nilpotent iff every element of it is nilpotent;
in general, there exists a commutative ring with an elementwise nilpotent non-nilpotent ideal. -/
theorem main :
    (∀ {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R),
      (∃ N : ℕ, I ^ N = ⊥) ↔ ∀ x ∈ I, IsNilpotent x) ∧
    (∃ (R : Type) (_ : CommRing R) (I : Ideal R),
      (∀ x ∈ I, IsNilpotent x) ∧ ∀ N : ℕ, I ^ N ≠ ⊥) := by
  sorry

end OMA.S_mo_511413
