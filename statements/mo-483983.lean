import Mathlib

/-!
# Forcing equivalence and equal generic extensions

Source: https://mathoverflow.net/questions/483983
Credit: @bufoproover

Two forcing notions are forcing equivalent if their complete Boolean algebras of
regular opens of their separative quotients are isomorphic. They are almost
equivalent if each forcing has a name which it forces to be a generic filter for
the other forcing and to generate the same extension of the ground universe as
its own canonical generic filter. Must two almost-equivalent forcing notions be
forcing equivalent to lottery sums with the same forcing-equivalence types of
summands? Each summand on either side must have a match on the other side, but
multiplicities need not agree. The answer is negative. ([mathoverflow.net](https://mathoverflow.net/questions/483983/forcing-equivalence-and-equal-generic-extensions))

The statement uses nontrivial complete Boolean algebras A and B for the Boolean
completions, with zero excluded from the forcing conditions. In the direction
from B-forcing to A-forcing, the name for an A-generic ultrafilter is coded by
the Boolean truth values h(a) of membership. Forced genericity is precisely
preservation of arbitrary joins and meets by h; injectivity is not required.
The named ultrafilter already belongs to the B-extension, so equality of
extensions says that the canonical B-generic ultrafilter belongs to the
extension by the named A-generic ultrafilter. A name for this subset of B
in A-forcing is coded by a ground-universe function r : B → A. The meet
over b asserts agreement of the two membership values for every b, and the
join over r asserts the forced existence of such a name, not the existence
of a single name that must work in every extension. ([jstor.org](https://www.jstor.org/stable/20115131))

A lottery-sum decomposition up to forcing equivalence is represented by a
maximal antichain of nonzero elements, with compatibility meaning non-disjointness.
The Boolean completion of the summand at a is the principal ideal Set.Iic a.
An order isomorphism between principal ideals preserves their complete Boolean
algebra structure. ([karagila.org](https://karagila.org/files/Forcing-2023.pdf))
-/

namespace OMA.S_mo_483983

abbrev NonzeroConditions (A : Type*) [Bot A] :=
  {a : A // a ≠ ⊥}

def IsLotteryAntichain {A : Type*} [CompleteBooleanAlgebra A]
    (s : Set (NonzeroConditions A)) : Prop :=
  IsMaxAntichain
    (fun a b : NonzeroConditions A => ¬ Disjoint (a : A) (b : A)) s

def ForcesSameExtension (A : Type*) (B : Type*)
    [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B] : Prop :=
  ∃ h : CompleteLatticeHom A B,
    (⨆ r : B → A, ⨅ b : B, bihimp (h (r b)) b) = ⊤

theorem main :
    ¬ (∀ (A : Type*) (B : Type*)
      [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
      [Nontrivial A] [Nontrivial B],
      ForcesSameExtension A B → ForcesSameExtension B A →
        ∃ (s : Set (NonzeroConditions A)) (t : Set (NonzeroConditions B)),
          IsLotteryAntichain s ∧ IsLotteryAntichain t ∧
          (∀ a ∈ s, ∃ b ∈ t, Nonempty (Set.Iic (a : A) ≃o Set.Iic (b : B))) ∧
          (∀ b ∈ t, ∃ a ∈ s, Nonempty (Set.Iic (a : A) ≃o Set.Iic (b : B)))) := by
  sorry

end OMA.S_mo_483983
