import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Properties of subnumerousity and strict subnumerousity of sets

Source: https://mathoverflow.net/questions/374779 (question body).
Credit: @yhay81

The question defines a set `x` to be subnumerous to `y` when there exists an injection
`x ↪ y`, and strictly subnumerous when there exists an injection `x ↪ y` with no
bijection `x ≃ y`.

Here we formalize the fundamental properties of these relations for arbitrary types
`α β : Type`:
1. Cantor-Schröder-Bernstein: `α` and `β` are mutually subnumerous if and only if they
   are in bijection (`Nonempty (α ↪ β) ∧ Nonempty (β ↪ α) ↔ Nonempty (α ≃ β)`).
2. Cantor's theorem: every type `α` is strictly subnumerous to `Set α`
   (`Nonempty (α ↪ Set α) ∧ IsEmpty (α ≃ Set α)`).
3. Strict subnumerousity is irreflexive and asymmetric.

Not stated here: the main set-theoretic question asking whether the existence of an
injection `x ↪ H_x` into the set of hereditarily strictly subnumerous sets is equivalent
to the Axiom of Choice over ZF.
-/

namespace OMA.S_mo_374779

/-- `α` is subnumerous to `β`: there exists an injection `α ↪ β`. -/
def Subnumerous (α β : Type) : Prop :=
  Nonempty (α ↪ β)

/-- `α` is strictly subnumerous to `β`: there is an injection `α ↪ β` and no bijection `α ≃ β`. -/
def StrictlySubnumerous (α β : Type) : Prop :=
  Nonempty (α ↪ β) ∧ IsEmpty (α ≃ β)

theorem main :
    (∀ (α β : Type), Subnumerous α β ∧ Subnumerous β α ↔ Nonempty (α ≃ β)) ∧
    (∀ (α : Type), StrictlySubnumerous α (Set α)) ∧
    (∀ (α : Type), ¬ StrictlySubnumerous α α) ∧
    (∀ (α β : Type), StrictlySubnumerous α β → ¬ StrictlySubnumerous β α) := by
  sorry

end OMA.S_mo_374779
