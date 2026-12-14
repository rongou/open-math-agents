import Mathlib.Logic.Function.Basic

/-!
# The (Injective, Surjective) weak factorization system on Type (Set)

Source: https://mathoverflow.net/questions/331197 (question body).
Credit: @yhay81

The question recalls the axioms of a weak factorization system `(L, R)` in a category
(factorization of every morphism as `g ∘ h` with `h ∈ L`, `g ∈ R`, and mutual left/right
lifting properties) and cites the `(Mono, Epi)` factorization system on `Set`.

Here we formalize the `(Injective, Surjective)` weak factorization system on `Type`:
1. `i : A → B` is injective iff it has the left lifting property `HasLLP i p` against every
   surjective map `p : X → Y`.
2. `p : X → Y` is surjective iff every injective map `i : A → B` has the left lifting
   property `HasLLP i p` against `p`.
3. Every function `f : X → Y` factors as `p ∘ i` with `i` injective and `p` surjective.

Not stated here: weak factorization systems on the category of simplicial sets `sSet`.
-/

namespace OMA.S_mo_331197

/-- `i : A → B` has the left lifting property with respect to `p : X → Y`. -/
def HasLLP {A B X Y : Type} (i : A → B) (p : X → Y) : Prop :=
  ∀ (u : A → X) (v : B → Y), p ∘ u = v ∘ i → ∃ l : B → X, l ∘ i = u ∧ p ∘ l = v

theorem main :
    (∀ (A B : Type) (i : A → B),
      Function.Injective i ↔ ∀ (X Y : Type) (p : X → Y), Function.Surjective p → HasLLP i p) ∧
    (∀ (X Y : Type) (p : X → Y),
      Function.Surjective p ↔ ∀ (A B : Type) (i : A → B), Function.Injective i → HasLLP i p) ∧
    (∀ (X Y : Type) (f : X → Y),
      ∃ (Z : Type) (i : X → Z) (p : Z → Y),
        Function.Injective i ∧ Function.Surjective p ∧ p ∘ i = f) := by
  sorry

end OMA.S_mo_331197
