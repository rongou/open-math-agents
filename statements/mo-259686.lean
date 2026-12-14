import Mathlib.Logic.Function.Basic

/-!
# Connected objects in `Type` are precisely the singletons

Source: https://mathoverflow.net/questions/259686, question body ("An object $X \in C$ is
called connected if the functor $\mathrm{Hom}(X, -) : C \to \mathrm{Set}$ preserves
coproducts. ... The connected objects of $\mathrm{Fam}(C)$ are precisely the singleton
families, i.e. pairs $(X, F)$ where $X$ is a one-element set.").

In `Type` (which is `Fam(1)`), coproducts are dependent sums `Σ i : ι, Y i`, and
`Hom(X, -)` preserving coproducts means that for every index type `ι : Type` and family
`Y : ι → Type`, the canonical map `(Σ i : ι, (X → Y i)) → (X → Σ i : ι, Y i)` sending
`⟨i, f⟩ ↦ (fun x => ⟨i, f x⟩)` is bijective. We state that a type `X : Type` has this
property if and only if `Nonempty X ∧ Subsingleton X` (i.e. `X` is a singleton).

Credit: @yhay81

Not stated here: connected objects in `Fam(C)` for general extensive categories `C` or
`(∞, 1)`-categories.
-/

namespace OMA.S_mo_259686

theorem main :
    ∀ X : Type,
      (∀ (ι : Type) (Y : ι → Type),
        Function.Bijective (fun (p : Σ i : ι, (X → Y i)) => fun x : X => (⟨p.1, p.2 x⟩ : Σ i : ι, Y i))) ↔
      (Nonempty X ∧ Subsingleton X) := by
  sorry

end OMA.S_mo_259686
