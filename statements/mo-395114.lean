import Mathlib.Topology.GDelta.Basic

/-!
# Sets with the Baire property form a σ-algebra containing all open sets

Source: https://mathoverflow.net/questions/395114, question body ("A set $A \subseteq \omega^\omega$
has the Baire property iff it is equal to an open set modulo the meagre ideal.").

In Mathlib, the co-meagre filter on a topological space `X` is `residual X`, so a subset
`A : Set X` is equal to an open set `U` modulo a meagre set iff `(symmDiff A U)ᶜ ∈ residual X`.
We formalize that for every topological space `X`, the collection of sets with the Baire
property contains all open sets and is closed under complements and countable unions (hence
forms a σ-algebra).

Credit: @yhay81

Not stated here: the main set-theoretic question on the consistency of `ZF` with all sets of
reals having the Ramsey property and a set without the Baire property.
-/

namespace OMA.S_mo_395114

def HasBaireProperty {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ (symmDiff A U)ᶜ ∈ residual X

theorem main :
    ∀ (X : Type) [TopologicalSpace X],
      (∀ U : Set X, IsOpen U → HasBaireProperty U) ∧
      (∀ A : Set X, HasBaireProperty A → HasBaireProperty Aᶜ) ∧
      (∀ A : ℕ → Set X, (∀ n, HasBaireProperty (A n)) → HasBaireProperty (⋃ n, A n)) := by
  sorry

end OMA.S_mo_395114
