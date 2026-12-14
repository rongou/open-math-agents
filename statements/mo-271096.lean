import Mathlib
/-! # What does the localic reflection of a classifying topos classify?
https://mathoverflow.net/questions/271096

Take the geometric syntactic site (C,J) of the given theory. From this syntax alone form the poset of J-ideals: sets of objects closed under precomposition and the covering-sieve rule. Use a propositional letter for each ideal and impose its finite-meet and arbitrary-join tables. The identification below with the subterminal sheaves proves that the resulting propositional theory presents the desired locale. Subterminals are represented as subsheaves of the constant singleton.
-/
namespace OMA.S_mo_271096
open CategoryTheory Opposite
universe u v
variable {C : Type u} [Category.{v, u} C]
abbrev Ideals (J : GrothendieckTopology C) := {I : Set C // (∀ {X Y : C}, (Y ⟶ X) → X ∈ I → Y ∈ I) ∧ ∀ (X : C) (S : Sieve X), S ∈ J X → (∀ {Y} (f : Y ⟶ X), S f → Y ∈ I) → X ∈ I}
abbrev OneP (C : Type u) [Category.{v, u} C] := (Functor.const Cᵒᵖ).obj PUnit.{1}
abbrev SubOne (J : GrothendieckTopology C) := {F : Subfunctor (OneP C) // Presieve.IsSheaf J F.toFunctor}
theorem main : ∀ (C : Type u) [Category.{v, u} C] (J : GrothendieckTopology C), Nonempty (Ideals J ≃o SubOne J) := by sorry
end OMA.S_mo_271096
