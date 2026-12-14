import Mathlib

/-!
# Irreducibility of Białynicki-Birula cells
Source: https://mathoverflow.net/questions/472522

Characterization of the proposed disjoint split: it occurs exactly for a
partition of the fixed component itself, so is impossible for two nonempty
closed subvarieties. We work in the complex topology. Only fixedness on Y,
uniqueness of limits, and connectedness are needed; `orbit t x` represents
the action at nonzero t, and its value at zero is irrelevant.
-/

namespace OMA.S_mo_472522

open Set Filter Topology

def plus {X : Type*} [TopologicalSpace X] (orbit : ℂ → X → X) (S : Set X) : Set X :=
  {x | ∃ y ∈ S, Tendsto (fun t => orbit t x) (𝓝[≠] (0 : ℂ)) (𝓝 y)}

theorem main : ∀ {X : Type*} [TopologicalSpace X] [T2Space X]
    (orbit : ℂ → X → X) (Y : Set X), IsConnected Y →
    (∀ x ∈ Y, ∀ t ≠ (0 : ℂ), orbit t x = x) →
    ∀ (A B : Set Y),
    let split := plus orbit Y = plus orbit (Subtype.val '' A) ∪ plus orbit (Subtype.val '' B) ∧
       Disjoint (plus orbit (Subtype.val '' A)) (plus orbit (Subtype.val '' B))
    (split ↔ A ∪ B = univ ∧ Disjoint A B) ∧
    (IsClosed A → IsClosed B → A.Nonempty → B.Nonempty → ¬ split) := by
  sorry

end OMA.S_mo_472522
