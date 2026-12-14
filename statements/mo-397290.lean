import Mathlib.Data.Set.Lattice
import Mathlib.Data.Finset.Image

/-! # What is the strongest nerve lemma? (combinatorial nerve and refinement functoriality)
Source: https://mathoverflow.net/questions/397290
Credit: @yhay81

For a family of subsets `U : I → Set X` of a space `X`, the nerve `nerve U` is
the collection of finite subsets `s : Finset I` whose finite intersection
`⋂ i ∈ s, U i` is nonempty.

We formalize the two foundational combinatorial properties of the nerve:
1. Downward closure (abstract simplicial complex property): if `t ⊆ s` and
   `s ∈ nerve U`, then `t ∈ nerve U`.
2. Refinement functoriality (simplicial map): if a family `V : J → Set X`
   refines `U : I → Set X` via `r : J → I` (`∀ j, V j ⊆ U (r j)`), then
   `Finset.image r` maps every simplex `s ∈ nerve V` to a simplex in `nerve U`.
-/
namespace OMA.S_mo_397290

def nerve {X I : Type} (U : I → Set X) : Set (Finset I) :=
  {s : Finset I | (⋂ i ∈ s, U i).Nonempty}

theorem main :
    (∀ (X I : Type) (U : I → Set X) (s t : Finset I),
      t ⊆ s → s ∈ nerve U → t ∈ nerve U) ∧
    (∀ (X I J : Type) [DecidableEq I] (U : I → Set X) (V : J → Set X)
      (r : J → I), (∀ j : J, V j ⊆ U (r j)) →
      ∀ s : Finset J, s ∈ nerve V → Finset.image r s ∈ nerve U) := by
  sorry

end OMA.S_mo_397290
