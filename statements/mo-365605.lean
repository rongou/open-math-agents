import Mathlib.Topology.LocallyConstant.Basic

/-!
# Locally constant functions are constant on connected components and on a nonempty open set

Source: https://mathoverflow.net/questions/365605 (question body).

In discussing how to find a nonempty open substack `U` on which a finite étale covering has
constant degree, the question remarks that when the degree is a locally constant function,
producing a nonempty open set where it is constant is immediate. We state the topological facts
underlying this remark for any topological space `X`, type `Y`, and locally constant function
`f : X → Y`:
(1) `f` is constant on every preconnected subset `s ⊆ X` (and in particular on every connected
component `connectedComponent x`);
(2) whenever `X` is nonempty, there exists a nonempty open subset `U ⊆ X` on which `f` is
constant.

Credit: @yhay81

Not stated here: the existence of a nonempty open substack `U ⊆ 𝒳` and a finite étale morphism
of constant degree `X → U` for a general quasi-separated Deligne–Mumford stack `𝒳`.
-/

namespace OMA.S_mo_365605

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] (f : X → Y),
      IsLocallyConstant f →
      (∀ (s : Set X), IsPreconnected s → ∀ x ∈ s, ∀ y ∈ s, f x = f y) ∧
      (∀ x : X, ∀ y ∈ connectedComponent x, f y = f x) ∧
      (Nonempty X → ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, f x = f y) := by
  sorry

end OMA.S_mo_365605
