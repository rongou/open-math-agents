import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace OMA.S_mo_366685

open SimpleGraph

/-- A hyperplane of a matroid `M` is a maximal proper flat of `M`. -/
def IsHyperplane {α : Type*} (M : Matroid α) (H : Set α) : Prop :=
  M.IsFlat H ∧ H ≠ M.E ∧ ∀ F : Set α, M.IsFlat F → H ⊂ F → F = M.E

/-- The bipartite incidence graph between a ground set `E : Set α` and a family `ℱ : Set (Set α)`
of subsets of `α`, with an edge between `Sum.inl x` and `Sum.inr S` iff `x.1 ∈ S.1`. -/
def bipartiteIncidenceGraph {α : Type*} (E : Set α) (ℱ : Set (Set α)) :
    SimpleGraph (E ⊕ {S : Set α // S ∈ ℱ}) where
  Adj u v :=
    (∃ (x : E) (S : {S : Set α // S ∈ ℱ}), u = Sum.inl x ∧ v = Sum.inr S ∧ x.1 ∈ S.1) ∨
    (∃ (x : E) (S : {S : Set α // S ∈ ℱ}), v = Sum.inl x ∧ u = Sum.inr S ∧ x.1 ∈ S.1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨x, S, hu, hv, _⟩ | ⟨x, S, hv, hu, _⟩ <;>
    · rw [hu] at hv
      cases hv⟩

/-- Two bipartite incidence graphs are color-preserving isomorphic if they admit a `SimpleGraph.Iso`
mapping element-vertices (`Sum.inl`) to element-vertices and block-vertices (`Sum.inr`) to
block-vertices. -/
def ColorPreservingBipartiteIso {α β : Type*}
    (E₁ : Set α) (ℱ₁ : Set (Set α)) (E₂ : Set β) (ℱ₂ : Set (Set β)) : Prop :=
  ∃ φ : bipartiteIncidenceGraph E₁ ℱ₁ ≃g bipartiteIncidenceGraph E₂ ℱ₂,
    (∀ x : E₁, ∃ y : E₂, φ (Sum.inl x) = Sum.inl y) ∧
    (∀ S : {S : Set α // S ∈ ℱ₁}, ∃ T : {T : Set β // T ∈ ℱ₂}, φ (Sum.inr S) = Sum.inr T)

/-- Two matroids `M₁ : Matroid α` and `M₂ : Matroid β` are isomorphic if there is a bijection
between their ground sets preserving bases. -/
def IsMatroidIso {α β : Type*} (M₁ : Matroid α) (M₂ : Matroid β) : Prop :=
  ∃ e : M₁.E ≃ M₂.E,
    ∀ B : Set M₁.E, M₁.IsBase (Subtype.val '' B) ↔ M₂.IsBase (Subtype.val '' (e '' B))

/-- Formalization of MathOverflow 366685 (*The best way for obtaining the canonical label of a
matroid?*):
1. **Hyperplane–cocircuit duality**: for every matroid `M` and set `H`, `H` is a hyperplane of `M`
   iff `H ⊆ M.E` and `M.E \ H` is a circuit of the dual matroid `M✶`.
2. **Faithfulness of canonical-labeling bipartite incidence graphs**: for any two finite matroids
   `M₁ : Matroid α` and `M₂ : Matroid β`, matroid isomorphism is equivalent to color-preserving
   graph isomorphism of:
   - Mayhew–Royle's **hyperplane-element** bipartite graphs,
   - the **basis-element** bipartite graphs,
   - the **circuit-element** bipartite graphs, and
   - the **flat-element** bipartite graphs.
3. **Encoding-size separation**: on `Fin 5`, there exist finite matroids `M₁` (representing
   `U_{2,5}`) and `M₂` (its dual `U_{3,5}`) such that `M₁` has strictly fewer hyperplanes than
   bases and circuits (`5 < 10`), whereas `M₂` has strictly fewer circuits than bases and
   hyperplanes (`5 < 10`). -/
theorem main :
    (∀ {α : Type} (M : Matroid α) (H : Set α),
      IsHyperplane M H ↔ H ⊆ M.E ∧ M✶.IsCircuit (M.E \ H)) ∧
    (∀ {α β : Type} (M₁ : Matroid α) (M₂ : Matroid β) [M₁.Finite] [M₂.Finite],
      (IsMatroidIso M₁ M₂ ↔
        ColorPreservingBipartiteIso M₁.E {H | IsHyperplane M₁ H} M₂.E {H | IsHyperplane M₂ H}) ∧
      (IsMatroidIso M₁ M₂ ↔
        ColorPreservingBipartiteIso M₁.E {B | M₁.IsBase B} M₂.E {B | M₂.IsBase B}) ∧
      (IsMatroidIso M₁ M₂ ↔
        ColorPreservingBipartiteIso M₁.E {C | M₁.IsCircuit C} M₂.E {C | M₂.IsCircuit C}) ∧
      (IsMatroidIso M₁ M₂ ↔
        ColorPreservingBipartiteIso M₁.E {F | M₁.IsFlat F} M₂.E {F | M₂.IsFlat F})) ∧
    (∃ M₁ M₂ : Matroid (Fin 5),
      M₁.E = Set.univ ∧ M₂.E = Set.univ ∧ M₂ = M₁✶ ∧
      {H | IsHyperplane M₁ H}.ncard < {B | M₁.IsBase B}.ncard ∧
      {H | IsHyperplane M₁ H}.ncard < {C | M₁.IsCircuit C}.ncard ∧
      {C | M₂.IsCircuit C}.ncard < {B | M₂.IsBase B}.ncard ∧
      {C | M₂.IsCircuit C}.ncard < {H | IsHyperplane M₂ H}.ncard) := by
  sorry

end OMA.S_mo_366685
