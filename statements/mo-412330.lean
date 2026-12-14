import Mathlib.Topology.NoetherianSpace

namespace OMA.S_mo_412330

open TopologicalSpace

/--
Conservativity of stalks of ind-constructible sheaves on Noetherian spaces
(`mo-412330`):

1. **Stalk-level finite-generation lifting (`†`)**:
   In a directed system `(M_i, ψ_{ij})` over a directed poset `I`, if `M_i`
   is finitely determined by a `Finset G` and every element of `M_i` vanishes
   in the filtered colimit, then a single transition map `ψ_{ij}` vanishes on
   all of `M_i`.
2. **Conservativity of stalks at all points (Main Question — Yes)**:
   Let `X` be a Noetherian topological space in which every nonempty
   irreducible closed subset has a generic point (as holds for every
   Noetherian scheme), and let `(F_i, φ_{ij})` be a directed system of
   stalk families on `X` satisfying finite generation at every stalk (`†`)
   and constructible spreading from generic points to nonempty open subsets
   (`‡`). If the filtered colimit stalk vanishes at every point `x : X`, then
   for every `i : I` there exists `j ≥ i` such that `φ_{ij} = 0` identically
   on `X` (so the colimit sheaf is zero).
3. **Failure for closed points alone (Reconciliation with Warning 2.3.4.10)**:
   There exists a nonempty Noetherian topological space `X` in which every
   nonempty irreducible closed subset has a generic point (modeling `Spec R`
   for a discrete valuation ring `R`) and a directed system `(F_i, φ_{ij})`
   satisfying both (`†`) and (`‡`) whose stalks vanish at every closed point
   of `X`, yet whose colimit is nonzero (at the generic point).
-/
theorem main :
    (∀ {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
        (M : I → Type*) [∀ i, Zero (M i)]
        (ψ : ∀ {i j : I}, i ≤ j → M i → M j),
        (∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (v : M i),
          ψ (hij.trans hjk) v = ψ hjk (ψ hij v)) →
        (∀ {i j : I} (hij : i ≤ j), ψ hij 0 = 0) →
        ∀ (i : I) (G : Finset (M i)),
          (∀ {j : I} (hij : i ≤ j), (∀ g ∈ G, ψ hij g = 0) → ∀ v : M i, ψ hij v = 0) →
          (∀ v : M i, ∃ j : I, ∃ hij : i ≤ j, ψ hij v = 0) →
          ∃ j : I, ∃ hij : i ≤ j, ∀ v : M i, ψ hij v = 0) ∧
    (∀ {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
        {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
        (F : I → X → Type*) [∀ i x, Zero (F i x)]
        (φ : ∀ {i j : I}, i ≤ j → ∀ x : X, F i x → F j x),
        (∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∃ η ∈ Z, closure ({η} : Set X) = Z) →
        (∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : X) (v : F i x),
          φ (hij.trans hjk) x v = φ hjk x (φ hij x v)) →
        (∀ {i j : I} (hij : i ≤ j) (x : X), φ hij x 0 = 0) →
        (∀ (i : I) (x : X), ∃ G : Finset (F i x),
          ∀ {j : I} (hij : i ≤ j), (∀ g ∈ G, φ hij x g = 0) → ∀ v : F i x, φ hij x v = 0) →
        (∀ {i j : I} (hij : i ≤ j) (Z : Set X) (η : X),
          IsClosed Z → IsIrreducible Z → η ∈ Z → closure ({η} : Set X) = Z →
          (∀ v : F i η, φ hij η v = 0) →
          ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ ∀ x ∈ Z ∩ U, ∀ v : F i x, φ hij x v = 0) →
        (∀ (x : X) (i : I) (v : F i x), ∃ j : I, ∃ hij : i ≤ j, φ hij x v = 0) →
        ∀ i : I, ∃ j : I, ∃ hij : i ≤ j, ∀ (x : X) (v : F i x), φ hij x v = 0) ∧
    (∃ (X : Type) (_ : TopologicalSpace X) (_ : NoetherianSpace X)
        (I : Type) (_ : Preorder I) (_ : IsDirected I (· ≤ ·))
        (F : I → X → Type) (_ : ∀ i x, Zero (F i x))
        (φ : ∀ {i j : I}, i ≤ j → ∀ x : X, F i x → F j x),
        (∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∃ η ∈ Z, closure ({η} : Set X) = Z) ∧
        (∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : X) (v : F i x),
          φ (hij.trans hjk) x v = φ hjk x (φ hij x v)) ∧
        (∀ {i j : I} (hij : i ≤ j) (x : X), φ hij x 0 = 0) ∧
        (∀ (i : I) (x : X), ∃ G : Finset (F i x),
          ∀ {j : I} (hij : i ≤ j), (∀ g ∈ G, φ hij x g = 0) → ∀ v : F i x, φ hij x v = 0) ∧
        (∀ {i j : I} (hij : i ≤ j) (Z : Set X) (η : X),
          IsClosed Z → IsIrreducible Z → η ∈ Z → closure ({η} : Set X) = Z →
          (∀ v : F i η, φ hij η v = 0) →
          ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ ∀ x ∈ Z ∩ U, ∀ v : F i x, φ hij x v = 0) ∧
        (∀ x : X, IsClosed ({x} : Set X) → ∀ (i : I) (v : F i x), v = 0) ∧
        (∃ (η : X) (i : I) (v : F i η), ∀ (j : I) (hij : i ≤ j), φ hij η v ≠ 0)) := by
  sorry

end OMA.S_mo_412330
