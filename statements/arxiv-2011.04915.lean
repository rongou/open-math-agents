import Mathlib

/-!
# Additivity of inverse root power sums for disjoint graph unions

David Gamarnik, *Correlation Decay and the Absence of Zeros Property of
Partition Functions*, Section 4, equation (19), using equation (4).
https://arxiv.org/abs/2011.04915

The sum of inverse kth powers of the roots of the interpolated partition
polynomial, counted with multiplicity, is additive over disjoint unions.
Using polynomial vertex and edge weights includes both interpolations in
Section 2.2. Each undirected edge is listed once with its two endpoints.
-/

namespace OMA.S_arxiv_2011_04915

open scoped BigOperators Polynomial

structure Decoration (V E : Type*) (K : ℕ) where
  ends : E → V × V
  vertex : V → Fin K → ℂ[X]
  edge : E → Fin K → Fin K → ℂ[X]

def Decoration.IsSimple {V E : Type*} {K : ℕ} (G : Decoration V E K) : Prop :=
  (∀ e, (G.ends e).1 ≠ (G.ends e).2) ∧
    Function.Injective (fun e => Sym2.mk (G.ends e).1 (G.ends e).2)

def Decoration.disjointUnion {V W E F : Type*} {K : ℕ}
    (G : Decoration V E K) (H : Decoration W F K) : Decoration (V ⊕ W) (E ⊕ F) K where
  ends := Sum.elim (fun e => (Sum.inl (G.ends e).1, Sum.inl (G.ends e).2))
    (fun f => (Sum.inr (H.ends f).1, Sum.inr (H.ends f).2))
  vertex := Sum.elim G.vertex H.vertex
  edge := Sum.elim G.edge H.edge

noncomputable def Decoration.partition {V E : Type*} [Fintype V] [Fintype E] {K : ℕ}
    (G : Decoration V E K) : ℂ[X] := by
  classical
  exact ∑ φ : V → Fin K, (∏ v, G.vertex v (φ v)) *
    ∏ e, G.edge e (φ (G.ends e).1) (φ (G.ends e).2)

noncomputable def inverseRootSum (p : ℂ[X]) (k : ℕ) : ℂ :=
  (p.roots.map fun z => z⁻¹ ^ k).sum

theorem main :
    ∀ {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
      {K : ℕ} (_ : 0 < K) (G : Decoration V E K) (H : Decoration W F K)
      (_ : G.IsSimple) (_ : H.IsSimple)
      (_ : G.partition.coeff 0 ≠ 0) (_ : H.partition.coeff 0 ≠ 0) (k : ℕ),
      inverseRootSum (G.disjointUnion H).partition k =
        inverseRootSum G.partition k + inverseRootSum H.partition k := by
  sorry

end OMA.S_arxiv_2011_04915
