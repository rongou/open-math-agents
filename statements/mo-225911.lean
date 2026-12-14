import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Lattice

/-!
# Supermultiplicativity of independence number under the strong graph product

Source: https://mathoverflow.net/questions/225911 (question body discussing Shannon capacity
as a global measure on independent sets of strong graph products).
Credit: @yhay81

The Shannon capacity of a graph `G` is defined from the independence numbers `α(G^{⊠ k})` of
strong products of `G`. We define the strong product `G ⊠ H` of two simple graphs `G` on `V`
and `H` on `W`, define independent finsets and the independence number `indepNum G`, and prove:
1. If `S` is an independent set of `G` and `T` is an independent set of `H`, then `S ×ˢ T`
   is an independent set of `G ⊠ H` of cardinality `S.card * T.card`.
2. For finite vertex types `V` and `W`, `indepNum G * indepNum H ≤ indepNum (strongProd G H)`.

Not stated here: semidefinite programming / Laplacian upper bounds on Shannon capacity.
-/

namespace OMA.S_mo_225911

/-- The strong product `G ⊠ H` of two simple graphs. -/
def strongProd {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q :=
    p ≠ q ∧ (p.1 = q.1 ∨ G.Adj p.1 q.1) ∧ (p.2 = q.2 ∨ H.Adj p.2 q.2)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ =>
    ⟨hne.symm, h1.elim (fun e => Or.inl e.symm) (fun a => Or.inr a.symm),
      h2.elim (fun e => Or.inl e.symm) (fun a => Or.inr a.symm)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- A finite subset `S` of vertices is independent in `G` if no two vertices in `S` are adjacent. -/
def IsIndepSet {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- The independence number `α(G)` of a graph on a finite vertex type. -/
noncomputable def indepNum {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V, IsIndepSet G S ∧ S.card = k}

theorem main :
    ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
      (∀ (S : Finset V) (T : Finset W),
        IsIndepSet G S → IsIndepSet H T →
        IsIndepSet (strongProd G H) (S ×ˢ T) ∧ (S ×ˢ T).card = S.card * T.card) ∧
      indepNum G * indepNum H ≤ indepNum (strongProd G H) := by
  sorry

end OMA.S_mo_225911
