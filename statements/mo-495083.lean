import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # Graph isomorphism invariants for finite simple graphs
Source: https://mathoverflow.net/questions/495083
Credit: @yhay81

From the graph isomorphism problem for graphs of bounded or fixed valence in
MO 495083, we formalize fundamental isomorphism invariants of finite simple
graphs: any graph isomorphism `φ : G ≃g H` between finite simple graphs `G` on
`V` and `H` on `W`:
1. preserves vertex degrees: `H.degree (φ v) = G.degree v` for every `v : V`;
2. preserves `d`-regularity: `G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d`;
3. preserves edge count: `H.edgeFinset.card = G.edgeFinset.card`;
4. preserves the degree multiset:
   `Finset.univ.val.map H.degree = Finset.univ.val.map G.degree`.
-/
namespace OMA.S_mo_495083

theorem main :
    ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W)
      [DecidableRel G.Adj] [DecidableRel H.Adj]
      (φ : G ≃g H),
      (∀ v : V, H.degree (φ v) = G.degree v) ∧
      (∀ d : ℕ, G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d) ∧
      H.edgeFinset.card = G.edgeFinset.card ∧
      (Finset.univ : Finset W).val.map (fun w => H.degree w) =
        (Finset.univ : Finset V).val.map (fun v => G.degree v) := by
  sorry

end OMA.S_mo_495083
