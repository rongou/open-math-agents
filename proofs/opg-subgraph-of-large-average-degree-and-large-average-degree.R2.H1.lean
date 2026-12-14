import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2

/-!
# Step H1 of reduction R2 (Thomassen's conjecture, case `g ≤ 3`)

Credit: @bigdegenenergy

Proof: averaging over all 2-colourings `c : V → Bool`, the quantity
`Q c = ∑ u v, [u ~ v] s(c u) s(c v)` (with `s true = 1`, `s false = -1`) sums to `0`,
so some colouring has `Q c ≤ 0`, i.e. at least half of the edges are bichromatic.
The bichromatic edges form a bipartite spanning subgraph, whose closed walks are even,
so its girth is at least `4 > 3 ≥ g`. Taking `d = 2k` gives average degree at least `k`.
-/

namespace OMA.H1Proof_opg_subgraph_R2

open Finset

def sgn (b : Bool) : ℤ := if b then 1 else -1

lemma twice_ncard {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((2 * G.edgeSet.ncard : ℕ) : ℤ) =
      ∑ u, ∑ v, (if G.Adj u v then (1 : ℤ) else 0) := by
  rw [Set.ncard_eq_toFinset_card']
  have h := G.sum_degrees_eq_twice_card_edges
  have h2 : G.edgeSet.toFinset = G.edgeFinset := rfl
  rw [h2, ← h]
  push_cast
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
  push_cast
  rfl

lemma sum_sgn_zero {V : Type} [Fintype V] [DecidableEq V] (u v : V) (huv : u ≠ v) :
    ∑ c : V → Bool, sgn (c u) * sgn (c v) = 0 := by
  refine Finset.sum_involution (fun c _ => Function.update c u (!c u)) ?_ ?_ ?_ ?_
  · intro c _
    simp only [Function.update_self, Function.update_of_ne huv.symm]
    cases c u <;> cases c v <;> simp [sgn]
  · intro c _ _ h
    have := congrFun h u
    simp at this
  · intro c _
    exact Finset.mem_univ _
  · intro c _
    ext x
    by_cases hx : x = u
    · subst hx; simp
    · simp [Function.update_of_ne hx]

end OMA.H1Proof_opg_subgraph_R2

open OMA.H1Proof_opg_subgraph_R2 in
theorem OMA.solution : OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2.H1 := by
  classical
  intro g k hg hg3 hk
  refine ⟨2 * k, ?_⟩
  intro V _ G hd
  -- a good colouring
  let Q : (V → Bool) → ℤ := fun c => ∑ u, ∑ v, (if G.Adj u v then sgn (c u) * sgn (c v) else 0)
  have hsum : ∑ c, Q c = 0 := by
    simp only [Q]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun v _ => ?_)
    by_cases h : G.Adj u v
    · simp only [h, if_true]
      exact sum_sgn_zero u v h.ne
    · simp [h]
  obtain ⟨c, hc⟩ : ∃ c, Q c ≤ 0 := by
    by_contra hne
    push_neg at hne
    have : 0 < ∑ c, Q c := Finset.sum_pos (fun c _ => hne c) Finset.univ_nonempty
    omega
  let H : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => G.Adj u v ∧ c u ≠ c v
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := { symm := fun a b (h : G.Adj a b ∧ c a ≠ c b) => ⟨h.1.symm, Ne.symm h.2⟩ } }
  have hE : H.edgeSet.ncard = H.spanningCoe.edgeSet.ncard := by
    rw [SimpleGraph.Subgraph.edgeSet_spanningCoe]
  have h1 := twice_ncard G
  have h2 := twice_ncard H.spanningCoe
  have key : (2 * (G.edgeSet.ncard : ℤ)) ≤ 2 * (2 * (H.edgeSet.ncard : ℤ)) := by
    have e1 : (2 * (G.edgeSet.ncard : ℤ)) = ∑ u, ∑ v, (if G.Adj u v then (1 : ℤ) else 0) := by
      rw [← h1]; push_cast; ring
    have e2 : 2 * (2 * (H.edgeSet.ncard : ℤ)) =
        2 * ∑ u, ∑ v, (if H.spanningCoe.Adj u v then (1 : ℤ) else 0) := by
      rw [← h2, hE]; push_cast; ring
    rw [e1, e2, Finset.mul_sum]
    have : ∀ u, 2 * ∑ v, (if H.spanningCoe.Adj u v then (1 : ℤ) else 0) =
        ∑ v, (if G.Adj u v then (1 : ℤ) else 0) -
          ∑ v, (if G.Adj u v then sgn (c u) * sgn (c v) else 0) := by
      intro u
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have hA : H.spanningCoe.Adj u v ↔ (G.Adj u v ∧ c u ≠ c v) := Iff.rfl
      rw [if_congr hA rfl rfl]
      by_cases h : G.Adj u v
      · cases hu : c u <;> cases hv : c v <;> simp [h, sgn]
      · simp [h]
    simp only [this, Finset.sum_sub_distrib]
    have : Q c = ∑ u, ∑ v, (if G.Adj u v then sgn (c u) * sgn (c v) else 0) := rfl
    linarith
  have hn : 0 < Fintype.card V := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · rw [h, Nat.cast_zero, div_zero] at hd
      have : 2 * k ≤ 0 := by exact_mod_cast hd
      omega
    · exact h
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hverts : H.verts.ncard = Fintype.card V := by
    show (Set.univ : Set V).ncard = _
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  refine ⟨H, ?_, ?_, ?_⟩
  · obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.mp hn
    exact ⟨x, Set.mem_univ _⟩
  · rw [hverts]
    have keyR : (G.edgeSet.ncard : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) := by
      have : (G.edgeSet.ncard : ℤ) ≤ 2 * (H.edgeSet.ncard : ℤ) := by linarith
      exact_mod_cast this
    rw [le_div_iff₀ hnR] at hd ⊢
    push_cast at hd
    nlinarith
  · have hcol : H.coe.Coloring Bool := SimpleGraph.Coloring.mk (fun x => c x.1) (by
      intro a b hab
      exact hab.2)
    have h4 : (4 : ℕ∞) ≤ H.coe.egirth := by
      rw [SimpleGraph.le_egirth]
      intro a w hw
      have h3 := hw.three_le_length
      have hev : Even w.length := (hcol.even_length_iff_congr w).mpr Iff.rfl
      have : 4 ≤ w.length := by
        rcases hev with ⟨r, hr⟩
        omega
      exact_mod_cast this
    have : (g : ℕ∞) < 4 := by exact_mod_cast (show g < 4 by omega)
    exact lt_of_lt_of_le this h4
