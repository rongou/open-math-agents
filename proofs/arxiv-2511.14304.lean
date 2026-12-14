import OMAStatements.S_arxiv_2511_14304
import Mathlib

-- Lemma 27 of arXiv:2511.14304. For a vertex set u, every odd component of G - u is an odd set
-- whose cut edges all end in u, so it sends at least r edges to u, while u receives at most
-- r |u| edges. Hence there are at most |u| odd components and Tutte's theorem applies.


open SimpleGraph

theorem q1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 0 < r) (hreg : G.IsRegularOfDegree r)
    (hcut : ∀ X : Finset V, Odd X.card →
      r ≤ ((X ×ˢ Xᶜ).filter (fun p => G.Adj p.1 p.2)).card) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro u hu
  unfold IsTutteViolator at hu
  set H := ((⊤ : G.Subgraph).deleteVerts u).coe with hH
  have z0 : (H.oddComponents).Finite := Set.toFinite _
  set S : Finset V := u.toFinset with hS
  have z4 : u.ncard = S.card := Set.ncard_eq_toFinset_card' u
  let X : H.ConnectedComponent → Finset V := fun c => (Subtype.val '' c.supp).toFinset
  have z3 : ∀ c v, v ∈ X c ↔
      ∃ h : v ∈ ((⊤ : G.Subgraph).deleteVerts u).verts, H.connectedComponentMk ⟨v, h⟩ = c := by
    intro c v
    simp only [X, Set.mem_toFinset, Set.mem_image, ConnectedComponent.mem_supp_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
    · rintro ⟨h, hx⟩
      exact ⟨⟨v, h⟩, hx, rfl⟩
  obtain ⟨T, z1⟩ : ∃ T : Finset (V × V),
      T = (Finset.univ ×ˢ S).filter (fun p => G.Adj p.1 p.2) := ⟨_, rfl⟩
  have hT : T.card ≤ S.card * r := by
    calc T.card = ∑ b ∈ S, (T.filter (fun p => p.2 = b)).card :=
          Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun p hp => by
            have z2 : p ∈ T := hp
            simp only [z1, Finset.mem_filter, Finset.mem_product] at z2
            exact Finset.mem_coe.2 z2.1.2)
      _ ≤ ∑ _b ∈ S, r := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [← hreg b, ← G.card_neighborFinset_eq_degree]
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro p hp
            simp only [z1, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq] at hp
            simp only [Finset.mem_coe, mem_neighborFinset]
            exact hp.2 ▸ hp.1.2.symm
          · intro p hp q hq z10
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
            exact Prod.ext z10 (hp.2.trans hq.2.symm)
      _ = S.card * r := by simp
  have hc : ∀ c ∈ z0.toFinset, r ≤ (T.filter (fun p => p.1 ∈ X c)).card := by
    intro c hc
    have z7 : Odd (X c).card := by
      have h0 : Odd c.supp.ncard := by simpa using hc
      rwa [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ Subtype.val_injective]
    refine (hcut _ z7).trans (Finset.card_le_card ?_)
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    simp only [z1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    refine ⟨⟨?_, h3⟩, h1⟩
    by_contra hpu
    apply h2
    rw [z3] at h1 ⊢
    obtain ⟨h, rfl⟩ := h1
    have z5 : p.2 ∉ u := by simpa [S] using hpu
    have z8 : p.1 ∉ u := by simpa using h
    refine ⟨by simpa using z5, ?_⟩
    symm
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    simp only [H, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.verts_top, Set.mem_univ,
      true_and, Subgraph.top_adj]
    exact ⟨z8, z5, h3⟩
  have z6 : (z0.toFinset : Set H.ConnectedComponent).PairwiseDisjoint
      (fun c => T.filter (fun p => p.1 ∈ X c)) := by
    intro c _ c' _ z9
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp z2
    simp only [Finset.mem_filter, z3] at hp z2
    obtain ⟨_, h, rfl⟩ := hp
    obtain ⟨_, h', rfl⟩ := z2
    exact z9 rfl
  have h1 : z0.toFinset.card * r ≤ T.card := by
    calc z0.toFinset.card * r = ∑ _c ∈ z0.toFinset, r := by simp
      _ ≤ ∑ c ∈ z0.toFinset, (T.filter (fun p => p.1 ∈ X c)).card := Finset.sum_le_sum hc
      _ = (z0.toFinset.biUnion fun c => T.filter (fun p => p.1 ∈ X c)).card :=
          (Finset.card_biUnion z6).symm
      _ ≤ T.card :=
          Finset.card_le_card (Finset.biUnion_subset.2 fun c _ => Finset.filter_subset _ _)
  have h2 : H.oddComponents.ncard = z0.toFinset.card := Set.ncard_eq_toFinset_card _ z0
  rw [h2, z4] at hu
  exact absurd (Nat.le_of_mul_le_mul_right (h1.trans hT) hr) (not_le.2 hu)


theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14304.main := by
  intro V _ _ G _ r hr z1 z0
  exact q1 G r hr z1 z0
