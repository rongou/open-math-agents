import FormalConjectures.Wikipedia.ReconstructionConjecture
/-! Invariants of finite graph decks. -/

namespace KellyTree

open SimpleGraph ReconstructionConjecture
open scoped BigOperators

private theorem delete_edges_add_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    (G.induce {v}ᶜ).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
  apply Nat.sub_add_cancel
  simpa only [G.card_incidenceFinset_eq_degree] using Finset.card_le_card (G.incidenceFinset_subset v)

private theorem sum_edges_delete {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] :
    (∑ v : V, (G.induce {v}ᶜ).edgeFinset.card) + 2 * G.edgeFinset.card =
      Fintype.card V * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
  simp [delete_edges_add_degree]

theorem deck_edges_degree {V W : Type*} [Fintype V] [Fintype W]
    (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : V ≃ W) (h : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) :
    G.edgeFinset.card = H.edgeFinset.card ∧ ∀ v, G.degree v = H.degree (σ v) := by
  have hv (v : V) : (G.induce {v}ᶜ).edgeFinset.card = (H.induce {σ v}ᶜ).edgeFinset.card :=
    (h v).some.card_edgeFinset_eq
  have hsum : (∑ v : V, (G.induce {v}ᶜ).edgeFinset.card) =
      ∑ w : W, (H.induce {w}ᶜ).edgeFinset.card :=
    Fintype.sum_equiv σ _ _ hv
  have hG := sum_edges_delete G
  have hH := sum_edges_delete H
  rw [← hsum, ← Fintype.card_congr σ] at hH
  have hsplit : Fintype.card V = (Fintype.card V - 2) + 2 := by omega
  rw [hsplit, Nat.add_mul] at hG hH
  have he : G.edgeFinset.card = H.edgeFinset.card :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card V - 2) (by omega)
  refine ⟨he, fun v => ?_⟩
  have h₁ := delete_edges_add_degree G v
  have h₂ := delete_edges_add_degree H (σ v)
  rw [he, hv] at h₁
  omega

theorem isTree_of_deck {V W : Type*} [Fintype V] [Fintype W]
    (hn : 3 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (h : Hypomorphic G H) : H.IsTree := by
  classical
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨he, hd⟩ := deck_edges_degree hn G H σ hσ
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
  have hc := (hσ v).some.connected_iff.mp
    (hG.connected.induce_compl_singleton_of_degree_eq_one hv)
  have hw : H.degree (σ v) = 1 := (hd v).symm.trans hv
  obtain ⟨a, ha, -⟩ := degree_eq_one_iff_existsUnique_adj.mp hw
  have hconn : H.Connected := by
    apply (H.connected_iff_exists_forall_reachable).2
    refine ⟨a, fun b => ?_⟩
    by_cases hb : b = σ v
    · subst b
      exact ha.symm.reachable
    · have p := hc.preconnected ⟨a, ha.ne'⟩ ⟨b, hb⟩
      exact p.map (SimpleGraph.Embedding.induce _).toHom
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, ← H.edgeFinset_card, ← he,
    Nat.card_eq_fintype_card, ← Fintype.card_congr σ]
  exact hG.card_edgeFinset

end KellyTree

namespace KellyTree

open SimpleGraph ReconstructionConjecture

private noncomputable def extendAt {V W : Type*} (v : V) (w : W)
    (f : ({v}ᶜ : Set V) ≃ ({w}ᶜ : Set W)) : V ≃ W := by
  classical
  exact ((Equiv.optionSubtypeNe v).symm.trans (Equiv.optionCongr f)).trans (Equiv.optionSubtypeNe w)

private theorem extendAt_root {V W : Type*} (v : V) (w : W)
    (f : ({v}ᶜ : Set V) ≃ ({w}ᶜ : Set W)) : extendAt v w f v = w := by
  classical
  change Equiv.optionSubtypeNe w (f.optionCongr ((Equiv.optionSubtypeNe v).symm v)) = w
  rw [Equiv.optionSubtypeNe_symm_self]
  rfl

private theorem extendAt_other {V W : Type*} (v : V) (w : W)
    (f : ({v}ᶜ : Set V) ≃ ({w}ᶜ : Set W))
    (x : V) (hx : x ≠ v) : extendAt v w f x = f ⟨x, hx⟩ := by
  classical
  change Equiv.optionSubtypeNe w (f.optionCongr ((Equiv.optionSubtypeNe v).symm x)) = _
  rw [Equiv.optionSubtypeNe_symm_of_ne hx]
  rfl

theorem extendDeleteIso_full {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (v : V) (w : W) (f : G.induce {v}ᶜ ≃g H.induce {w}ᶜ)
    (hd : ∀ x : ({v}ᶜ : Set V), G.Adj v x ↔ H.Adj w (f x)) :
    ∃ e : G ≃g H, e v = w ∧ ∀ (x : V) (hx : x ≠ v), e x = (f ⟨x, hx⟩).val := by
  have hh {x : V} (hx : x ≠ v) :
      H.Adj (extendAt v w f.toEquiv v) (extendAt v w f.toEquiv x) ↔ G.Adj v x := by
    rw [extendAt_root, extendAt_other _ _ _ _ hx]
    exact (hd ⟨x, hx⟩).symm
  refine ⟨⟨extendAt v w f.toEquiv, ?_⟩, extendAt_root _ _ _, fun x hx => extendAt_other _ _ _ x hx⟩
  intro a b
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst a
    subst b
    simp
  · subst a
    exact hh hb
  · subst b
    exact ((H.adj_comm _ _).trans (hh ha)).trans (G.adj_comm _ _)
  · rw [extendAt_other _ _ _ _ ha, extendAt_other _ _ _ _ hb]
    exact f.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)

theorem extendDeleteIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (v : V) (w : W) (f : G.induce {v}ᶜ ≃g H.induce {w}ᶜ)
    (hd : ∀ x : ({v}ᶜ : Set V), G.Adj v x ↔ H.Adj w (f x)) :
    ∃ e : G ≃g H, e v = w :=
  let ⟨e, he, _⟩ := extendDeleteIso_full v w f hd
  ⟨e, he⟩

private theorem zz12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (x : ({v}ᶜ : Set V)) :
    (G.induce {v}ᶜ).degree x = G.degree x - if G.Adj v x then 1 else 0 := by
  classical
  have hf : G.neighborFinset x ∩ ({v}ᶜ : Set V).toFinset = (G.neighborFinset x).erase v := by
    ext u
    simp [and_comm]
  have he := congrArg Finset.card (G.map_neighborFinset_induce x)
  simp only [Finset.card_map, card_neighborFinset_eq_degree, hf] at he
  rw [he]
  by_cases h : G.Adj v x
  · simp [h, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h.symm)]
  · have h' : v ∉ G.neighborFinset x := fun h0 => h ((G.mem_neighborFinset _ _).mp h0).symm
    simp [h, Finset.erase_eq_of_notMem h']

theorem rootedPathIso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hv : G.Connected) (hw : H.Connected) (hcard : Fintype.card V = Fintype.card W)
    (dG : ∀ x, G.degree x ≤ 2) (dH : ∀ x, H.degree x ≤ 2)
    (v : V) (w : W) (dv : G.degree v ≤ 1) (dw : H.degree w ≤ 1) :
    ∃ e : G ≃g H, e v = w := by
  classical
  by_cases hn : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn
    have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨e⟩ := nonempty_iso_of_subsingleton G H (Fintype.equivOfCardEq hcard)
    exact ⟨e, Subsingleton.elim ..⟩
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hx := hv.preconnected.degree_pos_of_nontrivial v
  have hy := hw.preconnected.degree_pos_of_nontrivial w
  have hx1 : G.degree v = 1 := by omega
  have hy1 : H.degree w = 1 := by omega
  obtain ⟨a, ha, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx1
  obtain ⟨b, hb, huniq'⟩ := degree_eq_one_iff_existsUnique_adj.mp hy1
  let a' : ({v}ᶜ : Set V) := ⟨a, ha.ne'⟩
  let b' : ({w}ᶜ : Set W) := ⟨b, hb.ne'⟩
  have hV' : Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
    rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set V)]
  have hW' : Fintype.card ({w}ᶜ : Set W) = Fintype.card W - 1 := by
    rw [Fintype.card_compl_set, @Fintype.card_unique ({w} : Set W)]
  obtain ⟨f, hf⟩ := rootedPathIso (hv.induce_compl_singleton_of_degree_eq_one hx1)
    (hw.induce_compl_singleton_of_degree_eq_one hy1) (by omega)
    (fun x => by rw [zz12]; exact (Nat.sub_le ..).trans (dG x))
    (fun x => by rw [zz12]; exact (Nat.sub_le ..).trans (dH x)) a' b'
    (by rw [zz12]; simp only [a', ha, if_true]; have := dG a; omega)
    (by rw [zz12]; simp only [b', hb, if_true]; have := dH b; omega)
  apply extendDeleteIso v w f
  intro x
  constructor
  · intro hx'
    have h : x = a' := Subtype.ext (huniq x hx')
    simpa only [h, hf] using hb
  · intro hy'
    have h : f x = b' := Subtype.ext (huniq' _ hy')
    have hx' : x = a' := f.injective (h.trans hf.symm)
    simpa only [hx'] using ha
termination_by Fintype.card V
decreasing_by exact hV'.trans_lt (by omega)


theorem path_of_deck {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (hG : G.IsTree) (hyp : Hypomorphic G H)
    (deg : ∀ x, G.degree x ≤ 2) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨σ, cards⟩ := hyp
  obtain ⟨_, hd⟩ := deck_edges_degree hn G H σ cards
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
  have hH := isTree_of_deck hn hG ⟨σ, cards⟩
  have dH (w : W) : H.degree w ≤ 2 := by
    obtain ⟨u, rfl⟩ := σ.surjective w
    rw [← hd]
    exact deg u
  obtain ⟨e, _⟩ := rootedPathIso hG.connected hH.connected (Fintype.card_congr σ)
    deg dH v (σ v) hv.le (by rw [← hd, hv])
  exact ⟨e⟩

end KellyTree

namespace KellyTree

open SimpleGraph
open scoped BigOperators

theorem tree_path_length {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) : p.length = G.dist a b := by
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist a b
  have he := (hT.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q, hq⟩
  exact (congrArg (fun u : G.Path a b => u.val.length) he).trans hlen

theorem zz0v {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent) :
    ∃ y : ({c}ᶜ : Set V), y ∈ K.supp ∧ G.Adj c y.val := by
  obtain ⟨⟨w, hw⟩, hK⟩ := K.nonempty_supp
  obtain ⟨p, hp⟩ := hG.exists_isPath c w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ y _ h p =>
    have hn := (Walk.cons_isPath_iff h p).mp hp
    have hs (z : V) (hz : z ∈ p.support) : z ∈ ({c}ᶜ : Set V) := by
      rintro rfl
      exact hn.2 hz
    have hreach := (p.induce {c}ᶜ hs).reachable
    exact ⟨⟨y, h.ne'⟩, (ConnectedComponent.sound hreach).trans hK, h⟩

theorem zz11 {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent)
    {x y : ({c}ᶜ : Set V)} (hx : x ∈ K.supp) (hy : y ∈ K.supp) (hadj : G.Adj c y.val) :
    G.dist x.val c = G.dist x.val y.val + 1 := by
  classical
  obtain ⟨p, hp⟩ := (K.reachable_of_mem_supp hy hx).exists_isPath
  let f := (SimpleGraph.Embedding.induce (G := G) ({c}ᶜ : Set V))
  have hmap : (p.map f.toHom).IsPath := hp.map f.injective
  have hn : c ∉ (p.map f.toHom).support := by
    rw [Walk.support_map]
    rintro h
    obtain ⟨z, -, hz⟩ := List.mem_map.mp h
    exact z.prop hz
  have hc := tree_path_length hT (hmap.cons (h := hadj) hn)
  have hyx := tree_path_length hT hmap
  rw [dist_comm (G := G) (u := x.val) (v := c), dist_comm (G := G) (u := x.val) (v := y.val)]
  change (p.map f.toHom).length + 1 = G.dist c x.val at hc
  change (p.map f.toHom).length = G.dist y.val x.val at hyx
  omega

theorem exists_centroid {V : Type*} [Fintype V] {G : SimpleGraph V} (hT : G.IsTree) :
    ∃ c : V, ∀ K : (G.induce {c}ᶜ).ConnectedComponent, 2 * Nat.card K.supp ≤ Fintype.card V := by
  classical
  let : Nonempty V := hT.connected.nonempty
  obtain ⟨c, -, hc⟩ := Finset.exists_min_image Finset.univ (fun c : V => ∑ x, G.dist x c)
    Finset.univ_nonempty
  refine ⟨c, fun K => ?_⟩
  obtain ⟨y, hy, ha⟩ := zz0v hT.connected c K
  let S : Finset V := Finset.univ.filter fun x => G.dist x y.val < G.dist x c
  have hpoint (x : V) : G.dist x c + 1 = G.dist x y.val + if x ∈ S then 2 else 0 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have := hT.dist_eq_dist_add_one_of_adj x ha
    split <;> omega
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun x _ => hpoint x)
  simp [Finset.sum_add_distrib, Finset.sum_ite_mem] at hsum
  have hle := hc y.val (Finset.mem_univ _)
  have hcard : Nat.card K.supp ≤ S.card := by
    let f : K.supp ↪ (S : Type _) := {
      toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have := zz11 hT c K x.2 hy ha; omega⟩⟩
      inj' := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : (S : Type _) => z.val) h)) }
    simpa using Nat.card_le_card_of_injective f f.injective
  omega

theorem zz0w {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent) :
    ∃! y : ({c}ᶜ : Set V), y ∈ K.supp ∧ G.Adj c y.val := by
  obtain ⟨y, hy, ha⟩ := zz0v hT.connected c K
  refine ⟨y, ⟨hy, ha⟩, fun z ⟨hz, hb⟩ => ?_⟩
  have hdist := zz11 hT c K hz hy ha
  have hone := dist_eq_one_iff_adj.mpr hb.symm
  exact Subtype.ext (hT.connected.dist_eq_zero_iff.mp (by omega))


def branchSet {V : Type*} {G : SimpleGraph V} {c : V}
    (K : (G.induce {c}ᶜ).ConnectedComponent) : Set V := Subtype.val '' K.supp

theorem branchSet_ncard {V : Type*} {G : SimpleGraph V} {c : V}
    (K : (G.induce {c}ᶜ).ConnectedComponent) : (branchSet K).ncard = Nat.card K.supp :=
  Set.ncard_image_of_injective _ Subtype.val_injective

theorem branchSet_closer {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent)
    {y : ({c}ᶜ : Set V)} (hy : y ∈ K.supp) (ha : G.Adj c y.val) :
    branchSet K = {x | G.dist x y.val < G.dist x c} := by
  classical
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    change G.dist z.val y.val < G.dist z.val c
    rw [zz11 hT c K hz hy ha]
    exact Nat.lt_succ_self _
  · intro h
    change G.dist x y.val < G.dist x c at h
    obtain ⟨p, hlen⟩ := hT.connected.exists_walk_length_eq_dist x y.val
    have hs (z : V) (hz : z ∈ p.support) : z ∈ ({c}ᶜ : Set V) := by
      rintro rfl
      exact (not_lt_of_ge ((G.dist_le (p.takeUntil z hz)).trans
        (p.length_takeUntil_le_length hz))) (hlen ▸ h)
    have hp := (p.induce {c}ᶜ hs).reachable
    exact ⟨⟨x, hs x p.start_mem_support⟩, (ConnectedComponent.sound hp).trans hy, rfl⟩

def across {V : Type*} {G : SimpleGraph V} {c : V}
    (y : ({c}ᶜ : Set V)) : (G.induce {y.val}ᶜ).ConnectedComponent :=
  (G.induce {y.val}ᶜ).connectedComponentMk ⟨c, Ne.symm y.prop⟩

theorem across_compl {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent)
    {y : ({c}ᶜ : Set V)} (hy : y ∈ K.supp) (ha : G.Adj c y.val) :
    branchSet (across (G := G) y) = (branchSet K)ᶜ := by
  have hc : (⟨c, ha.ne⟩ : ({y.val}ᶜ : Set V)) ∈ (across (G := G) y).supp := rfl
  rw [branchSet_closer hT c K hy ha, branchSet_closer hT _ _ hc ha.symm]
  ext x
  change G.dist x c < G.dist x y.val ↔ ¬ G.dist x y.val < G.dist x c
  have := hT.dist_ne_of_adj x ha
  omega

theorem across_card {V : Type*} [Finite V] {G : SimpleGraph V} (hT : G.IsTree)
    (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent)
    {y : ({c}ᶜ : Set V)} (hy : y ∈ K.supp) (ha : G.Adj c y.val) :
    Nat.card (across (G := G) y).supp + Nat.card K.supp = Nat.card V := by
  rw [← branchSet_ncard, ← branchSet_ncard, across_compl hT c K hy ha]
  exact Set.ncard_compl_add_ncard _

theorem branch_avoiding_vertex {V : Type*} {G : SimpleGraph V} {c d : V}
    (K : (G.induce {c}ᶜ).ConnectedComponent) (hd : d ∉ branchSet K) :
    ∃ J : (G.induce {d}ᶜ).ConnectedComponent, branchSet K ⊆ branchSet J := by
  let f : K.toSimpleGraph →g G.induce {d}ᶜ := {
    toFun := fun x => ⟨x.1.1, fun h => hd ⟨x.1, x.2, h⟩⟩
    map_rel' := fun h => h }
  obtain ⟨z, hz⟩ := K.nonempty_supp
  let a : K.supp := ⟨z, hz⟩
  refine ⟨(G.induce {d}ᶜ).connectedComponentMk (f a), ?_⟩
  rintro x ⟨v, hv, rfl⟩
  exact ⟨f ⟨v, hv⟩, ConnectedComponent.sound
    ((K.connected_toSimpleGraph ⟨v, hv⟩ a).map f), rfl⟩

theorem centroids_adjacent {V : Type*} [Finite V] {G : SimpleGraph V} (hT : G.IsTree)
    {c d : V} (hne : d ≠ c)
    (hc : ∀ K : (G.induce {c}ᶜ).ConnectedComponent, 2 * Nat.card K.supp ≤ Nat.card V)
    (hd : ∀ K : (G.induce {d}ᶜ).ConnectedComponent, 2 * Nat.card K.supp ≤ Nat.card V) :
    G.Adj c d ∧ 2 * Nat.card ((G.induce {c}ᶜ).connectedComponentMk ⟨d, hne⟩).supp = Nat.card V := by
  classical
  let K := (G.induce {c}ᶜ).connectedComponentMk ⟨d, hne⟩
  have hdk : d ∈ branchSet K := ⟨⟨d, hne⟩, rfl, rfl⟩
  obtain ⟨y, hy, ha⟩ := zz0v hT.connected c K
  let L := across (G := G) y
  have hcl : c ∈ branchSet L := ⟨⟨c, ha.ne⟩, rfl, rfl⟩
  have hcomp : branchSet L = (branchSet K)ᶜ := across_compl hT c K hy ha
  have hdl : d ∉ branchSet L := fun h => (hcomp ▸ h) hdk
  obtain ⟨J, hsub⟩ := branch_avoiding_vertex L hdl
  have hj := hd J
  have hk := hc K
  have hsum := across_card hT c K hy ha
  change Nat.card L.supp + Nat.card K.supp = Nat.card V at hsum
  have hle := Set.ncard_le_ncard hsub
  rw [branchSet_ncard, branchSet_ncard] at hle
  refine ⟨?_, by change 2 * Nat.card K.supp = Nat.card V; omega⟩
  by_contra hno
  have hyd : y.val ≠ d := fun h => hno (h ▸ ha)
  have hyJ : y.val ∈ branchSet J := by
    obtain ⟨v, hv, hvc⟩ := hsub hcl
    have hh : (G.induce {d}ᶜ).Adj v ⟨y.val, hyd⟩ := by change G.Adj v.val y.val; rwa [hvc]
    exact ⟨⟨y.val, hyd⟩, J.mem_supp_of_adj_mem_supp hv hh, rfl⟩
  have hyL : y.val ∉ branchSet L := fun h => (hcomp ▸ h) ⟨y, hy, rfl⟩
  have hproper : branchSet L ⊂ branchSet J := lt_of_le_of_ne hsub
    (fun e => hyL (e ▸ hyJ))
  have hstrict := Set.ncard_lt_ncard hproper
  rw [branchSet_ncard, branchSet_ncard] at hstrict
  omega

end KellyTree

namespace KellyTree

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

noncomputable def glueComponents
    (p : G.ConnectedComponent ≃ H.ConnectedComponent)
    (e : ∀ K, K.toSimpleGraph ≃g (p K).toSimpleGraph) : G ≃g H := by
  let f : V ≃ W := ((Equiv.sigmaFiberEquiv G.connectedComponentMk).symm.trans
    (Equiv.sigmaCongr (β₂ := fun K => {x // H.connectedComponentMk x = K})
      p (fun K => (e K).toEquiv))).trans
    (Equiv.sigmaFiberEquiv H.connectedComponentMk)
  have val (K : G.ConnectedComponent) (x : K.supp) :
      f x.val = (e K x).val := by
    obtain ⟨x, hx⟩ := x
    change G.connectedComponentMk x = K at hx
    subst K
    rfl
  have comp (x : V) : H.connectedComponentMk (f x) = p (G.connectedComponentMk x) :=
    (e (G.connectedComponentMk x) ⟨x, rfl⟩).property
  refine ⟨f, ?_⟩
  intro x y
  by_cases same : G.connectedComponentMk y = G.connectedComponentMk x
  · let a : (G.connectedComponentMk x).supp := ⟨x, rfl⟩
    let b : (G.connectedComponentMk x).supp := ⟨y, same⟩
    rw [val _ a, val _ b]
    exact (e (G.connectedComponentMk x)).map_rel_iff
  · apply iff_of_false
    · intro adj
      apply same
      apply p.injective
      rw [← comp, ← comp]
      exact ConnectedComponent.connectedComponentMk_eq_of_adj adj.symm
    · exact fun adj => same (ConnectedComponent.connectedComponentMk_eq_of_adj adj.symm)

theorem iso_of_matching_branches (c : V) (d : W)
    (p : (G.induce {c}ᶜ).ConnectedComponent ≃ (H.induce {d}ᶜ).ConnectedComponent)
    (e : ∀ K, K.toSimpleGraph ≃g (p K).toSimpleGraph)
    (h : ∀ K (x : K.supp), H.Adj d (e K x).val.val ↔ G.Adj c x.val.val) :
    Nonempty (G ≃g H) := by
  obtain ⟨i, _⟩ := extendDeleteIso c d (glueComponents p e) (fun x =>
    (h ((G.induce {c}ᶜ).connectedComponentMk x) ⟨x, rfl⟩).symm)
  exact ⟨i⟩

end KellyTree


namespace KellyTree

open SimpleGraph
open scoped BigOperators Classical

def RootedIso {U V : Type*} (F : SimpleGraph U) (r : U) (G : SimpleGraph V) (s : V) : Prop :=
  ∃ e : F ≃g G, e r = s

theorem RootedIso.refl {U : Type*} (F : SimpleGraph U) (r : U) : RootedIso F r F r :=
  ⟨Iso.refl, rfl⟩

theorem RootedIso.symm {U V : Type*} {F : SimpleGraph U} {r : U} {G : SimpleGraph V} {s : V}
    (h : RootedIso F r G s) : RootedIso G s F r := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, by rw [← he, e.symm_apply_apply]⟩

theorem RootedIso.trans {U V W : Type*} {F : SimpleGraph U} {r : U}
    {G : SimpleGraph V} {s : V} {H : SimpleGraph W} {t : W}
    (h₁ : RootedIso F r G s) (h₂ : RootedIso G s H t) : RootedIso F r H t := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, by simp [he₁, he₂]⟩

theorem iso_degree_eq {U V : Type*} [Fintype U] [Fintype V]
    {F : SimpleGraph U} {G : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel G.Adj]
    (e : F ≃g G) (u : U) : G.degree (e u) = F.degree u := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => e.symm x) (fun x hx => ?_)
    (fun _ _ _ _ h => e.symm.injective h) (fun y hy => ?_)
  · simp only [mem_neighborFinset] at hx ⊢
    have h := e.symm.map_rel_iff.mpr hx
    simpa using h
  · refine ⟨e y, ?_, e.symm_apply_apply y⟩
    simp only [mem_neighborFinset] at hy ⊢
    exact e.map_rel_iff.mpr hy

theorem iso_dist_eq_of_connected {U V : Type*} {F : SimpleGraph U} {G : SimpleGraph V}
    (hF : F.Connected) (e : F ≃g G) (u v : U) : G.dist (e u) (e v) = F.dist u v := by
  have h1 : G.dist (e u) (e v) ≤ F.dist u v := by
    obtain ⟨p, hp⟩ := hF.exists_walk_length_eq_dist u v
    exact (G.dist_le (p.map e.toHom)).trans (by simp [hp])
  have h2 : F.dist u v ≤ G.dist (e u) (e v) := by
    obtain ⟨q, hq⟩ := (e.connected_iff.mp hF).exists_walk_length_eq_dist (e u) (e v)
    have hle := F.dist_le (q.map e.symm.toHom)
    simpa [hq] using hle
  exact le_antisymm h1 h2

theorem RootedIso.nat_card_eq {U V : Type*}
    {F : SimpleGraph U} {r : U} {G : SimpleGraph V} {s : V}
    (h : RootedIso F r G s) : Nat.card U = Nat.card V := by
  obtain ⟨e, _⟩ := h
  exact Nat.card_congr e.toEquiv

theorem zz09 {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent) : K.toSimpleGraph.IsTree :=
  ⟨K.connected_toSimpleGraph, (hT.isAcyclic.induce ({c}ᶜ : Set V)).induce K.supp⟩

noncomputable def branchRoot {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent) : K.supp :=
  ⟨(zz0v hT.connected c K).choose,
   (zz0v hT.connected c K).choose_spec.1⟩

theorem zz07 {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent) :
    G.Adj c (branchRoot hT c K).val.val :=
  (zz0v hT.connected c K).choose_spec.2

theorem zz0g {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent) (x : K.supp) :
    G.Adj c x.val.val ↔ x = branchRoot hT c K := by
  constructor
  · intro h
    exact Subtype.ext ((zz0w hT c K).unique ⟨x.prop, h⟩
      ⟨(branchRoot hT c K).prop, zz07 hT c K⟩)
  · rintro rfl
    exact zz07 hT c K

theorem zz0a {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent)
    [DecidableRel K.toSimpleGraph.Adj] (x : K.supp) :
    K.toSimpleGraph.degree x = G.degree x.val.val - if x = branchRoot hT c K then 1 else 0 := by
  classical
  have hcard : K.toSimpleGraph.degree x = ((G.neighborFinset x.val.val).erase c).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.val.val) (fun y hy => ?_)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h)) (fun z hz => ?_)
    · simp only [mem_neighborFinset] at hy
      exact Finset.mem_erase.mpr ⟨y.val.prop, (G.mem_neighborFinset _ _).mpr hy⟩
    · obtain ⟨hzc, hadj⟩ := Finset.mem_erase.mp hz
      have hGadj : G.Adj x.val.val z := (G.mem_neighborFinset _ _).mp hadj
      have hK : (⟨z, hzc⟩ : ({c}ᶜ : Set V)) ∈ K.supp :=
        K.mem_supp_of_adj_mem_supp x.prop hGadj
      refine ⟨⟨⟨z, hzc⟩, hK⟩, ?_, rfl⟩
      exact (K.toSimpleGraph.mem_neighborFinset _ _).mpr hGadj
  rw [hcard]
  by_cases hx : x = branchRoot hT c K
  · have hadj : G.Adj c x.val.val := (zz0g hT c K x).mpr hx
    rw [if_pos hx, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
  · have hnot : c ∉ G.neighborFinset x.val.val := by
      intro hm
      exact hx ((zz0g hT c K x).mp ((G.mem_neighborFinset _ _).mp hm).symm)
    rw [if_neg hx, Finset.erase_eq_of_notMem hnot, SimpleGraph.card_neighborFinset_eq_degree,
      Nat.sub_zero]

theorem iso_of_branch_equiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (c : V) (d : W)
    (p : (G.induce {c}ᶜ).ConnectedComponent ≃ (H.induce {d}ᶜ).ConnectedComponent)
    (h : ∀ K, RootedIso K.toSimpleGraph (branchRoot hG c K)
      (p K).toSimpleGraph (branchRoot hH d (p K))) :
    Nonempty (G ≃g H) := by
  choose e he using h
  refine iso_of_matching_branches c d p e (fun K x => ?_)
  rw [zz0g hH d (p K), zz0g hG c K, ← he K]
  exact (e K).injective.eq_iff

private theorem two_halves_bijective {A : Type*} {P : SimpleGraph A} (hP : P.IsTree)
    {x y : A} (ha : P.Adj x y) :
    Function.Bijective
      (Sum.elim
        (fun a : ((P.induce {y}ᶜ).connectedComponentMk ⟨x, ha.ne⟩).supp => a.val.val)
        (fun b : ((P.induce {x}ᶜ).connectedComponentMk ⟨y, ha.ne'⟩).supp => b.val.val)) := by
  let C₁ := (P.induce {y}ᶜ).connectedComponentMk ⟨x, ha.ne⟩
  let C₂ := (P.induce {x}ᶜ).connectedComponentMk ⟨y, ha.ne'⟩
  have hc : branchSet C₁ = (branchSet C₂)ᶜ :=
    across_compl hP x C₂ (y := ⟨y, ha.ne'⟩) rfl ha
  constructor
  · rintro (a₁ | b₁) (a₂ | b₂) heq
    · exact congrArg Sum.inl (Subtype.ext (Subtype.ext heq))
    · exfalso
      have h1 : a₁.val.val ∈ branchSet C₁ := ⟨a₁.val, a₁.prop, rfl⟩
      have h2 : a₁.val.val ∈ branchSet C₂ := ⟨b₂.val, b₂.prop, heq.symm⟩
      rw [hc] at h1
      exact h1 h2
    · exfalso
      have h1 : a₂.val.val ∈ branchSet C₁ := ⟨a₂.val, a₂.prop, rfl⟩
      have h2 : a₂.val.val ∈ branchSet C₂ := ⟨b₁.val, b₁.prop, heq⟩
      rw [hc] at h1
      exact h1 h2
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext heq))
  · intro z
    by_cases hz : z ∈ branchSet C₂
    · obtain ⟨u, hu, rfl⟩ := hz
      exact ⟨Sum.inr ⟨u, hu⟩, rfl⟩
    · have hz' : z ∈ branchSet C₁ := by rwa [hc]
      obtain ⟨u, hu, rfl⟩ := hz'
      exact ⟨Sum.inl ⟨u, hu⟩, rfl⟩

private theorem two_halves_cross_adj {A : Type*} {P : SimpleGraph A} (hP : P.IsTree)
    {x y : A} (ha : P.Adj x y)
    (a : ((P.induce {y}ᶜ).connectedComponentMk ⟨x, ha.ne⟩).supp)
    (b : ((P.induce {x}ᶜ).connectedComponentMk ⟨y, ha.ne'⟩).supp) :
    P.Adj a.val.val b.val.val ↔ a = ⟨⟨x, ha.ne⟩, rfl⟩ ∧ b = ⟨⟨y, ha.ne'⟩, rfl⟩ := by
  let C₁ := (P.induce {y}ᶜ).connectedComponentMk ⟨x, ha.ne⟩
  let C₂ := (P.induce {x}ᶜ).connectedComponentMk ⟨y, ha.ne'⟩
  have hc : branchSet C₁ = (branchSet C₂)ᶜ :=
    across_compl hP x C₂ (y := ⟨y, ha.ne'⟩) rfl ha
  constructor
  · intro hab
    have hax : a.val.val = x := by
      by_contra hne
      have hmem : (⟨a.val.val, hne⟩ : ({x}ᶜ : Set A)) ∈ C₂.supp :=
        C₂.mem_supp_of_adj_mem_supp b.prop hab.symm
      have h1 : a.val.val ∈ branchSet C₁ := ⟨a.val, a.prop, rfl⟩
      rw [hc] at h1
      exact h1 ⟨⟨a.val.val, hne⟩, hmem, rfl⟩
    have haeq : a = ⟨⟨x, ha.ne⟩, rfl⟩ := Subtype.ext (Subtype.ext hax)
    rw [hax] at hab
    have hby : b.val = ⟨y, ha.ne'⟩ :=
      (zz0w hP x C₂).unique ⟨b.prop, hab⟩ ⟨rfl, ha⟩
    exact ⟨haeq, Subtype.ext hby⟩
  · rintro ⟨rfl, rfl⟩
    exact ha

theorem zz0n {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) {c c' : V} {d d' : W}
    (hadjG : G.Adj c c') (hadjH : H.Adj d d')
    (h₁ : RootedIso
      ((G.induce {c'}ᶜ).connectedComponentMk ⟨c, hadjG.ne⟩).toSimpleGraph
      ⟨⟨c, hadjG.ne⟩, rfl⟩
      ((H.induce {d'}ᶜ).connectedComponentMk ⟨d, hadjH.ne⟩).toSimpleGraph
      ⟨⟨d, hadjH.ne⟩, rfl⟩)
    (h₂ : RootedIso
      ((G.induce {c}ᶜ).connectedComponentMk ⟨c', hadjG.ne'⟩).toSimpleGraph
      ⟨⟨c', hadjG.ne'⟩, rfl⟩
      ((H.induce {d}ᶜ).connectedComponentMk ⟨d', hadjH.ne'⟩).toSimpleGraph
      ⟨⟨d', hadjH.ne'⟩, rfl⟩) :
    Nonempty (G ≃g H) := by
  classical
  let K₁ := (G.induce {c'}ᶜ).connectedComponentMk ⟨c, hadjG.ne⟩
  let K₂ := (G.induce {c}ᶜ).connectedComponentMk ⟨c', hadjG.ne'⟩
  let L₁ := (H.induce {d'}ᶜ).connectedComponentMk ⟨d, hadjH.ne⟩
  let L₂ := (H.induce {d}ᶜ).connectedComponentMk ⟨d', hadjH.ne'⟩
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  let α : K₁.supp ⊕ K₂.supp ≃ V :=
    Equiv.ofBijective (Sum.elim (fun a : K₁.supp => a.val.val) (fun b : K₂.supp => b.val.val))
      (two_halves_bijective hG hadjG)
  let β : L₁.supp ⊕ L₂.supp ≃ W :=
    Equiv.ofBijective (Sum.elim (fun a : L₁.supp => a.val.val) (fun b : L₂.supp => b.val.val))
      (two_halves_bijective hH hadjH)
  let f : V ≃ W := (α.symm.trans (Equiv.sumCongr e₁.toEquiv e₂.toEquiv)).trans β
  refine ⟨⟨f, ?_⟩⟩
  intro u v
  obtain ⟨su, rfl⟩ := α.surjective u
  obtain ⟨sv, rfl⟩ := α.surjective v
  have hf (s : K₁.supp ⊕ K₂.supp) : f (α s) = β (Equiv.sumCongr e₁.toEquiv e₂.toEquiv s) := by
    simp [f]
  rw [hf su, hf sv]
  cases su with
  | inl a =>
    cases sv with
    | inl b => exact e₁.map_rel_iff
    | inr b =>
      change H.Adj (e₁ a).val.val (e₂ b).val.val ↔ G.Adj a.val.val b.val.val
      rw [two_halves_cross_adj hH hadjH, two_halves_cross_adj hG hadjG, ← he₁, ← he₂]
      exact and_congr e₁.injective.eq_iff e₂.injective.eq_iff
  | inr a =>
    cases sv with
    | inl b =>
      change H.Adj (e₂ a).val.val (e₁ b).val.val ↔ G.Adj a.val.val b.val.val
      rw [H.adj_comm, G.adj_comm, two_halves_cross_adj hH hadjH, two_halves_cross_adj hG hadjG, ← he₁, ← he₂]
      exact and_congr e₁.injective.eq_iff e₂.injective.eq_iff
    | inr b => exact e₂.map_rel_iff

theorem zz0j {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {T₁ : SimpleGraph U₁} {T₂ : SimpleGraph U₂} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    {r₁ : U₁} {r₂ : U₂} (hr₁ : T₁.degree r₁ = 1) (hr₂ : T₂.degree r₂ = 1)
    {a₁ : ({r₁}ᶜ : Set U₁)} {a₂ : ({r₂}ᶜ : Set U₂)}
    (ha₁ : T₁.Adj r₁ a₁.val) (ha₂ : T₂.Adj r₂ a₂.val)
    (h : RootedIso (T₁.induce {r₁}ᶜ) a₁ (T₂.induce {r₂}ᶜ) a₂) :
    RootedIso T₁ r₁ T₂ r₂ := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨_, _, hu₁⟩ := degree_eq_one_iff_existsUnique_adj.mp hr₁
  obtain ⟨_, _, hu₂⟩ := degree_eq_one_iff_existsUnique_adj.mp hr₂
  refine extendDeleteIso r₁ r₂ f (fun x => ?_)
  constructor
  · intro hx
    have : x = a₁ := Subtype.ext ((hu₁ x.val hx).trans (hu₁ a₁.val ha₁).symm)
    subst this
    rwa [hf]
  · intro hy
    have hfx : f x = a₂ := Subtype.ext ((hu₂ (f x).val hy).trans (hu₂ a₂.val ha₂).symm)
    have hx : x = a₁ := f.injective (hfx.trans hf.symm)
    rwa [hx]

theorem rootedIso_add_leaf_at_root {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {T₁ : SimpleGraph U₁} {T₂ : SimpleGraph U₂} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    {c₁ w₁ : U₁} {c₂ w₂ : U₂}
    (hw₁ : T₁.degree w₁ = 1) (hw₂ : T₂.degree w₂ = 1)
    (ha₁ : T₁.Adj c₁ w₁) (ha₂ : T₂.Adj c₂ w₂)
    (h : RootedIso (T₁.induce {w₁}ᶜ) ⟨c₁, ha₁.ne⟩ (T₂.induce {w₂}ᶜ) ⟨c₂, ha₂.ne⟩) :
    RootedIso T₁ c₁ T₂ c₂ := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨_, _, hu₁⟩ := degree_eq_one_iff_existsUnique_adj.mp hw₁
  obtain ⟨_, _, hu₂⟩ := degree_eq_one_iff_existsUnique_adj.mp hw₂
  have hd : ∀ x : ({w₁}ᶜ : Set U₁), T₁.Adj w₁ x ↔ T₂.Adj w₂ (f x) := by
    intro x
    constructor
    · intro hx
      have : x = ⟨c₁, ha₁.ne⟩ := Subtype.ext ((hu₁ x.val hx).trans (hu₁ c₁ ha₁.symm).symm)
      subst this
      rw [hf]
      exact ha₂.symm
    · intro hy
      have hfx : f x = ⟨c₂, ha₂.ne⟩ := Subtype.ext ((hu₂ (f x).val hy).trans (hu₂ c₂ ha₂.symm).symm)
      have hx : x = ⟨c₁, ha₁.ne⟩ := f.injective (hfx.trans hf.symm)
      rw [hx]
      exact ha₁.symm
  obtain ⟨e, _, hother⟩ := extendDeleteIso_full w₁ w₂ f hd
  exact ⟨e, by rw [hother c₁ ha₁.ne, hf]⟩

theorem exists_leaf_ne {U : Type*} [Fintype U] {T : SimpleGraph U} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card U) (r : U) :
    ∃ v : U, v ≠ r ∧ T.degree v = 1 := by
  classical
  have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra! hall
  have hdeg (u : U) : (if u = r then 1 else 2) ≤ T.degree u := by
    split_ifs with hu
    · exact hT.connected.preconnected.degree_pos_of_nontrivial u
    · have hp := hT.connected.preconnected.degree_pos_of_nontrivial u
      have hne := hall u hu
      omega
  have hsum : ∑ u : U, (if u = r then 1 else 2) ≤ ∑ u : U, T.degree u :=
    Finset.sum_le_sum fun u _ => hdeg u
  have h1 : ∑ u : U, (if u = r then 1 else 2) = 2 * Fintype.card U - 1 := by
    have : ∑ u : U, (if u = r then 1 else 2) + 1 = ∑ _u : U, 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), if_pos rfl]
      have h2 : ∑ u ∈ Finset.univ.erase r, (if u = r then 1 else 2) =
          ∑ _u ∈ Finset.univ.erase r, 2 := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [if_neg (Finset.mem_erase.mp hu).1]
      rw [h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul]
      omega
    have h2 : ∑ _u : U, 2 = 2 * Fintype.card U := by
      simp [mul_comm]
    omega
  have h2 : ∑ u : U, T.degree u = 2 * (Fintype.card U - 1) := by
    rw [T.sum_degrees_eq_twice_card_edges]
    have he := hT.card_edgeFinset
    omega
  omega

theorem zz08 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent) :
    ∃ x : K.supp, G.degree x.val.val = 1 := by
  classical
  by_cases h1 : Fintype.card K.supp ≤ 1
  · have : Subsingleton K.supp := Fintype.card_le_one_iff_subsingleton.mp h1
    let r := branchRoot hG c K
    refine ⟨r, ?_⟩
    have hd : K.toSimpleGraph.degree r = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_neighborFinset] at hy
      exact hy.ne (Subsingleton.elim r y)
    have hbr := zz0a hG c K r
    have hpos : 1 ≤ G.degree r.val.val := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨c, (G.mem_neighborFinset _ _).mpr (zz07 hG c K).symm⟩
    have hif : (if r = branchRoot hG c K then 1 else 0) = 1 := if_pos rfl
    rw [hif] at hbr
    omega
  · have h2 : 2 ≤ Fintype.card K.supp := by omega
    obtain ⟨x, hxr, hx1⟩ := exists_leaf_ne (U := K.supp) (zz09 hG c K) h2 (branchRoot hG c K)
    refine ⟨x, ?_⟩
    have hbr := zz0a hG c K x
    rw [if_neg hxr, Nat.sub_zero] at hbr
    exact hbr.symm.trans (by convert hx1; exact Iff.rfl)

def IsCentroid {V : Type*} [Finite V] (G : SimpleGraph V) (c : V) : Prop :=
  ∀ K : (G.induce {c}ᶜ).ConnectedComponent, 2 * Nat.card K.supp ≤ Nat.card V

def IsStrictCentroid {V : Type*} [Finite V] (G : SimpleGraph V) (c : V) : Prop :=
  ∀ K : (G.induce {c}ᶜ).ConnectedComponent, 2 * Nat.card K.supp < Nat.card V

def edgeComponent {V : Type*} {G : SimpleGraph V} (p : G.Dart) :
    (G.induce {p.fst}ᶜ).ConnectedComponent :=
  (G.induce {p.fst}ᶜ).connectedComponentMk ⟨p.snd, p.snd_ne_fst⟩

def halfDart {V : Type*} [Finite V] (G : SimpleGraph V) (p : G.Dart) : Prop :=
  2 * Nat.card (edgeComponent p).supp = Nat.card V

noncomputable def isoDelete {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : V) : G.induce {c}ᶜ ≃g H.induce {e c}ᶜ where
  toEquiv := Equiv.subtypeEquiv e.toEquiv (fun x => by simp)
  map_rel_iff' := e.map_rel_iff

noncomputable def isoCompEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : V) :
    (G.induce {c}ᶜ).ConnectedComponent ≃ (H.induce {e c}ᶜ).ConnectedComponent where
  toFun := ConnectedComponent.map (isoDelete e c).toHom
  invFun := ConnectedComponent.map (isoDelete e c).symm.toHom
  left_inv K := by
    induction K using ConnectedComponent.ind with
    | h v => simp [ConnectedComponent.map_mk]
  right_inv L := by
    induction L using ConnectedComponent.ind with
    | h w => simp [ConnectedComponent.map_mk]

theorem zz13 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H) (c : V)
    (K : (G.induce {c}ᶜ).ConnectedComponent) :
    RootedIso K.toSimpleGraph (branchRoot hG c K)
      (isoCompEquiv e c K).toSimpleGraph (branchRoot hH (e c) (isoCompEquiv e c K)) := by
  let f := isoDelete e c
  let L := isoCompEquiv e c K
  have hmem (x : ({c}ᶜ : Set V)) : x ∈ K.supp ↔ f x ∈ L.supp := by
    change (G.induce {c}ᶜ).connectedComponentMk x = K ↔
      (H.induce {e c}ᶜ).connectedComponentMk (f x) = ConnectedComponent.map f.toHom K
    constructor
    · rintro rfl
      exact (ConnectedComponent.map_mk f.toHom x).symm
    · intro h
      have h1 := congrArg (ConnectedComponent.map f.symm.toHom) h
      have h2 : ConnectedComponent.map f.symm.toHom (ConnectedComponent.map f.toHom K) = K :=
        (isoCompEquiv e c).left_inv K
      rw [ConnectedComponent.map_mk, h2] at h1
      simpa using h1
  let isoK : K.toSimpleGraph ≃g L.toSimpleGraph := {
    toEquiv := Equiv.subtypeEquiv f.toEquiv hmem
    map_rel_iff' := fun {a b} => f.map_rel_iff (a := a.val) (b := b.val) }
  refine ⟨isoK, ?_⟩
  rw [← zz0g hH (e c) L]
  exact e.map_rel_iff.mpr (zz07 hG c K)

theorem zz10 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent) :
    Nat.card (isoCompEquiv e c K).supp = Nat.card K.supp := by
  let f := isoDelete e c
  let L := isoCompEquiv e c K
  have hmem (x : ({c}ᶜ : Set V)) : x ∈ K.supp ↔ f x ∈ L.supp := by
    change (G.induce {c}ᶜ).connectedComponentMk x = K ↔
      (H.induce {e c}ᶜ).connectedComponentMk (f x) = ConnectedComponent.map f.toHom K
    constructor
    · rintro rfl
      exact (ConnectedComponent.map_mk f.toHom x).symm
    · intro h
      have h1 := congrArg (ConnectedComponent.map f.symm.toHom) h
      have h2 : ConnectedComponent.map f.symm.toHom (ConnectedComponent.map f.toHom K) = K :=
        (isoCompEquiv e c).left_inv K
      rw [ConnectedComponent.map_mk, h2] at h1
      simpa using h1
  exact (Nat.card_congr (Equiv.subtypeEquiv f.toEquiv hmem)).symm

theorem zz0t {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : V) : IsStrictCentroid G c ↔ IsStrictCentroid H (e c) := by
  have hc : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  constructor
  · intro h L
    obtain ⟨K, rfl⟩ := (isoCompEquiv e c).surjective L
    rw [zz10, ← hc]
    exact h K
  · intro h K
    rw [hc, ← zz10 e c K]
    exact h (isoCompEquiv e c K)

theorem zz0l {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {c c' : V} (hc : IsStrictCentroid G c) (hc' : IsCentroid G c') : c' = c := by
  by_contra hne
  have hc0 : IsCentroid G c := fun K => (hc K).le
  have ⟨_, heq⟩ := centroids_adjacent hG hne hc0 hc'
  have hlt := hc ((G.induce {c}ᶜ).connectedComponentMk ⟨c', hne⟩)
  omega

theorem centroid_of_halfDart {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {p : G.Dart} (hp : halfDart G p) : IsCentroid G p.fst ∧ IsCentroid G p.snd := by
  have go (q : G.Dart) (hq : halfDart G q) : IsCentroid G q.fst := by
    intro J
    by_cases hJ : J = edgeComponent q
    · rw [hJ]; exact hq.le
    · have hdisj : branchSet J ⊆ (branchSet (edgeComponent q))ᶜ := by
        rintro x ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
        have hzw' : z = w := Subtype.ext hzw.symm
        subst hzw'
        exact hJ (hz.symm.trans hw)
      have hle := Set.ncard_le_ncard hdisj
      have hadd := Set.ncard_compl_add_ncard (branchSet (edgeComponent q))
      rw [branchSet_ncard] at hle
      rw [branchSet_ncard] at hadd
      change 2 * Nat.card (edgeComponent q).supp = Nat.card V at hq
      omega
  have hsym : halfDart G p.symm := by
    have hadd := across_card hG p.fst (edgeComponent p) (y := ⟨p.snd, p.snd_ne_fst⟩) rfl p.adj
    change 2 * Nat.card (edgeComponent p).supp = Nat.card V at hp
    change 2 * Nat.card (edgeComponent p.symm).supp = Nat.card V
    change Nat.card (edgeComponent p.symm).supp + Nat.card (edgeComponent p).supp = Nat.card V at hadd
    omega
  exact ⟨go p hp, go p.symm hsym⟩

theorem bicentroid_unique_pair {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {c c' : V} (hne : c' ≠ c) (hc : IsCentroid G c) (hc' : IsCentroid G c') :
    G.Adj c c' ∧
    (∀ x : V, IsCentroid G x ↔ x = c ∨ x = c') ∧
    (∀ p : G.Dart, halfDart G p ↔ (p.fst = c ∧ p.snd = c') ∨ (p.fst = c' ∧ p.snd = c)) := by
  have ⟨hadj, hhalf⟩ := centroids_adjacent hG hne hc hc'
  have hall : ∀ x : V, IsCentroid G x ↔ x = c ∨ x = c' := by
    intro x
    constructor
    · intro hx
      by_contra h
      push Not at h
      have ⟨hcx, _⟩ := centroids_adjacent hG h.1 hc hx
      have ⟨hc'x, _⟩ := centroids_adjacent hG h.2 hc' hx
      let w : G.Walk c c := Walk.cons hadj (Walk.cons hc'x (Walk.cons hcx.symm Walk.nil))
      have hcyc : w.IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨?_, ?_⟩
        · simp [Walk.cons_isPath_iff, h.1, hne, Ne.symm h.2]
        · simp [hne, Ne.symm h.1, Ne.symm h.2]
      exact hG.isAcyclic w hcyc
    · rintro (rfl | rfl)
      · exact hc
      · exact hc'
  refine ⟨hadj, hall, fun p => ?_⟩
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := centroid_of_halfDart hG hp
    rcases (hall p.fst).mp h1 with h1 | h1 <;> rcases (hall p.snd).mp h2 with h2 | h2
    · exact (p.fst_ne_snd (h1.trans h2.symm)).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (p.fst_ne_snd (h1.trans h2.symm)).elim
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have : p = ⟨(c, c'), hadj⟩ := Dart.ext _ _ (Prod.ext h1 h2)
      subst this
      exact hhalf
    · have : p = ⟨(c', c), hadj.symm⟩ := Dart.ext _ _ (Prod.ext h1 h2)
      subst this
      exact (centroids_adjacent hG hne.symm hc' hc).2

theorem zz00 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) {v : V} (hv : G.degree v = 1) : (G.induce {v}ᶜ).IsTree :=
  ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hv, hG.isAcyclic.induce _⟩

theorem zz0f {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    {v c : V} (hv : G.degree v = 1) (hvc : v ≠ c) :
    let G' := G.induce {v}ᶜ
    let hG' := zz00 hG hv
    let c' : ({v}ᶜ : Set V) := ⟨c, hvc.symm⟩
    let Kv := (G.induce {c}ᶜ).connectedComponentMk ⟨v, hvc⟩
    let ι : G'.induce {c'}ᶜ →g G.induce {c}ᶜ :=
      { toFun := fun x => ⟨x.val.val, fun h => x.prop (Subtype.ext h)⟩
        map_rel' := fun h => h }
    let proj : (G'.induce {c'}ᶜ).ConnectedComponent → (G.induce {c}ᶜ).ConnectedComponent :=
      ConnectedComponent.map ι
    Function.Injective proj ∧
    (∀ J, proj J ≠ Kv →
      RootedIso J.toSimpleGraph (branchRoot hG' c' J)
        (proj J).toSimpleGraph (branchRoot hG c (proj J))) ∧
    (∀ K, K ≠ Kv → ∃ J, proj J = K) ∧
    (Fintype.card Kv.supp = 1 → ∀ J, proj J ≠ Kv) ∧
    (2 ≤ Fintype.card Kv.supp →
      ∃ (hvne : (⟨⟨v, hvc⟩, rfl⟩ : Kv.supp) ≠ branchRoot hG c Kv) (J : (G'.induce {c'}ᶜ).ConnectedComponent),
        proj J = Kv ∧
        RootedIso J.toSimpleGraph (branchRoot hG' c' J)
          (Kv.toSimpleGraph.induce {⟨⟨v, hvc⟩, rfl⟩}ᶜ) ⟨branchRoot hG c Kv, hvne.symm⟩) := by
  classical
  intro G' hG' c' Kv ι proj
  have hι_inj : Function.Injective ι := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : ({c}ᶜ : Set V) => z.val) h))
  have hι_adj (a b : ({c'}ᶜ : Set ({v}ᶜ : Set V))) :
      (G.induce {c}ᶜ).Adj (ι a) (ι b) ↔ (G'.induce {c'}ᶜ).Adj a b := Iff.rfl
  have hKv_sub_conn (h2 : 2 ≤ Fintype.card Kv.supp) :
      (⟨⟨v, hvc⟩, rfl⟩ : Kv.supp) ≠ branchRoot hG c Kv ∧
      (Kv.toSimpleGraph.induce {⟨⟨v, hvc⟩, rfl⟩}ᶜ).Connected := by
    let r := branchRoot hG c Kv
    have hKvTree := zz09 hG c Kv
    have : Nontrivial Kv.supp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hrdeg : 2 ≤ G.degree r.val.val := by
      have hpos := hKvTree.connected.preconnected.degree_pos_of_nontrivial r
      have hbr := zz0a hG c Kv r
      have hif : (if r = branchRoot hG c Kv then 1 else 0) = 1 := if_pos rfl
      rw [hif] at hbr
      omega
    have hvne : (⟨⟨v, hvc⟩, rfl⟩ : Kv.supp) ≠ r := by
      intro heq
      have : v = r.val.val := congrArg (fun z : Kv.supp => z.val.val) heq
      rw [this] at hv
      omega
    have hvdeg : Kv.toSimpleGraph.degree ⟨⟨v, hvc⟩, rfl⟩ = 1 := by
      have hbr := zz0a hG c Kv ⟨⟨v, hvc⟩, rfl⟩
      rw [if_neg hvne, Nat.sub_zero] at hbr
      exact hbr.trans hv
    exact ⟨hvne, hKvTree.connected.induce_compl_singleton_of_degree_eq_one hvdeg⟩
  have hsame (a b : ({c'}ᶜ : Set ({v}ᶜ : Set V)))
      (heq : (G.induce {c}ᶜ).connectedComponentMk (ι a) = (G.induce {c}ᶜ).connectedComponentMk (ι b)) :
      (G'.induce {c'}ᶜ).connectedComponentMk a = (G'.induce {c'}ᶜ).connectedComponentMk b := by
    let K := (G.induce {c}ᶜ).connectedComponentMk (ι a)
    by_cases hK : K = Kv
    · have haK : ι a ∈ Kv.supp := hK
      have hbK : ι b ∈ Kv.supp := heq.symm.trans hK
      have h2 : 2 ≤ Fintype.card Kv.supp := by
        have hne : (⟨ι a, haK⟩ : Kv.supp) ≠ ⟨⟨v, hvc⟩, rfl⟩ := by
          intro h
          exact a.val.prop (congrArg (fun z : Kv.supp => z.val.val) h)
        exact Fintype.one_lt_card_iff.mpr ⟨⟨ι a, haK⟩, ⟨⟨v, hvc⟩, rfl⟩, hne⟩
      have hconn := (hKv_sub_conn h2).2
      let a' : ({(⟨⟨v, hvc⟩, rfl⟩ : Kv.supp)}ᶜ : Set Kv.supp) :=
        ⟨⟨ι a, haK⟩, fun h => a.val.prop (congrArg (fun z : Kv.supp => z.val.val) h)⟩
      let b' : ({(⟨⟨v, hvc⟩, rfl⟩ : Kv.supp)}ᶜ : Set Kv.supp) :=
        ⟨⟨ι b, hbK⟩, fun h => b.val.prop (congrArg (fun z : Kv.supp => z.val.val) h)⟩
      let g : Kv.toSimpleGraph.induce {⟨⟨v, hvc⟩, rfl⟩}ᶜ →g G'.induce {c'}ᶜ := {
        toFun := fun x => ⟨⟨x.val.val.val, fun h => x.prop (Subtype.ext (Subtype.ext h))⟩,
          fun h => x.val.val.prop (congrArg Subtype.val h)⟩
        map_rel' := fun h => h }
      have hreach := (hconn.preconnected a' b').map g
      have hga : g a' = a := Subtype.ext (Subtype.ext rfl)
      have hgb : g b' = b := Subtype.ext (Subtype.ext rfl)
      rw [hga, hgb] at hreach
      exact ConnectedComponent.sound hreach
    · have hreach := (K.reachable_of_mem_supp rfl heq.symm)
      let g : K.toSimpleGraph →g G'.induce {c'}ᶜ := {
        toFun := fun x => ⟨⟨x.val.val, fun h => hK (by
          have : x.val = ⟨v, hvc⟩ := Subtype.ext h
          exact x.prop.symm.trans (by rw [this]))⟩,
          fun h => x.val.prop (congrArg Subtype.val h)⟩
        map_rel' := fun h => h }
      have hreach' := (K.connected_toSimpleGraph ⟨ι a, rfl⟩ ⟨ι b, heq.symm⟩).map g
      have hga : g ⟨ι a, rfl⟩ = a := Subtype.ext (Subtype.ext rfl)
      have hgb : g ⟨ι b, heq.symm⟩ = b := Subtype.ext (Subtype.ext rfl)
      rw [hga, hgb] at hreach'
      exact ConnectedComponent.sound hreach'
  have hinj : Function.Injective proj := by
    intro J₁ J₂ h
    induction J₁ using ConnectedComponent.ind with
    | h a =>
      induction J₂ using ConnectedComponent.ind with
      | h b =>
        simp only [proj, ConnectedComponent.map_mk] at h
        exact hsame a b h
  refine ⟨hinj, ?_, ?_, ?_, ?_⟩
  · intro J hne
    let K := proj J
    have hvnot (x : K.supp) : x.val.val ≠ v := by
      intro h
      have : x.val = ⟨v, hvc⟩ := Subtype.ext h
      exact hne (x.prop.symm.trans (by rw [this]))
    let toK : J.supp → K.supp := fun a =>
      ⟨ι a.val, by
        change (G.induce {c}ᶜ).connectedComponentMk (ι a.val) = proj J
        rw [← ConnectedComponent.map_mk ι a.val, a.prop]⟩
    have hbij : Function.Bijective toK := by
      constructor
      · intro a b h
        exact Subtype.ext (hι_inj (congrArg Subtype.val h))
      · intro x
        let u : ({c'}ᶜ : Set ({v}ᶜ : Set V)) := ⟨⟨x.val.val, hvnot x⟩, fun h => x.val.prop (congrArg Subtype.val h)⟩
        have hpu : proj ((G'.induce {c'}ᶜ).connectedComponentMk u) = K := by
          change (G.induce {c}ᶜ).connectedComponentMk x.val = K
          exact x.prop
        have huJ : u ∈ J.supp := hinj hpu
        exact ⟨⟨u, huJ⟩, Subtype.ext (Subtype.ext rfl)⟩
    let iso : J.toSimpleGraph ≃g K.toSimpleGraph :=
      { toEquiv := Equiv.ofBijective toK hbij
        map_rel_iff' := fun {a b} => Iff.rfl }
    refine ⟨iso, ?_⟩
    rw [← zz0g hG c K]
    exact zz07 hG' c' J
  · intro K hne
    obtain ⟨z, hz⟩ := K.nonempty_supp
    have hzv : z.val ≠ v := by
      intro h
      have : z = ⟨v, hvc⟩ := Subtype.ext h
      exact hne (hz.symm.trans (by rw [this]))
    let u : ({c'}ᶜ : Set ({v}ᶜ : Set V)) := ⟨⟨z.val, hzv⟩, fun h => z.prop (congrArg Subtype.val h)⟩
    exact ⟨(G'.induce {c'}ᶜ).connectedComponentMk u, by
      change (G.induce {c}ᶜ).connectedComponentMk z = K; exact hz⟩
  · intro h1 J hJ
    obtain ⟨a, ha⟩ := J.nonempty_supp
    have haK : ι a ∈ Kv.supp := by
      change (G.induce {c}ᶜ).connectedComponentMk (ι a) = Kv
      rw [← ConnectedComponent.map_mk ι a, ha]
      exact hJ
    have : Subsingleton Kv.supp := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have heq : (⟨ι a, haK⟩ : Kv.supp) = ⟨⟨v, hvc⟩, rfl⟩ := Subsingleton.elim _ _
    exact a.val.prop (congrArg (fun z : Kv.supp => z.val.val) heq)
  · intro h2
    obtain ⟨hvne, _⟩ := hKv_sub_conn h2
    let r := branchRoot hG c Kv
    have hrv : r.val.val ≠ v := fun h => hvne (Subtype.ext (Subtype.ext h.symm))
    let u : ({c'}ᶜ : Set ({v}ᶜ : Set V)) := ⟨⟨r.val.val, hrv⟩, fun h => r.val.prop (congrArg Subtype.val h)⟩
    let J := (G'.induce {c'}ᶜ).connectedComponentMk u
    have hJ : proj J = Kv := by
      change (G.induce {c}ᶜ).connectedComponentMk r.val = Kv
      exact r.prop
    refine ⟨hvne, J, hJ, ?_⟩
    let toSub : J.supp → ({(⟨⟨v, hvc⟩, rfl⟩ : Kv.supp)}ᶜ : Set Kv.supp) := fun a =>
      ⟨⟨ι a.val, by
        change (G.induce {c}ᶜ).connectedComponentMk (ι a.val) = Kv
        rw [← ConnectedComponent.map_mk ι a.val, a.prop]
        exact hJ⟩,
        fun h => a.val.val.prop (congrArg (fun z : Kv.supp => z.val.val) h)⟩
    have hbij : Function.Bijective toSub := by
      constructor
      · intro a b h
        exact Subtype.ext (hι_inj (congrArg (fun z => z.val.val) h))
      · rintro ⟨x, hx⟩
        have hxv : x.val.val ≠ v := fun h => hx (Subtype.ext (Subtype.ext h))
        let w : ({c'}ᶜ : Set ({v}ᶜ : Set V)) := ⟨⟨x.val.val, hxv⟩, fun h => x.val.prop (congrArg Subtype.val h)⟩
        have hpw : proj ((G'.induce {c'}ᶜ).connectedComponentMk w) = Kv := by
          change (G.induce {c}ᶜ).connectedComponentMk x.val = Kv
          exact x.prop
        have hwJ : w ∈ J.supp := hinj (hpw.trans hJ.symm)
        exact ⟨⟨w, hwJ⟩, Subtype.ext (Subtype.ext (Subtype.ext rfl))⟩
    let iso : J.toSimpleGraph ≃g Kv.toSimpleGraph.induce {⟨⟨v, hvc⟩, rfl⟩}ᶜ :=
      { toEquiv := Equiv.ofBijective toSub hbij
        map_rel_iff' := fun {a b} => Iff.rfl }
    refine ⟨iso, ?_⟩
    have hroot : branchRoot hG' c' J = ⟨u, rfl⟩ := by
      symm
      rw [← zz0g hG' c' J]
      exact zz07 hG c Kv
    rw [hroot]
    exact Subtype.ext (Subtype.ext (Subtype.ext rfl))

theorem equiv_of_rooted_counts {A B : Type*} [Fintype A] [Fintype B]
    {UA : A → Type} {UB : B → Type}
    (FA : ∀ a, SimpleGraph (UA a)) (rA : ∀ a, UA a)
    (FB : ∀ b, SimpleGraph (UB b)) (rB : ∀ b, UB b)
    (hcntA : ∀ a₀ : A,
      Nat.card {a : A // RootedIso (FA a) (rA a) (FA a₀) (rA a₀)} =
      Nat.card {b : B // RootedIso (FB b) (rB b) (FA a₀) (rA a₀)})
    (hcntB : ∀ b₀ : B,
      Nat.card {a : A // RootedIso (FA a) (rA a) (FB b₀) (rB b₀)} =
      Nat.card {b : B // RootedIso (FB b) (rB b) (FB b₀) (rB b₀)}) :
    ∃ p : A ≃ B, ∀ a, RootedIso (FA a) (rA a) (FB (p a)) (rB (p a)) := by
  classical
  let rel : (A ⊕ B) → (A ⊕ B) → Prop
    | Sum.inl a₁, Sum.inl a₂ => RootedIso (FA a₁) (rA a₁) (FA a₂) (rA a₂)
    | Sum.inl a, Sum.inr b => RootedIso (FA a) (rA a) (FB b) (rB b)
    | Sum.inr b, Sum.inl a => RootedIso (FB b) (rB b) (FA a) (rA a)
    | Sum.inr b₁, Sum.inr b₂ => RootedIso (FB b₁) (rB b₁) (FB b₂) (rB b₂)
  have hrel : Equivalence rel := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (a | b) <;> exact RootedIso.refl _ _
    · rintro (a₁ | b₁) (a₂ | b₂) h <;> exact h.symm
    · rintro (a₁ | b₁) (a₂ | b₂) (a₃ | b₃) h₁ h₂ <;> exact h₁.trans h₂
  let S : Setoid (A ⊕ B) := ⟨rel, hrel⟩
  let fA : A → Quotient S := fun a => Quotient.mk S (Sum.inl a)
  let fB : B → Quotient S := fun b => Quotient.mk S (Sum.inr b)
  have hfib (q : Quotient S) :
      Fintype.card {a : A // fA a = q} = Fintype.card {b : B // fB b = q} := by
    induction q using Quotient.ind with
    | _ x =>
      cases x with
      | inl a₀ =>
        have h := hcntA a₀
        simp only [Nat.card_eq_fintype_card] at h
        refine (Fintype.card_congr (Equiv.subtypeEquivRight fun a => ?_)).trans
          (h.trans (Fintype.card_congr (Equiv.subtypeEquivRight fun b => ?_)))
        · exact @Quotient.eq _ S (Sum.inl a) (Sum.inl a₀)
        · exact (@Quotient.eq _ S (Sum.inr b) (Sum.inl a₀)).symm
      | inr b₀ =>
        have h := hcntB b₀
        simp only [Nat.card_eq_fintype_card] at h
        refine (Fintype.card_congr (Equiv.subtypeEquivRight fun a => ?_)).trans
          (h.trans (Fintype.card_congr (Equiv.subtypeEquivRight fun b => ?_)))
        · exact @Quotient.eq _ S (Sum.inl a) (Sum.inr b₀)
        · exact (@Quotient.eq _ S (Sum.inr b) (Sum.inr b₀)).symm
  let θ : (Σ q : Quotient S, {a : A // fA a = q}) ≃
      (Σ q : Quotient S, {b : B // fB b = q}) :=
    Equiv.sigmaCongrRight fun q => Fintype.equivOfCardEq (hfib q)
  let p : A ≃ B := ((Equiv.sigmaFiberEquiv fA).symm.trans θ).trans (Equiv.sigmaFiberEquiv fB)
  refine ⟨p, fun a => ?_⟩
  have hq : fB (p a) = fA a :=
    (Fintype.equivOfCardEq (hfib (fA a)) ⟨a, rfl⟩).prop
  exact (@Quotient.exact _ S (Sum.inl a) (Sum.inr (p a)) hq.symm)

end KellyTree


namespace KellyTree

open SimpleGraph ReconstructionConjecture
open scoped BigOperators Classical

noncomputable def branchCount {V U : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsTree) (c : V) (F : SimpleGraph U) (r : U) : ℕ :=
  Nat.card {K : (G.induce {c}ᶜ).ConnectedComponent //
    RootedIso K.toSimpleGraph (branchRoot hG c K) F r}

theorem branchCount_iso {V W U : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (c : V) (F : SimpleGraph U) (r : U) :
    branchCount hG c F r = branchCount hH (e c) F r := by
  refine Nat.card_congr (Equiv.subtypeEquiv (isoCompEquiv e c) fun K => ?_)
  have hr := zz13 hG hH e c K
  exact ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩

noncomputable def strictBranchCount {V U : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (F : SimpleGraph U) (r : U) : ℕ :=
  ∑ c : V, if IsStrictCentroid G c then branchCount hG c F r else 0

theorem strictBranchCount_eq {V U : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) {c₀ : V} (hc₀ : IsStrictCentroid G c₀)
    (F : SimpleGraph U) (r : U) :
    strictBranchCount hG F r = branchCount hG c₀ F r := by
  unfold strictBranchCount
  rw [Finset.sum_eq_single c₀]
  · simp [hc₀]
  · intro c _ hne
    rw [if_neg]
    intro hc
    exact hne (zz0l hG hc₀ (fun K => (hc K).le))
  · intro h
    exact (h (Finset.mem_univ c₀)).elim

theorem strictBranchCount_iso {V W U : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (F : SimpleGraph U) (r : U) :
    strictBranchCount hG F r = strictBranchCount hH F r := by
  unfold strictBranchCount
  refine Fintype.sum_equiv e.toEquiv _ _ fun c => ?_
  simp only [RelIso.coe_fn_toEquiv]
  by_cases hc : IsStrictCentroid G c
  · rw [if_pos hc, if_pos ((zz0t e c).mp hc)]
    exact branchCount_iso hG hH e c F r
  · rw [if_neg hc, if_neg (mt (zz0t e c).mpr hc)]

noncomputable def rootedLeafCount {U : Type*} [Fintype U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (r : U) : ℕ :=
  if Fintype.card U = 1 then 1 else Nat.card {u : U // u ≠ r ∧ F.degree u = 1}

theorem branch_leaf_card_eq {V U : Type*} [Fintype V] [Fintype U]
    {G : SimpleGraph V} {F : SimpleGraph U} [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hG : G.IsTree) (c : V) (K : (G.induce {c}ᶜ).ConnectedComponent) (r : U)
    (hiso : RootedIso K.toSimpleGraph (branchRoot hG c K) F r) :
    Nat.card {x : K.supp // G.degree x.val.val = 1} = rootedLeafCount F r := by
  classical
  obtain ⟨e, he⟩ := hiso
  have hcard : Fintype.card K.supp = Fintype.card U := Fintype.card_congr e.toEquiv
  unfold rootedLeafCount
  by_cases h1 : Fintype.card U = 1
  · rw [if_pos h1]
    have : Subsingleton K.supp := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨x, hx⟩ := zz08 hG c K
    have : Unique {x : K.supp // G.degree x.val.val = 1} :=
      { default := ⟨x, hx⟩
        uniq := fun y => Subtype.ext (Subsingleton.elim _ _) }
    exact Nat.card_unique
  · rw [if_neg h1]
    have h2 : 2 ≤ Fintype.card K.supp := by
      have hpos : 0 < Fintype.card K.supp := Fintype.card_pos_iff.mpr ⟨branchRoot hG c K⟩
      omega
    have : Nontrivial K.supp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hrdeg : 2 ≤ G.degree (branchRoot hG c K).val.val := by
      have hpos := (zz09 hG c K).connected.preconnected.degree_pos_of_nontrivial
        (branchRoot hG c K)
      have hbr := zz0a hG c K (branchRoot hG c K)
      rw [if_pos rfl] at hbr
      omega
    refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun x => ?_)
    simp only [RelIso.coe_fn_toEquiv]
    have hbr := zz0a hG c K x
    have hdeg := iso_degree_eq e x
    constructor
    · intro hx
      have hne : x ≠ branchRoot hG c K := by
        rintro rfl; omega
      rw [if_neg hne, Nat.sub_zero] at hbr
      refine ⟨fun h => hne (e.injective (h.trans he.symm)), ?_⟩
      rw [hdeg]
      exact (by convert hbr.trans hx)
    · rintro ⟨hne, hfx⟩
      have hne' : x ≠ branchRoot hG c K := fun h => hne (by rw [h, he])
      rw [if_neg hne', Nat.sub_zero] at hbr
      rw [hdeg] at hfx
      exact hbr.symm.trans (by convert hfx)

theorem branch_leaf_card_lt_total {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (c : V)
    (hdeg : 2 ≤ G.degree c) (K : (G.induce {c}ᶜ).ConnectedComponent) :
    Nat.card {x : K.supp // G.degree x.val.val = 1} < Nat.card {v : V // G.degree v = 1} := by
  classical
  let r := branchRoot hG c K
  have hncard : 2 ≤ (G.neighborFinset c).card := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  have hmem : r.val.val ∈ G.neighborFinset c :=
    (G.mem_neighborFinset _ _).mpr (zz07 hG c K)
  have hne : ((G.neighborFinset c).erase r.val.val).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hmem]
    omega
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hyr, hyadj⟩ := Finset.mem_erase.mp hy
  have hcy : G.Adj c y := (G.mem_neighborFinset _ _).mp hyadj
  let K' := (G.induce {c}ᶜ).connectedComponentMk ⟨y, hcy.ne'⟩
  have hKK' : K' ≠ K := by
    intro heq
    have : (⟨y, hcy.ne'⟩ : ({c}ᶜ : Set V)) ∈ K.supp := heq
    have hr' := (zz0g hG c K ⟨⟨y, hcy.ne'⟩, this⟩).mp hcy
    exact hyr (congrArg (fun z : K.supp => z.val.val) hr')
  obtain ⟨w, hw⟩ := zz08 hG c K'
  let f : {x : K.supp // G.degree x.val.val = 1} → {v : V // G.degree v = 1} :=
    fun x => ⟨x.val.val.val, x.prop⟩
  have hfinj : Function.Injective f := fun a b h =>
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : {v : V // G.degree v = 1} => z.val) h)))
  have hmiss : ⟨w.val.val, hw⟩ ∉ Set.range f := by
    rintro ⟨a, ha⟩
    have hval : a.val.val = w.val :=
      Subtype.ext (congrArg (fun z : {v : V // G.degree v = 1} => z.val) ha)
    exact hKK' (w.prop.symm.trans (hval ▸ a.val.prop))
  simp only [Nat.card_eq_fintype_card]
  have hle : (Finset.univ.image f).card < (Finset.univ : Finset {v : V // G.degree v = 1}).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq => hmiss ?_⟩
    have hm : (⟨w.val.val, hw⟩ : {v : V // G.degree v = 1}) ∈ Finset.univ.image f := by
      rw [heq]; exact Finset.mem_univ _
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
    exact ⟨a, ha⟩
  rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Finset.card_univ] at hle
  exact hle

noncomputable def delBranchMatch {V U : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (c : V)
    (K : (G.induce {c}ᶜ).ConnectedComponent) (F : SimpleGraph U) (r : U) : ℕ :=
  Nat.card {x : K.supp // ∃ (hne : x ≠ branchRoot hG c K),
    K.toSimpleGraph.degree x = 1 ∧
    RootedIso (K.toSimpleGraph.induce {x}ᶜ) ⟨branchRoot hG c K, hne.symm⟩ F r}

theorem delBranchMatch_congr {V W U : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsTree) (hH : H.IsTree) (c : V) (d : W)
    (K : (G.induce {c}ᶜ).ConnectedComponent) (L : (H.induce {d}ᶜ).ConnectedComponent)
    (F : SimpleGraph U) (r : U)
    (hiso : RootedIso K.toSimpleGraph (branchRoot hG c K) L.toSimpleGraph (branchRoot hH d L)) :
    delBranchMatch hG c K F r = delBranchMatch hH d L F r := by
  classical
  obtain ⟨e, he⟩ := hiso
  unfold delBranchMatch
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun x => ?_)
  simp only [RelIso.coe_fn_toEquiv]
  constructor
  · rintro ⟨hne, hdeg, hsub⟩
    have hne' : e x ≠ branchRoot hH d L := fun h => hne (e.injective (h.trans he.symm))
    refine ⟨hne', ?_, ?_⟩
    · have := iso_degree_eq e x
      exact (by convert this.trans hdeg)
    · have hdel : RootedIso (K.toSimpleGraph.induce {x}ᶜ) ⟨branchRoot hG c K, hne.symm⟩
          (L.toSimpleGraph.induce {e x}ᶜ) ⟨branchRoot hH d L, hne'.symm⟩ :=
        ⟨isoDelete e x, Subtype.ext he⟩
      exact hdel.symm.trans hsub
  · rintro ⟨hne', hdeg', hsub'⟩
    have hne : x ≠ branchRoot hG c K := fun h => hne' (by rw [h, he])
    refine ⟨hne, ?_, ?_⟩
    · have := iso_degree_eq e x
      exact (by convert this.symm.trans hdeg')
    · have hdel : RootedIso (K.toSimpleGraph.induce {x}ᶜ) ⟨branchRoot hG c K, hne.symm⟩
          (L.toSimpleGraph.induce {e x}ᶜ) ⟨branchRoot hH d L, hne'.symm⟩ :=
        ⟨isoDelete e x, Subtype.ext he⟩
      exact hdel.trans hsub'

theorem sum_leaves_branchCount {V U : Type*} [Fintype V] [Fintype U]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (c : V)
    (hdeg : 2 ≤ G.degree c) (F : SimpleGraph U) [DecidableRel F.Adj] (r : U) :
    (∑ v : {v : V // G.degree v = 1},
      branchCount (zz00 hG v.prop)
        ⟨c, fun h => by have hv := v.prop; rw [h] at hdeg; omega⟩ F r) =
    branchCount hG c F r *
      (Nat.card {v : V // G.degree v = 1} - rootedLeafCount F r) +
    ∑ K : {K : (G.induce {c}ᶜ).ConnectedComponent // Nat.card K.supp = Fintype.card U + 1},
      delBranchMatch hG c K.val F r := by
  classical
  have hvc_of (v : {v : V // G.degree v = 1}) : v.val ≠ c := by
    intro h; have hv := v.prop; rw [h] at hv; omega
  have hterm (v : {v : V // G.degree v = 1}) :
      branchCount (zz00 hG v.prop) ⟨c, (hvc_of v).symm⟩ F r =
      (∑ K : (G.induce {c}ᶜ).ConnectedComponent,
        if K ≠ (G.induce {c}ᶜ).connectedComponentMk ⟨v.val, hvc_of v⟩ ∧
            RootedIso K.toSimpleGraph (branchRoot hG c K) F r then 1 else 0) +
      (let Kv := (G.induce {c}ᶜ).connectedComponentMk ⟨v.val, hvc_of v⟩
       if ∃ (hne : (⟨⟨v.val, hvc_of v⟩, rfl⟩ : Kv.supp) ≠ branchRoot hG c Kv),
            RootedIso (Kv.toSimpleGraph.induce {⟨⟨v.val, hvc_of v⟩, rfl⟩}ᶜ)
              ⟨branchRoot hG c Kv, hne.symm⟩ F r then 1 else 0) := by
    let hvc := hvc_of v
    let G' := G.induce {v.val}ᶜ
    let hG' := zz00 hG v.prop
    let c' : ({v.val}ᶜ : Set V) := ⟨c, hvc.symm⟩
    let Kv := (G.induce {c}ᶜ).connectedComponentMk ⟨v.val, hvc⟩
    let ι : G'.induce {c'}ᶜ →g G.induce {c}ᶜ :=
      { toFun := fun x => ⟨x.val.val, fun h => x.prop (Subtype.ext h)⟩
        map_rel' := fun h => h }
    let proj : (G'.induce {c'}ᶜ).ConnectedComponent → (G.induce {c}ᶜ).ConnectedComponent :=
      ConnectedComponent.map ι
    obtain ⟨hinj, hother, hsurj, hcard1, hcard2⟩ := zz0f hG v.prop hvc
    have hsplit : branchCount hG' c' F r =
        (∑ J : (G'.induce {c'}ᶜ).ConnectedComponent,
          if proj J ≠ Kv ∧ RootedIso J.toSimpleGraph (branchRoot hG' c' J) F r then 1 else 0) +
        (∑ J : (G'.induce {c'}ᶜ).ConnectedComponent,
          if proj J = Kv ∧ RootedIso J.toSimpleGraph (branchRoot hG' c' J) F r then 1 else 0) := by
      unfold branchCount
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      by_cases hJ : proj J = Kv <;> by_cases hr : RootedIso J.toSimpleGraph (branchRoot hG' c' J) F r
      · rw [if_pos hr, if_neg (fun h => h.1 hJ), if_pos ⟨hJ, hr⟩, Nat.zero_add]
      · rw [if_neg hr, if_neg (fun h => hr h.2), if_neg (fun h => hr h.2)]
      · rw [if_pos hr, if_pos ⟨hJ, hr⟩, if_neg (fun h => hJ h.1), Nat.add_zero]
      · rw [if_neg hr, if_neg (fun h => hr h.2), if_neg (fun h => hr h.2)]
    rw [hsplit]
    congr 1
    · have hL : (∑ J : (G'.induce {c'}ᶜ).ConnectedComponent,
          if proj J ≠ Kv ∧ RootedIso J.toSimpleGraph (branchRoot hG' c' J) F r then 1 else 0) =
          ∑ J ∈ Finset.univ.filter (fun J => proj J ≠ Kv),
            if RootedIso J.toSimpleGraph (branchRoot hG' c' J) F r then 1 else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun J _ => ?_
        by_cases hJ : proj J = Kv <;> simp [hJ]
      have hR : (∑ K : (G.induce {c}ᶜ).ConnectedComponent,
          if K ≠ Kv ∧ RootedIso K.toSimpleGraph (branchRoot hG c K) F r then 1 else 0) =
          ∑ K ∈ Finset.univ.filter (fun K => K ≠ Kv),
            if RootedIso K.toSimpleGraph (branchRoot hG c K) F r then 1 else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun K _ => ?_
        by_cases hK : K = Kv <;> simp [hK]
      rw [hL, hR]
      refine Finset.sum_bij (fun J _ => proj J)
        (fun J hJ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hJ).2⟩)
        (fun _ _ _ _ h => hinj h)
        (fun K hK => by
          obtain ⟨J, hJ⟩ := hsurj K (Finset.mem_filter.mp hK).2
          have hJ' : proj J = K := hJ
          exact ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ' ▸ (Finset.mem_filter.mp hK).2⟩, hJ'⟩)
        (fun J hJ => by
          have hr := hother J (Finset.mem_filter.mp hJ).2
          have hiff : RootedIso J.toSimpleGraph (branchRoot hG' c' J) F r ↔
              RootedIso (proj J).toSimpleGraph (branchRoot hG c (proj J)) F r :=
            ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩
          simp [hiff])
    · by_cases h1 : Nat.card Kv.supp ≤ 1
      · have hpos : 0 < Nat.card Kv.supp := Nat.card_pos_iff.mpr ⟨⟨⟨⟨v.val, hvc⟩, rfl⟩⟩, inferInstance⟩
        have heq1 : Fintype.card Kv.supp = 1 := by rw [← Nat.card_eq_fintype_card]; omega
        have : Subsingleton Kv.supp := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hLHS : (∑ J : (G'.induce {c'}ᶜ).ConnectedComponent,
            if proj J = Kv ∧ RootedIso J.toSimpleGraph (branchRoot hG' c' J) F r then 1 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro J _
          rw [if_neg]
          rintro ⟨hJ, _⟩
          exact hcard1 heq1 J hJ
        rw [hLHS, if_neg]
        rintro ⟨hne, _⟩
        exact hne (Subsingleton.elim _ _)
      · have h2 : 2 ≤ Fintype.card Kv.supp := by rw [← Nat.card_eq_fintype_card]; omega
        obtain ⟨hvne, J₀, hJ₀, hiso₀⟩ := hcard2 h2
        have hJ₀' : proj J₀ = Kv := hJ₀
        rw [Finset.sum_eq_single J₀]
        · have hiff : RootedIso J₀.toSimpleGraph (branchRoot hG' c' J₀) F r ↔
              ∃ (hne : (⟨⟨v.val, hvc⟩, rfl⟩ : Kv.supp) ≠ branchRoot hG c Kv),
                RootedIso (Kv.toSimpleGraph.induce {⟨⟨v.val, hvc⟩, rfl⟩}ᶜ)
                  ⟨branchRoot hG c Kv, hne.symm⟩ F r := by
            constructor
            · intro h
              exact ⟨hvne, hiso₀.symm.trans h⟩
            · rintro ⟨_, h⟩
              exact hiso₀.trans h
          simp [hJ₀', hiff, Kv]
        · intro J _ hne
          rw [if_neg]
          rintro ⟨hJ, _⟩
          exact hne (hinj (hJ.trans hJ₀.symm))
        · intro h
          exact (h (Finset.mem_univ J₀)).elim
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    have hK (K : (G.induce {c}ᶜ).ConnectedComponent) :
        (∑ v : {v : V // G.degree v = 1},
          if K ≠ (G.induce {c}ᶜ).connectedComponentMk ⟨v.val, hvc_of v⟩ ∧
              RootedIso K.toSimpleGraph (branchRoot hG c K) F r then 1 else 0) =
        if RootedIso K.toSimpleGraph (branchRoot hG c K) F r then
          Nat.card {v : V // G.degree v = 1} - rootedLeafCount F r else 0 := by
      by_cases hr : RootedIso K.toSimpleGraph (branchRoot hG c K) F r
      · rw [if_pos hr]
        simp_rw [hr, and_true]
        let p : {v : V // G.degree v = 1} → Prop :=
          fun v => K = (G.induce {c}ᶜ).connectedComponentMk ⟨v.val, hvc_of v⟩
        have hcomp : (∑ v : {v : V // G.degree v = 1}, if ¬ p v then 1 else 0) +
            (∑ v : {v : V // G.degree v = 1}, if p v then 1 else 0) =
            Fintype.card {v : V // G.degree v = 1} := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ v : {v : V // G.degree v = 1},
              (if ¬ p v then (1 : ℕ) else 0) + (if p v then 1 else 0) = 1 := fun v => by
            by_cases h : p v <;> simp [h]
          simp_rw [h1]
          simp
        have hpin : (∑ v : {v : V // G.degree v = 1}, if p v then 1 else 0) = rootedLeafCount F r := by
          rw [← Finset.card_filter, ← Fintype.card_subtype]
          rw [← branch_leaf_card_eq hG c K r hr, Nat.card_eq_fintype_card]
          refine Fintype.card_congr
            { toFun := fun v => ⟨⟨⟨v.val.val, hvc_of v.val⟩, v.prop.symm⟩, v.val.prop⟩
              invFun := fun x => ⟨⟨x.val.val.val, x.prop⟩, x.val.prop.symm⟩
              left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
              right_inv := fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl)) }
        rw [Nat.card_eq_fintype_card]
        change (∑ v : {v : V // G.degree v = 1}, if ¬ p v then 1 else 0) = _
        omega
      · rw [if_neg hr]
        simp [hr]
    simp_rw [hK]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    unfold branchCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [← Finset.card_filter, ← Fintype.card_subtype]
    have hR : (∑ K : {K : (G.induce {c}ᶜ).ConnectedComponent // Nat.card K.supp = Fintype.card U + 1},
        delBranchMatch hG c K.val F r) =
        Fintype.card (Σ K : {K : (G.induce {c}ᶜ).ConnectedComponent // Nat.card K.supp = Fintype.card U + 1},
          {x : K.val.supp // ∃ (hne : x ≠ branchRoot hG c K.val),
            K.val.toSimpleGraph.degree x = 1 ∧
            RootedIso (K.val.toSimpleGraph.induce {x}ᶜ) ⟨branchRoot hG c K.val, hne.symm⟩ F r}) := by
      rw [Fintype.card_sigma]
      refine Finset.sum_congr rfl fun K _ => ?_
      unfold delBranchMatch
      rw [Nat.card_eq_fintype_card]
    rw [hR]
    refine Fintype.card_congr
      { toFun := fun v =>
          let Kv := (G.induce {c}ᶜ).connectedComponentMk ⟨v.val.val, hvc_of v.val⟩
          let x : Kv.supp := ⟨⟨v.val.val, hvc_of v.val⟩, rfl⟩
          have hne : x ≠ branchRoot hG c Kv := v.prop.choose
          have hiso : RootedIso (Kv.toSimpleGraph.induce {x}ᶜ) ⟨branchRoot hG c Kv, hne.symm⟩ F r :=
            v.prop.choose_spec
          have hcard : Nat.card Kv.supp = Fintype.card U + 1 := by
            have h1 : Nat.card ({x}ᶜ : Set Kv.supp) = Nat.card U := hiso.nat_card_eq
            rw [Nat.card_eq_fintype_card, Fintype.card_compl_set,
              @Fintype.card_unique ({x} : Set Kv.supp), Nat.card_eq_fintype_card] at h1
            rw [Nat.card_eq_fintype_card]
            have hpos : 1 ≤ Fintype.card Kv.supp := Fintype.card_pos_iff.mpr ⟨x⟩
            omega
          have hdegx : Kv.toSimpleGraph.degree x = 1 := by
            have hbr := zz0a hG c Kv x
            rw [if_neg hne, Nat.sub_zero] at hbr
            exact hbr.trans v.val.prop
          ⟨⟨Kv, hcard⟩, ⟨x, ⟨hne, hdegx, hiso⟩⟩⟩
        invFun := fun ⟨⟨K, _⟩, ⟨⟨x, hx⟩, hprop⟩⟩ =>
          have hdegG : G.degree x.val = 1 := by
            obtain ⟨hne, hdegK, _⟩ := hprop
            have hbr := zz0a hG c K ⟨x, hx⟩
            rw [if_neg hne, Nat.sub_zero] at hbr
            exact hbr.symm.trans hdegK
          ⟨⟨x.val, hdegG⟩, by
            obtain ⟨hne, _, hiso⟩ := hprop
            change (G.induce {c}ᶜ).connectedComponentMk x = K at hx
            subst hx
            exact ⟨hne, hiso⟩⟩
        left_inv := fun v => Subtype.ext (Subtype.ext rfl)
        right_inv := fun ⟨⟨K, hcard⟩, ⟨⟨x, hx⟩, hprop⟩⟩ => by
          change (G.induce {c}ᶜ).connectedComponentMk x = K at hx
          subst hx
          rfl }

theorem strict_unicentroidal_reconstruct {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hn : 3 ≤ Fintype.card V) (hG : G.IsTree) (hH : H.IsTree)
    (σ : V ≃ W) (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (c : V) (hmax : ∀ K : (G.induce {c}ᶜ).ConnectedComponent,
      2 * Nat.card K.supp < Fintype.card V - 1) :
    Nonempty (G ≃g H) := by
  classical
  obtain ⟨_, hdeg⟩ := deck_edges_degree hn G H σ cards
  have hcardVW : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  let d : W := σ c
  have hmaxH : ∀ L : (H.induce {d}ᶜ).ConnectedComponent,
      2 * Nat.card L.supp < Fintype.card W - 1 := by
    obtain ⟨ec⟩ := cards c
    intro L
    let eL := ConnectedComponent.map ec.symm.toHom L
    have hsz : Nat.card L.supp = Nat.card eL.supp := by
      have hmem (w : ({d}ᶜ : Set W)) : w ∈ L.supp ↔ ec.symm w ∈ eL.supp := by
        change (H.induce {d}ᶜ).connectedComponentMk w = L ↔
          (G.induce {c}ᶜ).connectedComponentMk (ec.symm w) = ConnectedComponent.map ec.symm.toHom L
        constructor
        · rintro rfl; exact (ConnectedComponent.map_mk ec.symm.toHom w).symm
        · intro h
          have h1 := congrArg (ConnectedComponent.map ec.toHom) h
          have h2 : ConnectedComponent.map ec.toHom (ConnectedComponent.map ec.symm.toHom L) = L := by
            induction L using ConnectedComponent.ind with
            | h z => simp
          rw [ConnectedComponent.map_mk, h2] at h1
          simpa using h1
      exact Nat.card_congr (Equiv.subtypeEquiv ec.symm.toEquiv hmem)
    rw [hsz, ← hcardVW]
    exact hmax eL
  have hdegc : 2 ≤ G.degree c := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hpos := hG.connected.preconnected.degree_pos_of_nontrivial c
    by_contra hlt
    have hc1 : G.degree c = 1 := by omega
    have hconn := hG.connected.induce_compl_singleton_of_degree_eq_one hc1
    obtain ⟨x, hx⟩ := degree_eq_one_iff_existsUnique_adj.mp hc1
    let K := (G.induce {c}ᶜ).connectedComponentMk ⟨x, hx.1.ne'⟩
    have hKall : Nat.card K.supp = Fintype.card V - 1 := by
      have hsub : ∀ z : ({c}ᶜ : Set V), z ∈ K.supp := fun z =>
        ConnectedComponent.sound (hconn.preconnected z ⟨x, hx.1.ne'⟩)
      have heq : Nat.card K.supp = Fintype.card ({c}ᶜ : Set V) := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_congr
          { toFun := fun z => z.val
            invFun := fun z => ⟨z, hsub z⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, Fintype.card_compl_set, @Fintype.card_unique ({c} : Set V)]
    have := hmax K
    omega
  have hdegd : 2 ≤ H.degree d := by rw [← hdeg c]; exact hdegc
  have hleaves_eq : Nat.card {v : V // G.degree v = 1} = Nat.card {w : W // H.degree w = 1} :=
    Nat.card_congr (Equiv.subtypeEquiv σ fun v => by rw [hdeg v])
  have hstrict_delG (v : {v : V // G.degree v = 1}) :
      IsStrictCentroid (G.induce {v.val}ᶜ)
        ⟨c, fun h => by have hv := v.prop; rw [h] at hdegc; omega⟩ := by
    have hvc : v.val ≠ c := fun h => by have hv := v.prop; rw [h] at hv; omega
    obtain ⟨_, hother, _, hcard1, hcard2⟩ := zz0f hG v.prop hvc
    intro J
    let Kv := (G.induce {c}ᶜ).connectedComponentMk ⟨v.val, hvc⟩
    let ι : (G.induce {v.val}ᶜ).induce {(⟨c, hvc.symm⟩ : ({v.val}ᶜ : Set V))}ᶜ →g G.induce {c}ᶜ :=
      { toFun := fun x => ⟨x.val.val, fun h => x.prop (Subtype.ext h)⟩
        map_rel' := fun h => h }
    let proj := ConnectedComponent.map ι
    have hcard_del : Nat.card ({v.val}ᶜ : Set V) = Fintype.card V - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({v.val} : Set V)]
    rw [hcard_del]
    by_cases hJ : proj J = Kv
    · by_cases h1 : Nat.card Kv.supp ≤ 1
      · have hpos : 0 < Nat.card Kv.supp := Nat.card_pos_iff.mpr ⟨⟨⟨⟨v.val, hvc⟩, rfl⟩⟩, inferInstance⟩
        have heq1 : Fintype.card Kv.supp = 1 := by rw [← Nat.card_eq_fintype_card]; omega
        exact (hcard1 heq1 J hJ).elim
      · have h2 : 2 ≤ Fintype.card Kv.supp := by rw [← Nat.card_eq_fintype_card]; omega
        obtain ⟨hvne, J₀, hJ₀, hiso₀⟩ := hcard2 h2
        have hJeq : J = J₀ := (zz0f hG v.prop hvc).1 (hJ.trans hJ₀.symm)
        subst hJeq
        have hcardJ : Nat.card J.supp < Nat.card Kv.supp := by
          have hc1 : Nat.card J.supp = Nat.card ({(⟨⟨v.val, hvc⟩, rfl⟩ : Kv.supp)}ᶜ : Set Kv.supp) :=
            hiso₀.nat_card_eq
          rw [hc1, Nat.card_eq_fintype_card, Fintype.card_compl_set,
            @Fintype.card_unique ({(⟨⟨v.val, hvc⟩, rfl⟩ : Kv.supp)} : Set Kv.supp),
            Nat.card_eq_fintype_card]
          omega
        have := hmax Kv
        omega
    · have hcardJ : Nat.card J.supp = Nat.card (proj J).supp := (hother J hJ).nat_card_eq
      rw [hcardJ]
      exact hmax (proj J)
  have hstrict_delH (w : {w : W // H.degree w = 1}) :
      IsStrictCentroid (H.induce {w.val}ᶜ)
        ⟨d, fun h => by have hw := w.prop; rw [h] at hdegd; omega⟩ := by
    have hwd : w.val ≠ d := fun h => by have hw := w.prop; rw [h] at hw; omega
    obtain ⟨_, hother, _, hcard1, hcard2⟩ := zz0f hH w.prop hwd
    intro J
    let Kw := (H.induce {d}ᶜ).connectedComponentMk ⟨w.val, hwd⟩
    let ι : (H.induce {w.val}ᶜ).induce {(⟨d, hwd.symm⟩ : ({w.val}ᶜ : Set W))}ᶜ →g H.induce {d}ᶜ :=
      { toFun := fun x => ⟨x.val.val, fun h => x.prop (Subtype.ext h)⟩
        map_rel' := fun h => h }
    let proj := ConnectedComponent.map ι
    have hcard_del : Nat.card ({w.val}ᶜ : Set W) = Fintype.card W - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({w.val} : Set W)]
    rw [hcard_del]
    by_cases hJ : proj J = Kw
    · by_cases h1 : Nat.card Kw.supp ≤ 1
      · have hpos : 0 < Nat.card Kw.supp := Nat.card_pos_iff.mpr ⟨⟨⟨⟨w.val, hwd⟩, rfl⟩⟩, inferInstance⟩
        have heq1 : Fintype.card Kw.supp = 1 := by rw [← Nat.card_eq_fintype_card]; omega
        exact (hcard1 heq1 J hJ).elim
      · have h2 : 2 ≤ Fintype.card Kw.supp := by rw [← Nat.card_eq_fintype_card]; omega
        obtain ⟨hwne, J₀, hJ₀, hiso₀⟩ := hcard2 h2
        have hJeq : J = J₀ := (zz0f hH w.prop hwd).1 (hJ.trans hJ₀.symm)
        subst hJeq
        have hcardJ : Nat.card J.supp < Nat.card Kw.supp := by
          have hc1 : Nat.card J.supp = Nat.card ({(⟨⟨w.val, hwd⟩, rfl⟩ : Kw.supp)}ᶜ : Set Kw.supp) :=
            hiso₀.nat_card_eq
          rw [hc1, Nat.card_eq_fintype_card, Fintype.card_compl_set,
            @Fintype.card_unique ({(⟨⟨w.val, hwd⟩, rfl⟩ : Kw.supp)} : Set Kw.supp),
            Nat.card_eq_fintype_card]
          omega
        have := hmaxH Kw
        omega
    · have hcardJ : Nat.card J.supp = Nat.card (proj J).supp := (hother J hJ).nat_card_eq
      rw [hcardJ]
      exact hmaxH (proj J)
  have hsum_eq {U : Type} [Fintype U] (F : SimpleGraph U) (r : U) :
      (∑ v : {v : V // G.degree v = 1},
        branchCount (zz00 hG v.prop)
          ⟨c, fun h => by have hv := v.prop; rw [h] at hdegc; omega⟩ F r) =
      ∑ w : {w : W // H.degree w = 1},
        branchCount (zz00 hH w.prop)
          ⟨d, fun h => by have hw := w.prop; rw [h] at hdegd; omega⟩ F r := by
    refine Fintype.sum_equiv (Equiv.subtypeEquiv σ fun v => by rw [hdeg v]) _ _ fun v => ?_
    have hw : H.degree (σ v.val) = 1 := by rw [← hdeg v.val]; exact v.prop
    exact (strictBranchCount_eq (zz00 hG v.prop) (hstrict_delG v) F r).symm.trans
      ((strictBranchCount_iso (zz00 hG v.prop) (zz00 hH hw)
        (cards v.val).some F r).trans
        (strictBranchCount_eq (zz00 hH hw) (hstrict_delH ⟨σ v.val, hw⟩) F r))
  have hind : ∀ k : ℕ, ∀ (U : Type) [Fintype U] (F : SimpleGraph U) (r : U),
      Fintype.card V - k ≤ Fintype.card U → branchCount hG c F r = branchCount hH d F r := by
    intro k
    induction k with
    | zero =>
      intro U _ F r hge
      have h0G : branchCount hG c F r = 0 := by
        unfold branchCount
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨K, hiso⟩ => ?_⟩
        have hlt := hmax K
        have hc : Nat.card K.supp = Fintype.card U := by
          convert hiso.nat_card_eq.trans Nat.card_eq_fintype_card
          exact Iff.rfl
        omega
      have h0H : branchCount hH d F r = 0 := by
        unfold branchCount
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨L, hiso⟩ => ?_⟩
        have hlt := hmaxH L
        have hc : Nat.card L.supp = Fintype.card U := by
          convert hiso.nat_card_eq.trans Nat.card_eq_fintype_card
          exact Iff.rfl
        omega
      exact h0G.trans h0H.symm
    | succ k ih =>
      intro U _ F r hge
      by_cases hprev : Fintype.card V - k ≤ Fintype.card U
      · exact ih U F r hprev
      have hnext : Fintype.card V - k ≤ Fintype.card U + 1 := by omega
      let AG := {K : (G.induce {c}ᶜ).ConnectedComponent // Nat.card K.supp = Fintype.card U + 1}
      let AH := {L : (H.induce {d}ᶜ).ConnectedComponent // Nat.card L.supp = Fintype.card U + 1}
      have hmatch : ∃ ψ : AG ≃ AH, ∀ K : AG,
          RootedIso K.val.toSimpleGraph (branchRoot hG c K.val)
            (ψ K).val.toSimpleGraph (branchRoot hH d (ψ K).val) := by
        apply equiv_of_rooted_counts
          (fun K : AG => K.val.toSimpleGraph) (fun K : AG => branchRoot hG c K.val)
          (fun L : AH => L.val.toSimpleGraph) (fun L : AH => branchRoot hH d L.val)
        · intro K₀
          have hbc := ih K₀.val.supp K₀.val.toSimpleGraph (branchRoot hG c K₀.val)
            (by rw [← Nat.card_eq_fintype_card (α := K₀.val.supp), K₀.prop]; exact hnext)
          have hG' : Nat.card {K : AG // RootedIso K.val.toSimpleGraph (branchRoot hG c K.val)
                K₀.val.toSimpleGraph (branchRoot hG c K₀.val)} =
              branchCount hG c K₀.val.toSimpleGraph (branchRoot hG c K₀.val) :=
            Nat.card_congr
              { toFun := fun x => ⟨x.val.val, x.prop⟩
                invFun := fun x => ⟨⟨x.val, x.prop.nat_card_eq.trans K₀.prop⟩, x.prop⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have hH' : Nat.card {L : AH // RootedIso L.val.toSimpleGraph (branchRoot hH d L.val)
                K₀.val.toSimpleGraph (branchRoot hG c K₀.val)} =
              branchCount hH d K₀.val.toSimpleGraph (branchRoot hG c K₀.val) :=
            Nat.card_congr
              { toFun := fun x => ⟨x.val.val, x.prop⟩
                invFun := fun x => ⟨⟨x.val, x.prop.nat_card_eq.trans K₀.prop⟩, x.prop⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [hG', hH', hbc]
        · intro L₀
          have hbc := ih L₀.val.supp L₀.val.toSimpleGraph (branchRoot hH d L₀.val)
            (by rw [← Nat.card_eq_fintype_card (α := L₀.val.supp), L₀.prop]; exact hnext)
          have hG' : Nat.card {K : AG // RootedIso K.val.toSimpleGraph (branchRoot hG c K.val)
                L₀.val.toSimpleGraph (branchRoot hH d L₀.val)} =
              branchCount hG c L₀.val.toSimpleGraph (branchRoot hH d L₀.val) :=
            Nat.card_congr
              { toFun := fun x => ⟨x.val.val, x.prop⟩
                invFun := fun x => ⟨⟨x.val, x.prop.nat_card_eq.trans L₀.prop⟩, x.prop⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have hH' : Nat.card {L : AH // RootedIso L.val.toSimpleGraph (branchRoot hH d L.val)
                L₀.val.toSimpleGraph (branchRoot hH d L₀.val)} =
              branchCount hH d L₀.val.toSimpleGraph (branchRoot hH d L₀.val) :=
            Nat.card_congr
              { toFun := fun x => ⟨x.val.val, x.prop⟩
                invFun := fun x => ⟨⟨x.val, x.prop.nat_card_eq.trans L₀.prop⟩, x.prop⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [hG', hH', hbc]
      obtain ⟨ψ, hψ⟩ := hmatch
      have hdel_eq : (∑ K : AG, delBranchMatch hG c K.val F r) =
          ∑ L : AH, delBranchMatch hH d L.val F r :=
        Fintype.sum_equiv ψ _ _ fun K => delBranchMatch_congr hG hH c d K.val (ψ K).val F r (hψ K)
      have htot := hsum_eq F r
      rw [sum_leaves_branchCount hG c hdegc F r, sum_leaves_branchCount hH d hdegd F r,
        hdel_eq, ← hleaves_eq] at htot
      have hmul : branchCount hG c F r * (Nat.card {v : V // G.degree v = 1} - rootedLeafCount F r) =
          branchCount hH d F r * (Nat.card {v : V // G.degree v = 1} - rootedLeafCount F r) :=
        Nat.add_right_cancel htot
      by_cases h0 : branchCount hG c F r = 0 ∧ branchCount hH d F r = 0
      · exact h0.1.trans h0.2.symm
      · have hpos_diff : 0 < Nat.card {v : V // G.degree v = 1} - rootedLeafCount F r := by
          by_cases hGpos : 0 < branchCount hG c F r
          · have hne : Nonempty {K : (G.induce {c}ᶜ).ConnectedComponent //
                RootedIso K.toSimpleGraph (branchRoot hG c K) F r} :=
              Nat.card_pos_iff.mp hGpos |>.1
            obtain ⟨⟨K, hK⟩⟩ := hne
            have h1 := branch_leaf_card_eq hG c K r hK
            have h2 := branch_leaf_card_lt_total hG c hdegc K
            omega
          · have hHpos : 0 < branchCount hH d F r := by omega
            have hne : Nonempty {L : (H.induce {d}ᶜ).ConnectedComponent //
                RootedIso L.toSimpleGraph (branchRoot hH d L) F r} :=
              Nat.card_pos_iff.mp hHpos |>.1
            obtain ⟨⟨L, hL⟩⟩ := hne
            have h1 := branch_leaf_card_eq hH d L r hL
            have h2 := branch_leaf_card_lt_total hH d hdegd L
            rw [← hleaves_eq] at h2
            omega
        exact Nat.eq_of_mul_eq_mul_right hpos_diff hmul
  have hall : ∀ (U : Type) [Fintype U] (F : SimpleGraph U) (r : U),
      branchCount hG c F r = branchCount hH d F r := fun U _ F r =>
    hind (Fintype.card V) U F r (by simp)
  obtain ⟨p, hp⟩ := equiv_of_rooted_counts
    (fun K : (G.induce {c}ᶜ).ConnectedComponent => K.toSimpleGraph) (fun K => branchRoot hG c K)
    (fun L : (H.induce {d}ᶜ).ConnectedComponent => L.toSimpleGraph) (fun L => branchRoot hH d L)
    (fun K₀ => hall _ K₀.toSimpleGraph (branchRoot hG c K₀))
    (fun L₀ => hall _ L₀.toSimpleGraph (branchRoot hH d L₀))
  exact iso_of_branch_equiv hG hH c d p hp

end KellyTree

namespace KellyTree

open SimpleGraph
open scoped BigOperators Classical

theorem zz02 {U : Type*} [Fintype U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (x : U) :
    Nat.card (F.neighborSet x) = F.degree x := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

def isBranchPt {U : Type*} (F : SimpleGraph U) (r x : U) : Prop :=
  (x = r ∧ 2 ≤ Nat.card (F.neighborSet r)) ∨ (x ≠ r ∧ 3 ≤ Nat.card (F.neighborSet x))

noncomputable def stemLen {U : Type*} [Finite U] (F : SimpleGraph U) (r : U) : ℕ :=
  letI : Fintype U := Fintype.ofFinite U
  let S := Finset.univ.filter fun x => isBranchPt F r x
  if h : S.Nonempty then S.inf' h (fun x => F.dist r x) else Nat.card U

theorem iso_nat_card_neighborSet {U V : Type*} {F : SimpleGraph U} {G : SimpleGraph V}
    (e : F ≃g G) (x : U) : Nat.card (G.neighborSet (e x)) = Nat.card (F.neighborSet x) := by
  refine (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun y => ?_)).symm
  simp only [RelIso.coe_fn_toEquiv, mem_neighborSet]
  exact e.map_rel_iff.symm

theorem isBranchPt_iso {U V : Type*} {F : SimpleGraph U} {G : SimpleGraph V}
    (e : F ≃g G) (r x : U) :
    isBranchPt F r x ↔ isBranchPt G (e r) (e x) := by
  unfold isBranchPt
  rw [iso_nat_card_neighborSet e r, iso_nat_card_neighborSet e x]
  simp [e.injective.eq_iff]

theorem stemLen_congr {U V : Type*} [Finite U] [Finite V]
    {F : SimpleGraph U} {G : SimpleGraph V}
    (hF : F.Connected) {r : U} {s : V} (hiso : RootedIso F r G s) :
    stemLen F r = stemLen G s := by
  obtain ⟨e, rfl⟩ := hiso
  unfold stemLen
  let : Fintype U := Fintype.ofFinite U
  let : Fintype V := Fintype.ofFinite V
  set SF := Finset.univ.filter fun x => isBranchPt F r x
  set SG := Finset.univ.filter fun y => isBranchPt G (e r) y
  have hSG : SG = SF.map e.toEquiv.toEmbedding := by
    ext y
    simp only [SG, SF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rwa [isBranchPt_iso e r (e.symm y), e.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      exact (isBranchPt_iso e r x).mp hx
  by_cases hSF : SF.Nonempty
  · have hSGne : SG.Nonempty := by rw [hSG]; exact hSF.map
    rw [dif_pos hSF, dif_pos hSGne]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro y hy
      rw [hSG] at hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      simp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      rw [iso_dist_eq_of_connected hF e r x]
      exact Finset.inf'_le _ hx
    · rw [Finset.le_inf'_iff]
      intro x hx
      have hy : e x ∈ SG := by
        rw [hSG]
        exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
      have hle := Finset.inf'_le (f := fun y => G.dist (e r) y) hy
      rwa [iso_dist_eq_of_connected hF e r x] at hle
  · have hSGem : ¬ SG.Nonempty := by
      rw [hSG]
      intro ⟨y, hy⟩
      obtain ⟨x, hx, _⟩ := Finset.mem_map.mp hy
      exact hSF ⟨x, hx⟩
    rw [dif_neg hSF, dif_neg hSGem]
    exact Nat.card_congr e.toEquiv

theorem dist_lt_card_of_connected {U : Type*} [Finite U] {F : SimpleGraph U}
    (hF : F.Connected) (u v : U) : F.dist u v < Nat.card U := by
  let : Fintype U := Fintype.ofFinite U
  obtain ⟨p, hp, hlen⟩ := hF.exists_path_of_dist u v
  have hnodup : p.support.Nodup := hp.support_nodup
  have hle : p.support.length ≤ Fintype.card U := hnodup.length_le_card
  have hlen_sup : p.support.length = p.length + 1 := Walk.length_support p
  rw [Nat.card_eq_fintype_card]
  omega

theorem zz0s {U : Type*} [Finite U] {F : SimpleGraph U}
    (hF : F.Connected) (r : U) : stemLen F r ≤ Nat.card U := by
  unfold stemLen
  dsimp only
  split_ifs with h
  · obtain ⟨x, hx⟩ := h
    exact (Finset.inf'_le (f := fun x => F.dist r x) hx).trans (dist_lt_card_of_connected hF r x).le
  · exact le_rfl

theorem stemLen_lt_card_iff {U : Type*} [Finite U] {F : SimpleGraph U}
    (hF : F.Connected) (r : U) :
    stemLen F r < Nat.card U ↔ ∃ x : U, isBranchPt F r x := by
  unfold stemLen
  let : Fintype U := Fintype.ofFinite U
  set S := Finset.univ.filter fun x => isBranchPt F r x
  constructor
  · intro hlt
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx⟩ := hS
      exact ⟨x, (Finset.mem_filter.mp hx).2⟩
    · rw [dif_neg hS] at hlt
      omega
  · rintro ⟨x, hx⟩
    have hmem : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hS : S.Nonempty := ⟨x, hmem⟩
    rw [dif_pos hS]
    exact (Finset.inf'_le (f := fun z => F.dist r z) hmem).trans_lt
      (dist_lt_card_of_connected hF r x)

theorem deg_le_two_of_stemLen_eq_card {U : Type*} [Fintype U] {F : SimpleGraph U}
    [DecidableRel F.Adj] (hF : F.Connected) (r : U)
    (heq : stemLen F r = Nat.card U) :
    F.degree r ≤ 1 ∧ ∀ x : U, F.degree x ≤ 2 := by
  have hno : ¬ ∃ x : U, isBranchPt F r x := by
    rw [← stemLen_lt_card_iff hF r]; omega
  push Not at hno
  have hr : F.degree r ≤ 1 := by
    have := hno r
    simp only [isBranchPt, zz02] at this
    push Not at this
    have := this.1 True.intro
    omega
  refine ⟨hr, fun x => ?_⟩
  by_cases hx : x = r
  · subst hx; omega
  · have := hno x
    simp only [isBranchPt, zz02] at this
    push Not at this
    have := this.2 hx
    omega

theorem induce_dist_eq {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {S : Set U} (hS : (T.induce S).Connected) (x y : S) :
    (T.induce S).dist x y = T.dist x.val y.val := by
  obtain ⟨p, hp, hlen⟩ := hS.exists_path_of_dist x y
  let f := SimpleGraph.Embedding.induce (G := T) S
  have hmap : (p.map f.toHom).IsPath := hp.map f.injective
  have ht := tree_path_length hT hmap
  rw [Walk.length_map] at ht
  exact hlen.symm.trans ht

theorem zz0e {U : Type*} [Finite U]
    {T : SimpleGraph U} (hT : T.IsTree)
    (hcard : 3 ≤ Nat.card U) {c v : U}
    (hc : Nat.card (T.neighborSet c) = 1) (hv : Nat.card (T.neighborSet v) = 1) (hvc : v ≠ c)
    {a₁ : ({c}ᶜ : Set U)} (ha₁ : T.Adj c a₁.val) :
    let A₁ := T.induce {c}ᶜ
    let Av := T.induce {v}ᶜ
    (stemLen A₁ a₁ < Nat.card ({c}ᶜ : Set U) →
      stemLen A₁ a₁ < stemLen Av ⟨c, hvc.symm⟩) ∧
    (stemLen A₁ a₁ = Nat.card ({c}ᶜ : Set U) →
      stemLen Av ⟨c, hvc.symm⟩ = Nat.card ({c}ᶜ : Set U)) := by
  let : Fintype U := Fintype.ofFinite U
  intro A₁ Av
  have hc' : T.degree c = 1 := by rw [← zz02]; exact hc
  have hv' : T.degree v = 1 := by rw [← zz02]; exact hv
  have hcard' : 3 ≤ Fintype.card U := by rw [← Nat.card_eq_fintype_card]; exact hcard
  have hA₁_conn : A₁.Connected := hT.connected.induce_compl_singleton_of_degree_eq_one hc'
  have hAv_conn : Av.Connected := hT.connected.induce_compl_singleton_of_degree_eq_one hv'
  have hcard_c : Nat.card ({c}ᶜ : Set U) = Fintype.card U - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({c} : Set U)]
  have hcard_v : Nat.card ({v}ᶜ : Set U) = Fintype.card U - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({v} : Set U)]
  have hdegA₁ (x : ({c}ᶜ : Set U)) :
      Nat.card (A₁.neighborSet x) = T.degree x.val - if T.Adj c x.val then 1 else 0 := by
    rw [zz02]
    convert zz12 T c x
  have hdegAv (x : ({v}ᶜ : Set U)) :
      Nat.card (Av.neighborSet x) = T.degree x.val - if T.Adj v x.val then 1 else 0 := by
    rw [zz02]
    convert zz12 T v x
  have : Nontrivial ({c}ᶜ : Set U) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card, hcard_c]; omega)
  have hva₁ : v ≠ a₁.val := by
    have hpos : 0 < Nat.card (A₁.neighborSet a₁) := by
      rw [zz02]
      exact hA₁_conn.preconnected.degree_pos_of_nontrivial a₁
    have hd := hdegA₁ a₁
    rw [if_pos ha₁] at hd
    intro heq
    rw [← heq, hv'] at hd
    omega
  have hdeg_c_Av : Nat.card (Av.neighborSet ⟨c, hvc.symm⟩) = 1 := by
    have hd := hdegAv ⟨c, hvc.symm⟩
    have hnot : ¬ T.Adj v c := by
      intro hadj
      obtain ⟨_, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hc'
      exact hva₁ ((hu v hadj.symm).trans (hu a₁.val ha₁).symm)
    rw [if_neg hnot, Nat.sub_zero, hc'] at hd
    exact hd
  constructor
  · intro hlt
    conv_rhs => unfold stemLen
    dsimp only
    let : Fintype ({v}ᶜ : Set U) := Fintype.ofFinite _
    set SAv := Finset.univ.filter fun y => isBranchPt Av ⟨c, hvc.symm⟩ y
    by_cases hSAv : SAv.Nonempty
    · rw [dif_pos hSAv, Finset.lt_inf'_iff]
      intro y hy
      have hbp := (Finset.mem_filter.mp hy).2
      have hyc : y.val ≠ c := by
        rintro heq
        have hyc' : y = ⟨c, hvc.symm⟩ := Subtype.ext heq
        subst hyc'
        rcases hbp with ⟨_, h2⟩ | ⟨hne, _⟩
        · omega
        · exact hne rfl
      have hdeg3 : 3 ≤ Nat.card (Av.neighborSet y) := by
        rcases hbp with ⟨heq, _⟩ | ⟨_, h3⟩
        · exact (hyc (congrArg Subtype.val heq)).elim
        · exact h3
      have hdegT : 3 ≤ T.degree y.val := by
        have hd := hdegAv y
        omega
      let y' : ({c}ᶜ : Set U) := ⟨y.val, hyc⟩
      have hdist_Av : Av.dist ⟨c, hvc.symm⟩ y = T.dist c y.val :=
        induce_dist_eq hT hAv_conn ⟨c, hvc.symm⟩ y
      have hdist_A₁ : A₁.dist a₁ y' = T.dist a₁.val y.val :=
        induce_dist_eq hT hA₁_conn a₁ y'
      have hdist_step : T.dist c y.val = T.dist a₁.val y.val + 1 := by
        let K := A₁.connectedComponentMk a₁
        have hyK : y' ∈ K.supp := ConnectedComponent.sound (hA₁_conn.preconnected y' a₁)
        have hstep := zz11 hT c K hyK rfl ha₁
        rw [dist_comm (G := T) (u := y.val) (v := c),
          dist_comm (G := T) (u := y.val) (v := a₁.val)] at hstep
        exact hstep
      have hbp' : isBranchPt A₁ a₁ y' := by
        by_cases hya : y' = a₁
        · left
          refine ⟨hya, ?_⟩
          have hd := hdegA₁ a₁
          rw [if_pos ha₁] at hd
          have hyeq : y.val = a₁.val := congrArg Subtype.val hya
          rw [← hyeq] at hd
          omega
        · right
          refine ⟨hya, ?_⟩
          have hd := hdegA₁ y'
          have hnot : ¬ T.Adj c y.val := by
            intro hadj
            obtain ⟨_, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hc'
            exact hya (Subtype.ext ((hu y.val hadj).trans (hu a₁.val ha₁).symm))
          change Nat.card (A₁.neighborSet y') = T.degree y.val - if T.Adj c y.val then 1 else 0 at hd
          rw [if_neg hnot, Nat.sub_zero] at hd
          omega
      have hle_stem : stemLen A₁ a₁ ≤ A₁.dist a₁ y' := by
        unfold stemLen
        let : Fintype ({c}ᶜ : Set U) := Fintype.ofFinite _
        set SA₁ := Finset.univ.filter fun z => isBranchPt A₁ a₁ z
        have hmem : y' ∈ SA₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ y', hbp'⟩
        rw [dif_pos ⟨y', hmem⟩]
        exact Finset.inf'_le (f := fun z => A₁.dist a₁ z) hmem
      omega
    · rw [dif_neg hSAv]
      omega
  · intro heq
    obtain ⟨ha₁_le, hall_le⟩ := deg_le_two_of_stemLen_eq_card hA₁_conn a₁ heq
    have hno : ¬ ∃ y, isBranchPt Av ⟨c, hvc.symm⟩ y := by
      rintro ⟨y, hbp⟩
      rcases hbp with ⟨_, h2⟩ | ⟨hne, h3⟩
      · omega
      · have hyc : y.val ≠ c := fun h => hne (Subtype.ext h)
        let y' : ({c}ᶜ : Set U) := ⟨y.val, hyc⟩
        have hdv := hdegAv y
        have hdc := hdegA₁ y'
        change Nat.card (A₁.neighborSet y') = T.degree y.val - if T.Adj c y.val then 1 else 0 at hdc
        have hle2 : Nat.card (A₁.neighborSet y') ≤ 2 := by
          rw [zz02]; exact hall_le y'
        have ha₁_le' : Nat.card (A₁.neighborSet a₁) ≤ 1 := by
          rw [zz02]; exact ha₁_le
        by_cases hya : y' = a₁
        · have hyeq : y.val = a₁.val := congrArg Subtype.val hya
          rw [hya, hyeq, if_pos ha₁] at hdc
          rw [hyeq] at hdv
          omega
        · have hnot : ¬ T.Adj c y.val := by
            intro hadj
            obtain ⟨_, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hc'
            exact hya (Subtype.ext ((hu y.val hadj).trans (hu a₁.val ha₁).symm))
          rw [if_neg hnot, Nat.sub_zero] at hdc
          omega
    have hnotlt : ¬ stemLen Av ⟨c, hvc.symm⟩ < Nat.card ({v}ᶜ : Set U) := by
      rw [stemLen_lt_card_iff hAv_conn ⟨c, hvc.symm⟩]
      exact hno
    have hle := zz0s hAv_conn ⟨c, hvc.symm⟩
    omega

theorem zz0y {I J : Type*} [Fintype I] [Fintype J]
    (hne : Nonempty I)
    (P : Prop) (f : I → Prop) (g : J → Prop)
    [Decidable P] [DecidablePred f] [DecidablePred g]
    (φ : I ≃ J) (hfg : ∀ i, f i ↔ g (φ i))
    (hsum : (∑ i : I, ((1 : ℕ) + if f i then 1 else 0)) =
            (∑ j : J, ((if P then (1 : ℕ) else 0) + if g j then 1 else 0))) :
    P := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have h2 : (∑ i : I, if f i then (1 : ℕ) else 0) = ∑ j : J, if g j then 1 else 0 :=
    Fintype.sum_equiv φ _ _ fun i => by simp [hfg i]
  have hc : Fintype.card I = Fintype.card J := Fintype.card_congr φ
  have hpos : 0 < Fintype.card I := Fintype.card_pos
  split_ifs at hsum with hP
  · exact hP
  · omega

end KellyTree



namespace KellyTree

open SimpleGraph ReconstructionConjecture
open scoped BigOperators Classical

def sideComp {V : Type*} (G : SimpleGraph V) {x y : V} (h : G.Adj x y) :
    (G.induce {x}ᶜ).ConnectedComponent :=
  (G.induce {x}ᶜ).connectedComponentMk ⟨y, h.ne'⟩

theorem zz03 {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {x y : V} (h : G.Adj x y) :
    branchRoot hG x (sideComp G h) = ⟨⟨y, h.ne'⟩, rfl⟩ := by
  symm
  rw [← zz0g hG x (sideComp G h)]
  exact h

theorem zz05 {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {x y : V} (h : G.Adj x y) :
    branchSet (sideComp G h.symm) = (branchSet (sideComp G h))ᶜ :=
  across_compl hG x (sideComp G h) (y := ⟨y, h.ne'⟩) rfl h

theorem zz0c {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {x y : V} (h : G.Adj x y) :
    Nat.card (sideComp G h.symm).supp + Nat.card (sideComp G h).supp = Nat.card V :=
  across_card hG x (sideComp G h) (y := ⟨y, h.ne'⟩) rfl h

theorem delete_leaf_edge_sides {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    {x y v : V} (hadj : G.Adj x y) (hv : G.degree v = 1) (hvx : v ≠ x) (hvy : v ≠ y)
    (hv_mem : (⟨v, hvy⟩ : ({y}ᶜ : Set V)) ∈ (sideComp G hadj.symm).supp) :
    let G' := G.induce {v}ᶜ
    let x' : ({v}ᶜ : Set V) := ⟨x, hvx.symm⟩
    let y' : ({v}ᶜ : Set V) := ⟨y, hvy.symm⟩
    have hadj' : G'.Adj x' y' := hadj
    RootedIso (sideComp G' hadj').toSimpleGraph ⟨⟨y', hadj'.ne'⟩, rfl⟩
      (sideComp G hadj).toSimpleGraph ⟨⟨y, hadj.ne'⟩, rfl⟩ ∧
    RootedIso (sideComp G' hadj'.symm).toSimpleGraph ⟨⟨x', hadj'.ne⟩, rfl⟩
      ((sideComp G hadj.symm).toSimpleGraph.induce {⟨⟨v, hvy⟩, hv_mem⟩}ᶜ)
      ⟨⟨⟨x, hadj.ne⟩, rfl⟩, fun h => hvx (congrArg (fun z : (sideComp G hadj.symm).supp => z.val.val) h.symm)⟩ := by
  intro G' x' y' hadj'
  let hG' := zz00 hG hv
  constructor
  · obtain ⟨_, hother, _, _, _⟩ := zz0f hG hv hvx
    let ι : G'.induce {x'}ᶜ →g G.induce {x}ᶜ :=
      { toFun := fun z => ⟨z.val.val, fun h => z.prop (Subtype.ext h)⟩
        map_rel' := fun h => h }
    have hproj : ConnectedComponent.map ι (sideComp G' hadj') = sideComp G hadj := rfl
    have hne : ConnectedComponent.map ι (sideComp G' hadj') ≠
        (G.induce {x}ᶜ).connectedComponentMk ⟨v, hvx⟩ := by
      rw [hproj]
      intro heq
      have h1 : v ∈ branchSet (sideComp G hadj) := ⟨⟨v, hvx⟩, heq.symm, rfl⟩
      have h2 : v ∈ branchSet (sideComp G hadj.symm) := ⟨⟨v, hvy⟩, hv_mem, rfl⟩
      rw [zz05 hG hadj] at h2
      exact h2 h1
    have hr := hother (sideComp G' hadj') hne
    rw [hproj, zz03 hG' hadj', zz03 hG hadj] at hr
    exact hr
  · obtain ⟨hinj, _, _, _, hcard2⟩ := zz0f hG hv hvy
    let ι : G'.induce {y'}ᶜ →g G.induce {y}ᶜ :=
      { toFun := fun z => ⟨z.val.val, fun h => z.prop (Subtype.ext h)⟩
        map_rel' := fun h => h }
    have hKv : (G.induce {y}ᶜ).connectedComponentMk ⟨v, hvy⟩ = sideComp G hadj.symm := hv_mem
    have h2 : 2 ≤ Fintype.card ((G.induce {y}ᶜ).connectedComponentMk ⟨v, hvy⟩).supp := by
      have hne : (⟨⟨v, hvy⟩, rfl⟩ : ((G.induce {y}ᶜ).connectedComponentMk ⟨v, hvy⟩).supp) ≠
          ⟨⟨x, hadj.ne⟩, hKv.symm⟩ := by
        intro h
        exact hvx (congrArg (fun z : ((G.induce {y}ᶜ).connectedComponentMk ⟨v, hvy⟩).supp => z.val.val) h)
      exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
    obtain ⟨hvne, J₀, hJ₀, hiso₀⟩ := hcard2 h2
    have hproj : ConnectedComponent.map ι (sideComp G' hadj'.symm) = sideComp G hadj.symm := rfl
    have hJeq : sideComp G' hadj'.symm = J₀ := hinj (hproj.trans (hKv.symm.trans hJ₀.symm))
    rw [← hJeq, zz03 hG' hadj'.symm] at hiso₀
    have hbr : branchRoot hG y ((G.induce {y}ᶜ).connectedComponentMk ⟨v, hvy⟩) =
        ⟨⟨x, hadj.ne⟩, hKv.symm⟩ := by
      symm
      rw [← zz0g hG y]
      exact hadj.symm
    let K₁ := (G.induce {y}ᶜ).connectedComponentMk ⟨v, hvy⟩
    let K₂ := sideComp G hadj.symm
    let eqK : K₁.toSimpleGraph ≃g K₂.toSimpleGraph :=
      { toEquiv :=
          { toFun := fun z => ⟨z.val, z.prop.trans hKv⟩
            invFun := fun z => ⟨z.val, z.prop.trans hKv.symm⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := Iff.rfl }
    have hsubst : RootedIso
        (K₁.toSimpleGraph.induce {⟨⟨v, hvy⟩, rfl⟩}ᶜ)
        ⟨branchRoot hG y K₁, hvne.symm⟩
        (K₂.toSimpleGraph.induce {⟨⟨v, hvy⟩, hv_mem⟩}ᶜ)
        ⟨⟨⟨x, hadj.ne⟩, rfl⟩, fun h => hvx (congrArg (fun z : K₂.supp => z.val.val) h.symm)⟩ := by
      refine ⟨isoDelete eqK ⟨⟨v, hvy⟩, rfl⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : K₁.supp => z.val) hbr
    exact hiso₀.trans hsubst

theorem side_leaves_equiv {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsTree) (hH : H.IsTree)
    {x y : V} {x' y' : W} (hadjG : G.Adj x y) (hadjH : H.Adj x' y')
    (h2 : 2 ≤ Nat.card (sideComp G hadjG.symm).supp)
    (hiso : RootedIso (sideComp G hadjG.symm).toSimpleGraph ⟨⟨x, hadjG.ne⟩, rfl⟩
      (sideComp H hadjH.symm).toSimpleGraph ⟨⟨x', hadjH.ne⟩, rfl⟩) :
    ∃ φ : {v : V // G.degree v = 1 ∧ v ∈ branchSet (sideComp G hadjG.symm)} ≃
          {w : W // H.degree w = 1 ∧ w ∈ branchSet (sideComp H hadjH.symm)},
      ∀ (v : {v : V // G.degree v = 1 ∧ v ∈ branchSet (sideComp G hadjG.symm)}),
        ∃ (hvy : v.val ≠ y) (hwy' : (φ v).val ≠ y')
          (hv_mem : (⟨v.val, hvy⟩ : ({y}ᶜ : Set V)) ∈ (sideComp G hadjG.symm).supp)
          (hw_mem : (⟨(φ v).val, hwy'⟩ : ({y'}ᶜ : Set W)) ∈ (sideComp H hadjH.symm).supp)
          (hvx : v.val ≠ x) (hwx' : (φ v).val ≠ x'),
          RootedIso
            ((sideComp G hadjG.symm).toSimpleGraph.induce {⟨⟨v.val, hvy⟩, hv_mem⟩}ᶜ)
            ⟨⟨⟨x, hadjG.ne⟩, rfl⟩, fun h => hvx (congrArg (fun z : (sideComp G hadjG.symm).supp => z.val.val) h.symm)⟩
            ((sideComp H hadjH.symm).toSimpleGraph.induce {⟨⟨(φ v).val, hwy'⟩, hw_mem⟩}ᶜ)
            ⟨⟨⟨x', hadjH.ne⟩, rfl⟩, fun h => hwx' (congrArg (fun z : (sideComp H hadjH.symm).supp => z.val.val) h.symm)⟩ := by
  classical
  let KG := sideComp G hadjG.symm
  let KH := sideComp H hadjH.symm
  obtain ⟨e, he⟩ := hiso
  have hcardG : 2 ≤ Fintype.card KG.supp := by rw [← Nat.card_eq_fintype_card]; exact h2
  have hcardH : 2 ≤ Fintype.card KH.supp := by
    have hnat : Nat.card KG.supp = Nat.card KH.supp := by
      convert Nat.card_congr e.toEquiv <;> exact Iff.rfl
    rw [← Nat.card_eq_fintype_card, ← hnat]
    exact h2
  have : Nontrivial KG.supp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial KH.supp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdegxG : 2 ≤ G.degree x := by
    have hpos := (zz09 hG y KG).connected.preconnected.degree_pos_of_nontrivial ⟨⟨x, hadjG.ne⟩, rfl⟩
    have hbr := zz0a hG y KG ⟨⟨x, hadjG.ne⟩, rfl⟩
    rw [zz03 hG hadjG.symm, if_pos rfl] at hbr
    dsimp only at hbr
    omega
  have hdegxH : 2 ≤ H.degree x' := by
    have hpos := (zz09 hH y' KH).connected.preconnected.degree_pos_of_nontrivial ⟨⟨x', hadjH.ne⟩, rfl⟩
    have hbr := zz0a hH y' KH ⟨⟨x', hadjH.ne⟩, rfl⟩
    rw [zz03 hH hadjH.symm, if_pos rfl] at hbr
    dsimp only at hbr
    omega
  let aG : {v : V // G.degree v = 1 ∧ v ∈ branchSet KG} ≃
      {u : KG.supp // u ≠ ⟨⟨x, hadjG.ne⟩, rfl⟩ ∧ KG.toSimpleGraph.degree u = 1} :=
    { toFun := fun v =>
        have hvy : v.val ≠ y := by
          obtain ⟨z, _, hz⟩ := v.prop.2; rw [← hz]; exact z.prop
        have hmem : (⟨v.val, hvy⟩ : ({y}ᶜ : Set V)) ∈ KG.supp := by
          obtain ⟨z, hz, hzv⟩ := v.prop.2
          have : (⟨v.val, hvy⟩ : ({y}ᶜ : Set V)) = z := Subtype.ext hzv.symm
          rwa [this]
        have hne : (⟨⟨v.val, hvy⟩, hmem⟩ : KG.supp) ≠ ⟨⟨x, hadjG.ne⟩, rfl⟩ := by
          intro h
          have hx : v.val = x := congrArg (fun z : KG.supp => z.val.val) h
          have := v.prop.1; rw [hx] at this; omega
        have hdeg : KG.toSimpleGraph.degree ⟨⟨v.val, hvy⟩, hmem⟩ = 1 := by
          have hbr := zz0a hG y KG ⟨⟨v.val, hvy⟩, hmem⟩
          rw [zz03 hG hadjG.symm, if_neg hne, Nat.sub_zero] at hbr
          exact hbr.trans v.prop.1
        ⟨⟨⟨v.val, hvy⟩, hmem⟩, hne, hdeg⟩
      invFun := fun u =>
        have hdeg : G.degree u.val.val.val = 1 := by
          have hbr := zz0a hG y KG u.val
          rw [zz03 hG hadjG.symm, if_neg u.prop.1, Nat.sub_zero] at hbr
          exact hbr.symm.trans u.prop.2
        ⟨u.val.val.val, hdeg, ⟨u.val.val, u.val.prop, rfl⟩⟩
      left_inv := fun v => Subtype.ext rfl
      right_inv := fun u => Subtype.ext (Subtype.ext (Subtype.ext rfl)) }
  let aH : {w : W // H.degree w = 1 ∧ w ∈ branchSet KH} ≃
      {u : KH.supp // u ≠ ⟨⟨x', hadjH.ne⟩, rfl⟩ ∧ KH.toSimpleGraph.degree u = 1} :=
    { toFun := fun w =>
        have hwy : w.val ≠ y' := by
          obtain ⟨z, _, hz⟩ := w.prop.2; rw [← hz]; exact z.prop
        have hmem : (⟨w.val, hwy⟩ : ({y'}ᶜ : Set W)) ∈ KH.supp := by
          obtain ⟨z, hz, hzw⟩ := w.prop.2
          have : (⟨w.val, hwy⟩ : ({y'}ᶜ : Set W)) = z := Subtype.ext hzw.symm
          rwa [this]
        have hne : (⟨⟨w.val, hwy⟩, hmem⟩ : KH.supp) ≠ ⟨⟨x', hadjH.ne⟩, rfl⟩ := by
          intro h
          have hx : w.val = x' := congrArg (fun z : KH.supp => z.val.val) h
          have := w.prop.1; rw [hx] at this; omega
        have hdeg : KH.toSimpleGraph.degree ⟨⟨w.val, hwy⟩, hmem⟩ = 1 := by
          have hbr := zz0a hH y' KH ⟨⟨w.val, hwy⟩, hmem⟩
          rw [zz03 hH hadjH.symm, if_neg hne, Nat.sub_zero] at hbr
          exact hbr.trans w.prop.1
        ⟨⟨⟨w.val, hwy⟩, hmem⟩, hne, hdeg⟩
      invFun := fun u =>
        have hdeg : H.degree u.val.val.val = 1 := by
          have hbr := zz0a hH y' KH u.val
          rw [zz03 hH hadjH.symm, if_neg u.prop.1, Nat.sub_zero] at hbr
          exact hbr.symm.trans u.prop.2
        ⟨u.val.val.val, hdeg, ⟨u.val.val, u.val.prop, rfl⟩⟩
      left_inv := fun w => Subtype.ext rfl
      right_inv := fun u => Subtype.ext (Subtype.ext (Subtype.ext rfl)) }
  let mid : {u : KG.supp // u ≠ ⟨⟨x, hadjG.ne⟩, rfl⟩ ∧ KG.toSimpleGraph.degree u = 1} ≃
      {u : KH.supp // u ≠ ⟨⟨x', hadjH.ne⟩, rfl⟩ ∧ KH.toSimpleGraph.degree u = 1} :=
    Equiv.subtypeEquiv e.toEquiv fun u => by
      simp only [RelIso.coe_fn_toEquiv]
      have hdeg := iso_degree_eq e u
      constructor
      · rintro ⟨hne, hd⟩
        refine ⟨fun h => hne (e.injective (h.trans he.symm)), ?_⟩
        exact (by convert hdeg.trans hd)
      · rintro ⟨hne, hd⟩
        refine ⟨fun h => hne (by rw [h, he]), ?_⟩
        exact (by convert hdeg.symm.trans hd)
  let φ := (aG.trans mid).trans aH.symm
  refine ⟨φ, fun v => ?_⟩
  let u := aG v
  let u' := mid u
  have hvy : v.val ≠ y := u.val.val.prop
  have hwy' : (φ v).val ≠ y' := u'.val.val.prop
  have hv_mem : (⟨v.val, hvy⟩ : ({y}ᶜ : Set V)) ∈ KG.supp := u.val.prop
  have hw_mem : (⟨(φ v).val, hwy'⟩ : ({y'}ᶜ : Set W)) ∈ KH.supp := u'.val.prop
  have hvx : v.val ≠ x := fun h => u.prop.1 (Subtype.ext (Subtype.ext h))
  have hwx' : (φ v).val ≠ x' := fun h => u'.prop.1 (Subtype.ext (Subtype.ext h))
  refine ⟨hvy, hwy', hv_mem, hw_mem, hvx, hwx', ?_⟩
  exact ⟨isoDelete e ⟨⟨v.val, hvy⟩, hv_mem⟩, Subtype.ext he⟩

noncomputable def strictSizeCount {V : Type*} [Fintype V] (T : SimpleGraph V) (s : ℕ) : ℕ :=
  ∑ c : V, if IsStrictCentroid T c then
    Nat.card {K : (T.induce {c}ᶜ).ConnectedComponent // Nat.card K.supp = s} else 0

theorem strictSizeCount_eq {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c₀ : V} (hc₀ : IsStrictCentroid T c₀) (s : ℕ) :
    strictSizeCount T s =
      Nat.card {K : (T.induce {c₀}ᶜ).ConnectedComponent // Nat.card K.supp = s} := by
  unfold strictSizeCount
  rw [Finset.sum_eq_single c₀]
  · simp [hc₀]
  · intro c _ hne
    rw [if_neg]
    intro hc
    exact hne (zz0l hT hc₀ (fun K => (hc K).le))
  · intro h; exact (h (Finset.mem_univ c₀)).elim

theorem strictSizeCount_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s : ℕ) :
    strictSizeCount G s = strictSizeCount H s := by
  unfold strictSizeCount
  refine Fintype.sum_equiv e.toEquiv _ _ fun c => ?_
  simp only [RelIso.coe_fn_toEquiv]
  by_cases hc : IsStrictCentroid G c
  · rw [if_pos hc, if_pos ((zz0t e c).mp hc)]
    exact Nat.card_congr (Equiv.subtypeEquiv (isoCompEquiv e c) fun K => by
      rw [zz10])
  · rw [if_neg hc, if_neg (mt (zz0t e c).mpr hc)]

def hasStrictResidual {V U : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (s : ℕ) (F : SimpleGraph U) (r : U) : Prop :=
  ∃ c : V, IsStrictCentroid T c ∧
    ∃ K : (T.induce {c}ᶜ).ConnectedComponent, Nat.card K.supp = s ∧
      (∀ J : (T.induce {c}ᶜ).ConnectedComponent, Nat.card J.supp = s → J = K) ∧
      RootedIso (sideComp T (zz07 hT c K).symm).toSimpleGraph
        ⟨⟨c, (zz07 hT c K).ne⟩, rfl⟩ F r

private theorem zz0z {V : Type*} {G : SimpleGraph V} {x y₁ y₂ : V}
    (h₁ : G.Adj y₁ x) (h₂ : G.Adj y₂ x) (heq : y₁ = y₂) :
    RootedIso (sideComp G h₁).toSimpleGraph ⟨⟨x, h₁.ne'⟩, rfl⟩
      (sideComp G h₂).toSimpleGraph ⟨⟨x, h₂.ne'⟩, rfl⟩ := by
  subst heq
  exact RootedIso.refl _ _

private theorem hasStrictResidual_mp {V W U : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (s : ℕ) (F : SimpleGraph U) (r : U) :
    hasStrictResidual hG s F r → hasStrictResidual hH s F r := by
  rintro ⟨c, hc, K, hKs, huniq, hres⟩
  let L := isoCompEquiv e c K
  refine ⟨e c, (zz0t e c).mp hc, L, ?_, ?_, ?_⟩
  · rw [zz10]; exact hKs
  · intro J hJs
    obtain ⟨K', rfl⟩ := (isoCompEquiv e c).surjective J
    rw [zz10] at hJs
    rw [huniq K' hJs]
  · have h1 : H.Adj (e c) (e (branchRoot hG c K).val.val) :=
      e.map_rel_iff.mpr (zz07 hG c K)
    have hmem : (⟨e (branchRoot hG c K).val.val, h1.ne'⟩ : ({e c}ᶜ : Set W)) ∈ L.supp := by
      change (H.induce {e c}ᶜ).connectedComponentMk ((isoDelete e c).toHom (branchRoot hG c K).val) =
        ConnectedComponent.map (isoDelete e c).toHom K
      rw [← ConnectedComponent.map_mk, (branchRoot hG c K).prop]
    have hreq : e (branchRoot hG c K).val.val = (branchRoot hH (e c) L).val.val :=
      congrArg (fun z : L.supp => z.val.val)
        ((zz0g hH (e c) L ⟨⟨e (branchRoot hG c K).val.val, h1.ne'⟩, hmem⟩).mp h1)
    let rG := (branchRoot hG c K).val.val
    have hside' := zz13 hG hH e rG (sideComp G (zz07 hG c K).symm)
    rw [zz03 hG (zz07 hG c K).symm] at hside'
    have hside : RootedIso
        (sideComp G (zz07 hG c K).symm).toSimpleGraph
        ⟨⟨c, (zz07 hG c K).ne⟩, rfl⟩
        (sideComp H (zz07 hH (e c) L).symm).toSimpleGraph
        ⟨⟨e c, (zz07 hH (e c) L).ne⟩, rfl⟩ := by
      have hbr2 : branchRoot hH (e rG) (isoCompEquiv e rG (sideComp G (zz07 hG c K).symm)) =
          ⟨⟨e c, (e.map_rel_iff.mpr (zz07 hG c K)).ne⟩, rfl⟩ :=
        zz03 hH (e.map_rel_iff.mpr (zz07 hG c K)).symm
      rw [hbr2] at hside'
      exact hside'.trans (zz0z
        (e.map_rel_iff.mpr (zz07 hG c K)).symm
        (zz07 hH (e c) L).symm hreq)
    exact hside.symm.trans hres

theorem hasStrictResidual_iso {V W U : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (s : ℕ) (F : SimpleGraph U) (r : U) :
    hasStrictResidual hG s F r ↔ hasStrictResidual hH s F r :=
  ⟨hasStrictResidual_mp hG hH e s F r, hasStrictResidual_mp hH hG e.symm s F r⟩

def hasStrictBranchStem {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (s h : ℕ) : Prop :=
  ∃ c : V, IsStrictCentroid T c ∧
    ∃ K : (T.induce {c}ᶜ).ConnectedComponent,
      Nat.card K.supp = s ∧ stemLen K.toSimpleGraph (branchRoot hT c K) = h

private theorem hasStrictBranchStem_mp {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (s h : ℕ) :
    hasStrictBranchStem hG s h → hasStrictBranchStem hH s h := by
  rintro ⟨c, hc, K, hKs, hst⟩
  refine ⟨e c, (zz0t e c).mp hc, isoCompEquiv e c K, ?_, ?_⟩
  · rw [zz10]; exact hKs
  · rw [← stemLen_congr K.connected_toSimpleGraph (zz13 hG hH e c K)]
    exact hst

theorem zz0r {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (s h : ℕ) :
    hasStrictBranchStem hG s h ↔ hasStrictBranchStem hH s h :=
  ⟨hasStrictBranchStem_mp hG hH e s h, hasStrictBranchStem_mp hH hG e.symm s h⟩

def hasStrictBranchStemIso {V U : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (s h : ℕ) (F : SimpleGraph U) (r : U) : Prop :=
  ∃ c : V, IsStrictCentroid T c ∧
    ∃ K : (T.induce {c}ᶜ).ConnectedComponent,
      Nat.card K.supp = s ∧ stemLen K.toSimpleGraph (branchRoot hT c K) = h ∧
      RootedIso K.toSimpleGraph (branchRoot hT c K) F r

private theorem hasStrictBranchStemIso_mp {V W U : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (s h : ℕ) (F : SimpleGraph U) (r : U) :
    hasStrictBranchStemIso hG s h F r → hasStrictBranchStemIso hH s h F r := by
  rintro ⟨c, hc, K, hKs, hst, hiso⟩
  have hr := zz13 hG hH e c K
  refine ⟨e c, (zz0t e c).mp hc, isoCompEquiv e c K, ?_, ?_, hr.symm.trans hiso⟩
  · rw [zz10]; exact hKs
  · rw [← stemLen_congr K.connected_toSimpleGraph hr]; exact hst

theorem hasStrictBranchStemIso_iso {V W U : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (s h : ℕ) (F : SimpleGraph U) (r : U) :
    hasStrictBranchStemIso hG s h F r ↔ hasStrictBranchStemIso hH s h F r :=
  ⟨hasStrictBranchStemIso_mp hG hH e s h F r, hasStrictBranchStemIso_mp hH hG e.symm s h F r⟩

def isBicentroidal {V : Type*} [Finite V] (T : SimpleGraph V) : Prop :=
  ∃ p : T.Dart, halfDart T p

noncomputable def isoDartEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.Dart ≃ H.Dart where
  toFun p := ⟨(e p.fst, e p.snd), e.map_rel_iff.mpr p.adj⟩
  invFun q := ⟨(e.symm q.fst, e.symm q.snd), e.symm.map_rel_iff.mpr q.adj⟩
  left_inv _ := Dart.ext _ _ (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
  right_inv _ := Dart.ext _ _ (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))

theorem zz0u {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H) (p : G.Dart) :
    RootedIso (edgeComponent p).toSimpleGraph ⟨⟨p.snd, p.snd_ne_fst⟩, rfl⟩
      (edgeComponent (isoDartEquiv e p)).toSimpleGraph
      ⟨⟨(isoDartEquiv e p).snd, (isoDartEquiv e p).snd_ne_fst⟩, rfl⟩ := by
  have hr := zz13 hG hH e p.fst (edgeComponent p)
  have hb1 : branchRoot hG p.fst (edgeComponent p) = ⟨⟨p.snd, p.snd_ne_fst⟩, rfl⟩ :=
    zz03 hG p.adj
  have hb2 : branchRoot hH (e p.fst) (isoCompEquiv e p.fst (edgeComponent p)) =
      ⟨⟨(isoDartEquiv e p).snd, (isoDartEquiv e p).snd_ne_fst⟩, rfl⟩ :=
    zz03 hH (isoDartEquiv e p).adj
  rw [hb1, hb2] at hr
  exact hr

theorem zz0p {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (p : G.Dart) :
    halfDart G p ↔ halfDart H (isoDartEquiv e p) := by
  unfold halfDart
  have hc : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  have hsz : Nat.card (edgeComponent (isoDartEquiv e p)).supp = Nat.card (edgeComponent p).supp :=
    zz10 e p.fst (edgeComponent p)
  rw [hsz, hc]

theorem isBicentroidal_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    isBicentroidal G ↔ isBicentroidal H := by
  constructor
  · rintro ⟨p, hp⟩; exact ⟨isoDartEquiv e p, (zz0p e p).mp hp⟩
  · rintro ⟨q, hq⟩
    refine ⟨(isoDartEquiv e).symm q, (zz0p e _).mpr ?_⟩
    simpa using hq

noncomputable def halfTreeCount {V U : Type*} [Finite V]
    (T : SimpleGraph V) (F : SimpleGraph U) (r : U) : ℕ :=
  Nat.card {p : T.Dart // halfDart T p ∧
    RootedIso (edgeComponent p).toSimpleGraph ⟨⟨p.snd, p.snd_ne_fst⟩, rfl⟩ F r}

theorem halfTreeCount_iso {V W U : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (F : SimpleGraph U) (r : U) :
    halfTreeCount G F r = halfTreeCount H F r := by
  unfold halfTreeCount
  refine Nat.card_congr (Equiv.subtypeEquiv (isoDartEquiv e) fun p => ?_)
  have hr := zz0u hG hH e p
  have hh := zz0p e p
  exact and_congr hh ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩

theorem halfTreeCount_eq {V U : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (hadj : T.Adj x y) (hx : IsCentroid T x) (hy : IsCentroid T y)
    (F : SimpleGraph U) (r : U) :
    halfTreeCount T F r =
      (if RootedIso (sideComp T hadj).toSimpleGraph ⟨⟨y, hadj.ne'⟩, rfl⟩ F r then 1 else 0) +
      (if RootedIso (sideComp T hadj.symm).toSimpleGraph ⟨⟨x, hadj.ne⟩, rfl⟩ F r then 1 else 0) := by
  classical
  obtain ⟨_, _, hdarts⟩ := bicentroid_unique_pair hT hadj.ne' hx hy
  let p₁ : T.Dart := ⟨(x, y), hadj⟩
  let p₂ : T.Dart := ⟨(y, x), hadj.symm⟩
  have hp12 : p₁ ≠ p₂ := fun h => hadj.ne (congrArg (fun q : T.Dart => q.fst) h)
  have h1 : halfDart T p₁ := (hdarts p₁).mpr (Or.inl ⟨rfl, rfl⟩)
  have h2 : halfDart T p₂ := (hdarts p₂).mpr (Or.inr ⟨rfl, rfl⟩)
  unfold halfTreeCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₁)]
  have hm2 : p₂ ∈ Finset.univ.erase p₁ := Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_univ p₂⟩
  rw [← Finset.add_sum_erase _ _ hm2]
  have hzero : ∑ q ∈ (Finset.univ.erase p₁).erase p₂,
      (if halfDart T q ∧ RootedIso (edgeComponent q).toSimpleGraph ⟨⟨q.snd, q.snd_ne_fst⟩, rfl⟩ F r
        then (1 : ℕ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    rw [if_neg]
    rintro ⟨hqh, _⟩
    have hq1 : q ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    have hq2 : q ≠ p₂ := (Finset.mem_erase.mp hq).1
    rcases (hdarts q).mp hqh with ⟨hf, hs⟩ | ⟨hf, hs⟩
    · exact hq1 (Dart.ext _ _ (Prod.ext hf hs))
    · exact hq2 (Dart.ext _ _ (Prod.ext hf hs))
  rw [hzero, Nat.add_zero]
  simp only [p₁, p₂, h1, h2, true_and]
  rfl

def hasHalfTree {V U : Type*} [Finite V] (T : SimpleGraph V) (F : SimpleGraph U) (r : U) : Prop :=
  ∃ p : T.Dart, halfDart T p ∧
    RootedIso (edgeComponent p).toSimpleGraph ⟨⟨p.snd, p.snd_ne_fst⟩, rfl⟩ F r

private theorem hasHalfTree_mp {V W U : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (F : SimpleGraph U) (r : U) :
    hasHalfTree G F r → hasHalfTree H F r := by
  rintro ⟨p, hp, hr⟩
  exact ⟨isoDartEquiv e p, (zz0p e p).mp hp,
    (zz0u hG hH e p).symm.trans hr⟩

theorem hasHalfTree_iso {V W U : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (F : SimpleGraph U) (r : U) :
    hasHalfTree G F r ↔ hasHalfTree H F r :=
  ⟨hasHalfTree_mp hG hH e F r, hasHalfTree_mp hH hG e.symm F r⟩

def hasHalfTreeStem {V : Type*} [Fintype V] (T : SimpleGraph V) (h : ℕ) : Prop :=
  ∃ p : T.Dart, halfDart T p ∧
    stemLen (edgeComponent p).toSimpleGraph ⟨⟨p.snd, p.snd_ne_fst⟩, rfl⟩ = h

private theorem hasHalfTreeStem_mp {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (h : ℕ) :
    hasHalfTreeStem G h → hasHalfTreeStem H h := by
  rintro ⟨p, hp, hst⟩
  refine ⟨isoDartEquiv e p, (zz0p e p).mp hp, ?_⟩
  rw [← stemLen_congr (edgeComponent p).connected_toSimpleGraph (zz0u hG hH e p)]
  exact hst

theorem zz14 {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (h : ℕ) :
    hasHalfTreeStem G h ↔ hasHalfTreeStem H h :=
  ⟨hasHalfTreeStem_mp hG hH e h, hasHalfTreeStem_mp hH hG e.symm h⟩

def hasHalfTreeStemIso {V U : Type*} [Fintype V] (T : SimpleGraph V) (h : ℕ)
    (F : SimpleGraph U) (r : U) : Prop :=
  ∃ p : T.Dart, halfDart T p ∧
    stemLen (edgeComponent p).toSimpleGraph ⟨⟨p.snd, p.snd_ne_fst⟩, rfl⟩ = h ∧
    RootedIso (edgeComponent p).toSimpleGraph ⟨⟨p.snd, p.snd_ne_fst⟩, rfl⟩ F r

private theorem hasHalfTreeStemIso_mp {V W U : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (h : ℕ) (F : SimpleGraph U) (r : U) :
    hasHalfTreeStemIso G h F r → hasHalfTreeStemIso H h F r := by
  rintro ⟨p, hp, hst, hiso⟩
  have hr := zz0u hG hH e p
  refine ⟨isoDartEquiv e p, (zz0p e p).mp hp, ?_, hr.symm.trans hiso⟩
  rw [← stemLen_congr (edgeComponent p).connected_toSimpleGraph hr]
  exact hst

theorem hasHalfTreeStemIso_iso {V W U : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (h : ℕ) (F : SimpleGraph U) (r : U) :
    hasHalfTreeStemIso G h F r ↔ hasHalfTreeStemIso H h F r :=
  ⟨hasHalfTreeStemIso_mp hG hH e h F r, hasHalfTreeStemIso_mp hH hG e.symm h F r⟩

theorem RootedIso.nat_card_neighborSet_root {U V : Type*}
    {F : SimpleGraph U} {r : U} {G : SimpleGraph V} {s : V}
    (h : RootedIso F r G s) :
    Nat.card (F.neighborSet r) = Nat.card (G.neighborSet s) := by
  obtain ⟨e, rfl⟩ := h
  exact Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun x => e.map_rel_iff.symm)

def hasOtherHalfOfDegOne {V U₁ U₂ : Type*} [Finite V] (T : SimpleGraph V)
    (F₁ : SimpleGraph U₁) (r₁ : U₁) (F₂ : SimpleGraph U₂) (r₂ : U₂) : Prop :=
  ∃ p : T.Dart, halfDart T p ∧
    RootedIso (edgeComponent p).toSimpleGraph ⟨⟨p.snd, p.snd_ne_fst⟩, rfl⟩ F₁ r₁ ∧
    Nat.card ((edgeComponent p.symm).toSimpleGraph.neighborSet ⟨⟨p.fst, p.fst_ne_snd⟩, rfl⟩) = 1 ∧
    RootedIso (edgeComponent p.symm).toSimpleGraph ⟨⟨p.fst, p.fst_ne_snd⟩, rfl⟩ F₂ r₂

private theorem hasOtherHalfOfDegOne_mp {V W U₁ U₂ : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (F₁ : SimpleGraph U₁) (r₁ : U₁) (F₂ : SimpleGraph U₂) (r₂ : U₂) :
    hasOtherHalfOfDegOne G F₁ r₁ F₂ r₂ → hasOtherHalfOfDegOne H F₁ r₁ F₂ r₂ := by
  rintro ⟨p, hp, h1, hdeg, h2⟩
  have hr1 := zz0u hG hH e p
  have hr2 := zz0u hG hH e p.symm
  refine ⟨isoDartEquiv e p, (zz0p e p).mp hp, hr1.symm.trans h1, ?_, ?_⟩
  · exact hr2.nat_card_neighborSet_root.symm.trans hdeg
  · exact hr2.symm.trans h2

theorem hasOtherHalfOfDegOne_iso {V W U₁ U₂ : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (e : G ≃g H) (F₁ : SimpleGraph U₁) (r₁ : U₁) (F₂ : SimpleGraph U₂) (r₂ : U₂) :
    hasOtherHalfOfDegOne G F₁ r₁ F₂ r₂ ↔ hasOtherHalfOfDegOne H F₁ r₁ F₂ r₂ :=
  ⟨hasOtherHalfOfDegOne_mp hG hH e F₁ r₁ F₂ r₂, hasOtherHalfOfDegOne_mp hH hG e.symm F₁ r₁ F₂ r₂⟩

end KellyTree



namespace KellyTree

open SimpleGraph ReconstructionConjecture
open scoped BigOperators Classical

theorem sum_branch_cards {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V)
    [Fintype (G.induce {c}ᶜ).ConnectedComponent] :
    ∑ K : (G.induce {c}ᶜ).ConnectedComponent, Nat.card K.supp = Fintype.card V - 1 := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (G.induce {c}ᶜ).connectedComponentMk)
  rw [Fintype.card_sigma, Fintype.card_compl_set, @Fintype.card_unique ({c} : Set V)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.refl _)

theorem zz0x {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) (c : V)
    [Fintype (G.induce {c}ᶜ).ConnectedComponent] :
    Fintype.card (G.induce {c}ᶜ).ConnectedComponent = G.degree c := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun K => ⟨(branchRoot hG c K).val.val, zz07 hG c K⟩
      invFun := fun y => (G.induce {c}ᶜ).connectedComponentMk ⟨y.val, ((G.mem_neighborSet _ _).mp y.prop).ne'⟩
      left_inv := fun K => (branchRoot hG c K).prop
      right_inv := fun y => Subtype.ext (congrArg (fun z : ({c}ᶜ : Set V) => z.val)
        ((zz0w hG c _).unique
          ⟨(branchRoot hG c _).prop, zz07 hG c _⟩
          ⟨rfl, (G.mem_neighborSet _ _).mp y.prop⟩)) }

theorem comp_card_pos {V : Type*} [Finite V] {G : SimpleGraph V}
    (K : G.ConnectedComponent) : 1 ≤ Nat.card K.supp := by
  obtain ⟨z, hz⟩ := K.nonempty_supp
  exact Nat.card_pos_iff.mpr ⟨⟨⟨z, hz⟩⟩, inferInstance⟩

theorem zz0h {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {c : V} (hdeg : G.degree c = 2)
    (K₀ : (G.induce {c}ᶜ).ConnectedComponent) :
    ∃ K₁ : (G.induce {c}ᶜ).ConnectedComponent,
      K₁ ≠ K₀ ∧
      (∀ K : (G.induce {c}ᶜ).ConnectedComponent, K = K₀ ∨ K = K₁) ∧
      Nat.card K₀.supp + Nat.card K₁.supp = Fintype.card V - 1 := by
  have hcard : Fintype.card (G.induce {c}ᶜ).ConnectedComponent = 2 :=
    (zz0x hG c).trans hdeg
  have h1 : (Finset.univ.erase K₀).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ K₀), Finset.card_univ, hcard]
  obtain ⟨K₁, hK₁⟩ := Finset.card_eq_one.mp h1
  have hmem : K₁ ∈ Finset.univ.erase K₀ := by rw [hK₁]; exact Finset.mem_singleton_self K₁
  have hne : K₁ ≠ K₀ := (Finset.mem_erase.mp hmem).1
  have hall : ∀ K : (G.induce {c}ᶜ).ConnectedComponent, K = K₀ ∨ K = K₁ := by
    intro K
    by_cases h : K = K₀
    · exact Or.inl h
    · right
      have : K ∈ Finset.univ.erase K₀ := Finset.mem_erase.mpr ⟨h, Finset.mem_univ K⟩
      rw [hK₁] at this
      exact Finset.mem_singleton.mp this
  refine ⟨K₁, hne, hall, ?_⟩
  have hsum := sum_branch_cards G c
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun K : (G.induce {c}ᶜ).ConnectedComponent => Nat.card K.supp) (Finset.mem_univ K₀)
  rw [hK₁, Finset.sum_singleton] at hsplit
  rw [← hsum]
  exact hsplit

theorem zz15 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {c : V} (hdeg : 3 ≤ G.degree c)
    (K₀ K : (G.induce {c}ᶜ).ConnectedComponent) (hne : K ≠ K₀) :
    Nat.card K₀.supp + Nat.card K.supp + 1 ≤ Fintype.card V - 1 := by
  have hcard : 3 ≤ Fintype.card (G.induce {c}ᶜ).ConnectedComponent := by
    rw [zz0x hG c]; exact hdeg
  have hne2 : ((Finset.univ.erase K₀).erase K).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ K⟩),
      Finset.card_erase_of_mem (Finset.mem_univ K₀), Finset.card_univ]
    omega
  obtain ⟨K₂, hK₂⟩ := hne2
  have hsum := sum_branch_cards G c
  have h1 := Finset.add_sum_erase Finset.univ
    (fun J : (G.induce {c}ᶜ).ConnectedComponent => Nat.card J.supp) (Finset.mem_univ K₀)
  have h2 := Finset.add_sum_erase (Finset.univ.erase K₀)
    (fun J : (G.induce {c}ᶜ).ConnectedComponent => Nat.card J.supp)
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ K⟩)
  have h3 := Finset.add_sum_erase ((Finset.univ.erase K₀).erase K)
    (fun J : (G.induce {c}ᶜ).ConnectedComponent => Nat.card J.supp) hK₂
  rw [← h3] at h2
  rw [← h2] at h1
  rw [hsum] at h1
  have hpos := comp_card_pos K₂
  omega

theorem zz0b {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {x y : V} (hadj : G.Adj x y) :
    (sideComp G hadj).toSimpleGraph.degree ⟨⟨y, hadj.ne'⟩, rfl⟩ = G.degree y - 1 := by
  have hbr := zz0a hG x (sideComp G hadj) ⟨⟨y, hadj.ne'⟩, rfl⟩
  rw [zz03 hG hadj, if_pos rfl] at hbr
  exact hbr

private theorem zz0d {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {c c' : V} (hadj : G.Adj c c')
    (h2 : 2 ≤ Nat.card (sideComp G hadj.symm).supp) : 2 ≤ G.degree c := by
  let A := sideComp G hadj.symm
  have hcA : 2 ≤ Fintype.card A.supp := by rw [← Nat.card_eq_fintype_card]; exact h2
  have : Nontrivial A.supp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos := (zz09 hG c' A).connected.preconnected.degree_pos_of_nontrivial
    ⟨⟨c, hadj.ne⟩, rfl⟩
  have hbr : A.toSimpleGraph.degree ⟨⟨c, hadj.ne⟩, rfl⟩ = G.degree c - 1 :=
    zz0b hG hadj.symm
  omega

private theorem bicentroid_leaf_card_strict {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {c c' v : V} (hadj : G.Adj c c')
    {M : ℕ} (hMA : Nat.card (sideComp G hadj.symm).supp = M)
    (hMB : Nat.card (sideComp G hadj).supp = M) (h2M : 2 ≤ M)
    (hv : G.degree v = 1) (hvA : v ∈ branchSet (sideComp G hadj.symm)) :
    have hvc : v ≠ c := fun h => by
      have := zz0d hG hadj (by omega); rw [h] at hv; omega
    have hvc' : v ≠ c' := fun h => by
      have := zz0d hG hadj.symm (by omega); rw [h] at hv; omega
    let G' := G.induce {v}ᶜ
    let c_v : ({v}ᶜ : Set V) := ⟨c, hvc.symm⟩
    let c'_v : ({v}ᶜ : Set V) := ⟨c', hvc'.symm⟩
    have hadj' : G'.Adj c_v c'_v := hadj
    have hv_mem : (⟨v, hvc'⟩ : ({c'}ᶜ : Set V)) ∈ (sideComp G hadj.symm).supp := by
      obtain ⟨z, hz, hzv⟩ := hvA
      have : (⟨v, hvc'⟩ : ({c'}ᶜ : Set V)) = z := Subtype.ext hzv.symm
      rwa [this]
    IsStrictCentroid G' c'_v ∧
    Nat.card (sideComp G' hadj'.symm).supp = M - 1 ∧
    RootedIso (sideComp G' hadj').toSimpleGraph ⟨⟨c'_v, hadj'.ne'⟩, rfl⟩
      (sideComp G hadj).toSimpleGraph ⟨⟨c', hadj.ne'⟩, rfl⟩ ∧
    RootedIso (sideComp G' hadj'.symm).toSimpleGraph ⟨⟨c_v, hadj'.ne⟩, rfl⟩
      ((sideComp G hadj.symm).toSimpleGraph.induce {⟨⟨v, hvc'⟩, hv_mem⟩}ᶜ)
      ⟨⟨⟨c, hadj.ne⟩, rfl⟩, fun h => hvc (congrArg (fun z : (sideComp G hadj.symm).supp => z.val.val) h.symm)⟩ := by
  intro hvc hvc' G' c_v c'_v hadj' hv_mem
  have hcardV : Fintype.card V = 2 * M := by
    have := zz0c hG hadj
    rw [Nat.card_eq_fintype_card (α := V), hMA, hMB] at this
    omega
  have hcardG' : Fintype.card ({v}ᶜ : Set V) = 2 * M - 1 := by
    rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set V), hcardV]
  obtain ⟨hBiso, hAiso⟩ := delete_leaf_edge_sides hG hadj hv hvc hvc' hv_mem
  have hJA_card : Nat.card (sideComp G' hadj'.symm).supp = M - 1 := by
    have hc1 : Nat.card (sideComp G' hadj'.symm).supp =
        Nat.card ({(⟨⟨v, hvc'⟩, hv_mem⟩ : (sideComp G hadj.symm).supp)}ᶜ :
          Set (sideComp G hadj.symm).supp) := by
      convert hAiso.nat_card_eq
      exact Iff.rfl
    rw [hc1, Nat.card_eq_fintype_card, Fintype.card_compl_set,
      @Fintype.card_unique ({(⟨⟨v, hvc'⟩, hv_mem⟩ : (sideComp G hadj.symm).supp)} :
        Set (sideComp G hadj.symm).supp), ← Nat.card_eq_fintype_card, hMA]
  have hstrict : IsStrictCentroid G' c'_v := by
    intro J
    rw [Nat.card_eq_fintype_card (α := ({v}ᶜ : Set V)), hcardG']
    by_cases hJ : J = sideComp G' hadj'.symm
    · rw [hJ, hJA_card]; omega
    · have hsum := sum_branch_cards G' c'_v
      rw [hcardG'] at hsum
      have h1 := Finset.add_sum_erase Finset.univ
        (fun K : (G'.induce {c'_v}ᶜ).ConnectedComponent => Nat.card K.supp)
        (Finset.mem_univ (sideComp G' hadj'.symm))
      have h2 := Finset.add_sum_erase (Finset.univ.erase (sideComp G' hadj'.symm))
        (fun K : (G'.induce {c'_v}ᶜ).ConnectedComponent => Nat.card K.supp)
        (Finset.mem_erase.mpr ⟨hJ, Finset.mem_univ J⟩)
      rw [← h2, hJA_card] at h1
      rw [hsum] at h1
      omega
  exact ⟨hstrict, hJA_card, hBiso, hAiso⟩

private theorem zz06 {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {c c' v : V} (hadj : G.Adj c c')
    {M : ℕ} (hMA : Nat.card (sideComp G hadj.symm).supp = M)
    (hMB : Nat.card (sideComp G hadj).supp = M) (h2M : 2 ≤ M)
    (hdegc' : 3 ≤ G.degree c')
    (hv : G.degree v = 1) (hvA : v ∈ branchSet (sideComp G hadj.symm)) :
    let G' := G.induce {v}ᶜ
    let hG' := zz00 hG hv
    strictSizeCount G' (M - 1) = 1 ∧
    ∀ {U : Type} (F : SimpleGraph U) (r : U),
      hasStrictResidual hG' (M - 1) F r ↔
        RootedIso (sideComp G hadj).toSimpleGraph ⟨⟨c', hadj.ne'⟩, rfl⟩ F r := by
  intro G' hG'
  have hvc : v ≠ c := fun h => by
    have := zz0d hG hadj (by omega); rw [h] at hv; omega
  have hvc' : v ≠ c' := fun h => by
    have := zz0d hG hadj.symm (by omega); rw [h] at hv; omega
  let c_v : ({v}ᶜ : Set V) := ⟨c, hvc.symm⟩
  let c'_v : ({v}ᶜ : Set V) := ⟨c', hvc'.symm⟩
  have hadj' : G'.Adj c_v c'_v := hadj
  obtain ⟨hstrict, hJA_card, hBiso, _⟩ :=
    bicentroid_leaf_card_strict hG hadj hMA hMB h2M hv hvA
  have hcardV : Fintype.card V = 2 * M := by
    have := zz0c hG hadj
    rw [Nat.card_eq_fintype_card (α := V), hMA, hMB] at this
    omega
  have hcardG' : Fintype.card ({v}ᶜ : Set V) = 2 * M - 1 := by
    rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set V), hcardV]
  have hnotadj : ¬ G.Adj v c' := by
    intro had
    have hvc_mem : (⟨v, hvc⟩ : ({c}ᶜ : Set V)) ∈ (sideComp G hadj).supp :=
      (sideComp G hadj).mem_supp_of_adj_mem_supp rfl had.symm
    rw [zz05 hG hadj] at hvA
    exact hvA ⟨⟨v, hvc⟩, hvc_mem, rfl⟩
  have hdegc'_v : 3 ≤ G'.degree c'_v := by
    have hd := zz12 G v c'_v
    change G'.degree c'_v = G.degree c' - if G.Adj v c' then 1 else 0 at hd
    rw [if_neg hnotadj, Nat.sub_zero] at hd
    omega
  have huniq : ∀ J : (G'.induce {c'_v}ᶜ).ConnectedComponent,
      Nat.card J.supp = M - 1 → J = sideComp G' hadj'.symm := by
    intro J hJsz
    by_contra hne
    have hlt := zz15 hG' hdegc'_v (sideComp G' hadj'.symm) J hne
    rw [hJA_card, hcardG'] at hlt
    omega
  constructor
  · rw [strictSizeCount_eq hG' hstrict]
    have : Unique {K : (G'.induce {c'_v}ᶜ).ConnectedComponent // Nat.card K.supp = M - 1} :=
      { default := ⟨sideComp G' hadj'.symm, hJA_card⟩
        uniq := fun x => Subtype.ext (huniq x.val x.prop) }
    exact Nat.card_unique
  · intro U F r
    constructor
    · rintro ⟨x, hx, K, hKsz, _, hres⟩
      have hxc : x = c'_v := zz0l hG' hstrict (fun J => (hx J).le)
      subst hxc
      have hKe : K = sideComp G' hadj'.symm := huniq K hKsz
      subst hKe
      have hreq : (branchRoot hG' c'_v (sideComp G' hadj'.symm)).val.val = c_v :=
        congrArg (fun z : (sideComp G' hadj'.symm).supp => z.val.val)
          (zz03 hG' hadj'.symm)
      have hcgr := zz0z
        (zz07 hG' c'_v (sideComp G' hadj'.symm)).symm hadj' hreq
      exact hBiso.symm.trans (hcgr.symm.trans hres)
    · intro hiso
      refine ⟨c'_v, hstrict, sideComp G' hadj'.symm, hJA_card, huniq, ?_⟩
      have hreq : (branchRoot hG' c'_v (sideComp G' hadj'.symm)).val.val = c_v :=
        congrArg (fun z : (sideComp G' hadj'.symm).supp => z.val.val)
          (zz03 hG' hadj'.symm)
      have hcgr := zz0z
        (zz07 hG' c'_v (sideComp G' hadj'.symm)).symm hadj' hreq
      exact hcgr.trans (hBiso.trans hiso)

private theorem zz01 {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {c c' v : V} (hadj : G.Adj c c')
    {M : ℕ} (hMA : Nat.card (sideComp G hadj.symm).supp = M)
    (hMB : Nat.card (sideComp G hadj).supp = M) (h2M : 2 ≤ M)
    (hdegc' : G.degree c' = 2)
    (b₁ : ({(⟨⟨c', hadj.ne'⟩, rfl⟩ : (sideComp G hadj).supp)}ᶜ : Set (sideComp G hadj).supp))
    (hb₁ : (sideComp G hadj).toSimpleGraph.Adj ⟨⟨c', hadj.ne'⟩, rfl⟩ b₁.val)
    (hv : G.degree v = 1) (hvA : v ∈ branchSet (sideComp G hadj.symm)) :
    let B := sideComp G hadj
    let rB : B.supp := ⟨⟨c', hadj.ne'⟩, rfl⟩
    let B₁ := B.toSimpleGraph.induce {rB}ᶜ
    let G' := G.induce {v}ᶜ
    let hG' := zz00 hG hv
    have hvc : v ≠ c := fun h => by
      have := zz0d hG hadj (by omega); rw [h] at hv; omega
    have hvc' : v ≠ c' := fun h => by
      have := zz0d hG hadj.symm (by omega); rw [h] at hv; omega
    have hv_mem : (⟨v, hvc'⟩ : ({c'}ᶜ : Set V)) ∈ (sideComp G hadj.symm).supp := by
      obtain ⟨z, hz, hzv⟩ := hvA
      have : (⟨v, hvc'⟩ : ({c'}ᶜ : Set V)) = z := Subtype.ext hzv.symm
      rwa [this]
    let Av := (sideComp G hadj.symm).toSimpleGraph.induce {⟨⟨v, hvc'⟩, hv_mem⟩}ᶜ
    let rAv : ({(⟨⟨v, hvc'⟩, hv_mem⟩ : (sideComp G hadj.symm).supp)}ᶜ :
      Set (sideComp G hadj.symm).supp) :=
      ⟨⟨⟨c, hadj.ne⟩, rfl⟩, fun h => hvc (congrArg (fun z : (sideComp G hadj.symm).supp => z.val.val) h.symm)⟩
    strictSizeCount G' (M - 1) = 2 ∧
    (∀ {U : Type} (F : SimpleGraph U) (r : U),
      strictBranchCount hG' F r =
        (if RootedIso B₁ b₁ F r then 1 else 0) + (if RootedIso Av rAv F r then 1 else 0)) ∧
    (∀ h : ℕ, hasStrictBranchStem hG' (M - 1) h ↔ stemLen B₁ b₁ = h ∨ stemLen Av rAv = h) ∧
    (∀ {U : Type} (h : ℕ) (F : SimpleGraph U) (r : U),
      hasStrictBranchStemIso hG' (M - 1) h F r ↔
        (stemLen B₁ b₁ = h ∧ RootedIso B₁ b₁ F r) ∨
        (stemLen Av rAv = h ∧ RootedIso Av rAv F r)) := by
  intro B rB B₁ G' hG' hvc hvc' hv_mem Av rAv
  have hdegB : B.toSimpleGraph.degree rB = 1 := by
    rw [show B.toSimpleGraph.degree rB = G.degree c' - 1 from zz0b hG hadj]; omega
  let c_v : ({v}ᶜ : Set V) := ⟨c, hvc.symm⟩
  let c'_v : ({v}ᶜ : Set V) := ⟨c', hvc'.symm⟩
  have hadj' : G'.Adj c_v c'_v := hadj
  obtain ⟨hstrict, hJA_card, _, hAiso⟩ :=
    bicentroid_leaf_card_strict hG hadj hMA hMB h2M hv hvA
  have hcardV : Fintype.card V = 2 * M := by
    have := zz0c hG hadj
    rw [Nat.card_eq_fintype_card (α := V), hMA, hMB] at this
    omega
  have hcardG' : Fintype.card ({v}ᶜ : Set V) = 2 * M - 1 := by
    rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set V), hcardV]
  have hnotadj : ¬ G.Adj v c' := by
    intro had
    have hvc_mem : (⟨v, hvc⟩ : ({c}ᶜ : Set V)) ∈ (sideComp G hadj).supp :=
      (sideComp G hadj).mem_supp_of_adj_mem_supp rfl had.symm
    rw [zz05 hG hadj] at hvA
    exact hvA ⟨⟨v, hvc⟩, hvc_mem, rfl⟩
  have hdegc'_v : G'.degree c'_v = 2 := by
    have hd := zz12 G v c'_v
    change G'.degree c'_v = G.degree c' - if G.Adj v c' then 1 else 0 at hd
    rw [if_neg hnotadj, Nat.sub_zero, hdegc'] at hd
    exact hd
  obtain ⟨JB, hJBne, hJall, hJsum⟩ :=
    zz0h hG' hdegc'_v (sideComp G' hadj'.symm)
  have hJB_card : Nat.card JB.supp = M - 1 := by
    rw [hJA_card, hcardG'] at hJsum; omega
  have hJB_iso : RootedIso JB.toSimpleGraph (branchRoot hG' c'_v JB) B₁ b₁ := by
    obtain ⟨hinj, hother, _, _, _⟩ := zz0f hG hv hvc'
    let ι : G'.induce {c'_v}ᶜ →g G.induce {c'}ᶜ :=
      { toFun := fun z => ⟨z.val.val, fun h => z.prop (Subtype.ext h)⟩
        map_rel' := fun h => h }
    have hKv : (G.induce {c'}ᶜ).connectedComponentMk ⟨v, hvc'⟩ = sideComp G hadj.symm := hv_mem
    have hproj_ne : ConnectedComponent.map ι JB ≠ (G.induce {c'}ᶜ).connectedComponentMk ⟨v, hvc'⟩ := by
      intro heq
      have hproj_JA : ConnectedComponent.map ι (sideComp G' hadj'.symm) = sideComp G hadj.symm := rfl
      exact hJBne (hinj (heq.trans (hKv.trans hproj_JA.symm)))
    have hr1 := hother JB hproj_ne
    let K := ConnectedComponent.map ι JB
    have hKne : K ≠ sideComp G hadj.symm := by rwa [← hKv]
    have hB1_conn : B₁.Connected :=
      (zz09 hG c B).connected.induce_compl_singleton_of_degree_eq_one hdegB
    have hK_iso_B1 : RootedIso K.toSimpleGraph (branchRoot hG c' K) B₁ b₁ := by
      have hmemB (x : K.supp) : x.val.val ∈ branchSet B := by
        have hnotA : x.val.val ∉ branchSet (sideComp G hadj.symm) := by
          rintro ⟨z, hz, hzx⟩
          have hzx' : z = x.val := Subtype.ext hzx
          exact hKne (x.prop.symm.trans (hzx' ▸ hz))
        have hcomp := zz05 hG hadj
        by_contra hnb
        have : x.val.val ∈ branchSet (sideComp G hadj.symm) := by rw [hcomp]; exact hnb
        exact hnotA this
      let toB1 : K.supp → ({rB}ᶜ : Set B.supp) := fun x =>
        have hxc : x.val.val ≠ c := by
          intro h
          have : x.val.val ∈ branchSet (sideComp G hadj.symm) := ⟨⟨c, hadj.ne⟩, rfl, h.symm⟩
          rw [zz05 hG hadj] at this
          exact this (hmemB x)
        have hxB : (⟨x.val.val, hxc⟩ : ({c}ᶜ : Set V)) ∈ B.supp := by
          obtain ⟨z, hz, hzx⟩ := hmemB x
          have : (⟨x.val.val, hxc⟩ : ({c}ᶜ : Set V)) = z := Subtype.ext hzx.symm
          rwa [this]
        ⟨⟨⟨x.val.val, hxc⟩, hxB⟩, fun h => x.val.prop (congrArg (fun z : B.supp => z.val.val) h)⟩
      have hbij : Function.Bijective toB1 := by
        constructor
        · intro a b h
          exact Subtype.ext (Subtype.ext (congrArg (fun z : ({rB}ᶜ : Set B.supp) => z.val.val.val) h))
        · intro y
          have hyc' : y.val.val.val ≠ c' := fun h => y.prop (Subtype.ext (Subtype.ext h))
          have hK_reach : (G.induce {c'}ᶜ).connectedComponentMk ⟨y.val.val.val, hyc'⟩ = K := by
            let g : B₁ →g G.induce {c'}ᶜ :=
              { toFun := fun z => ⟨z.val.val.val, fun h => z.prop (Subtype.ext (Subtype.ext h))⟩
                map_rel' := fun h => h }
            have hb1_ne_A : (G.induce {c'}ᶜ).connectedComponentMk (g b₁) ≠ sideComp G hadj.symm := by
              intro heq
              have h1 : b₁.val.val.val ∈ branchSet (sideComp G hadj.symm) := ⟨g b₁, heq, rfl⟩
              rw [zz05 hG hadj] at h1
              exact h1 ⟨b₁.val.val, b₁.val.prop, rfl⟩
            have hK_eq_b1 : K = (G.induce {c'}ᶜ).connectedComponentMk (g b₁) := by
              obtain ⟨K₁, _, hKall, _⟩ := zz0h hG hdegc' (sideComp G hadj.symm)
              rcases hKall K with hK | h1
              · exact (hKne hK).elim
              · rcases hKall ((G.induce {c'}ᶜ).connectedComponentMk (g b₁)) with h2 | h2
                · exact (hb1_ne_A h2).elim
                · exact h1.trans h2.symm
            rw [hK_eq_b1]
            exact ConnectedComponent.sound ((hB1_conn.preconnected y b₁).map g)
          exact ⟨⟨⟨y.val.val.val, hyc'⟩, hK_reach⟩, Subtype.ext (Subtype.ext (Subtype.ext rfl))⟩
      let iso : K.toSimpleGraph ≃g B₁ :=
        { toEquiv := Equiv.ofBijective toB1 hbij
          map_rel_iff' := Iff.rfl }
      refine ⟨iso, ?_⟩
      obtain ⟨_, _, huB⟩ := degree_eq_one_iff_existsUnique_adj.mp hdegB
      have had1 : B.toSimpleGraph.Adj rB (iso (branchRoot hG c' K)).val := zz07 hG c' K
      exact Subtype.ext ((huB _ had1).trans (huB _ hb₁).symm)
    exact hr1.trans hK_iso_B1
  have hJA_iso : RootedIso (sideComp G' hadj'.symm).toSimpleGraph
      (branchRoot hG' c'_v (sideComp G' hadj'.symm)) Av rAv := by
    rw [zz03 hG' hadj'.symm]
    exact hAiso
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [strictSizeCount_eq hG' hstrict, Nat.card_eq_fintype_card]
    have hcard2 : Fintype.card (G'.induce {c'_v}ᶜ).ConnectedComponent = 2 :=
      (zz0x hG' c'_v).trans hdegc'_v
    have hsz : ∀ K : (G'.induce {c'_v}ᶜ).ConnectedComponent, Nat.card K.supp = M - 1 := by
      intro K; rcases hJall K with rfl | rfl
      · exact hJA_card
      · exact hJB_card
    exact (Fintype.card_congr
      { toFun := fun x => x.val
        invFun := fun K => ⟨K, hsz K⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans hcard2
  · intro U F r
    rw [strictBranchCount_eq hG' hstrict]
    unfold branchCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    have hsum1 := Finset.add_sum_erase Finset.univ
      (fun K : (G'.induce {c'_v}ᶜ).ConnectedComponent =>
        if RootedIso K.toSimpleGraph (branchRoot hG' c'_v K) F r then (1 : ℕ) else 0)
      (Finset.mem_univ JB)
    have hsum2 := Finset.add_sum_erase (Finset.univ.erase JB)
      (fun K : (G'.induce {c'_v}ᶜ).ConnectedComponent =>
        if RootedIso K.toSimpleGraph (branchRoot hG' c'_v K) F r then (1 : ℕ) else 0)
      (Finset.mem_erase.mpr ⟨hJBne.symm, Finset.mem_univ _⟩)
    have hzero : ∑ K ∈ (Finset.univ.erase JB).erase (sideComp G' hadj'.symm),
        (if RootedIso K.toSimpleGraph (branchRoot hG' c'_v K) F r then (1 : ℕ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro K hK
      exfalso
      rcases hJall K with h1 | h1
      · exact (Finset.mem_erase.mp hK).1 h1
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hK).2).1 h1
    have hiffB : RootedIso JB.toSimpleGraph (branchRoot hG' c'_v JB) F r ↔ RootedIso B₁ b₁ F r :=
      ⟨fun h => hJB_iso.symm.trans h, fun h => hJB_iso.trans h⟩
    have hiffA : RootedIso (sideComp G' hadj'.symm).toSimpleGraph
        (branchRoot hG' c'_v (sideComp G' hadj'.symm)) F r ↔ RootedIso Av rAv F r :=
      ⟨fun h => hJA_iso.symm.trans h, fun h => hJA_iso.trans h⟩
    rw [← hsum1, ← hsum2, hzero, Nat.add_zero]
    simp [hiffB, hiffA]
  · intro h
    have hstB := stemLen_congr JB.connected_toSimpleGraph hJB_iso
    have hstA := stemLen_congr (sideComp G' hadj'.symm).connected_toSimpleGraph hJA_iso
    constructor
    · rintro ⟨x, hx, K, _, hst⟩
      have hxc : x = c'_v := zz0l hG' hstrict (fun J => (hx J).le)
      subst hxc
      rcases hJall K with rfl | rfl
      · exact Or.inr (hstA.symm.trans hst)
      · exact Or.inl (hstB.symm.trans hst)
    · rintro (hB | hA)
      · exact ⟨c'_v, hstrict, JB, hJB_card, hstB.trans hB⟩
      · exact ⟨c'_v, hstrict, sideComp G' hadj'.symm, hJA_card, hstA.trans hA⟩
  · intro U h F r
    have hstB := stemLen_congr JB.connected_toSimpleGraph hJB_iso
    have hstA := stemLen_congr (sideComp G' hadj'.symm).connected_toSimpleGraph hJA_iso
    constructor
    · rintro ⟨x, hx, K, _, hst, hiso⟩
      have hxc : x = c'_v := zz0l hG' hstrict (fun J => (hx J).le)
      subst hxc
      rcases hJall K with rfl | rfl
      · exact Or.inr ⟨hstA.symm.trans hst, hJA_iso.symm.trans hiso⟩
      · exact Or.inl ⟨hstB.symm.trans hst, hJB_iso.symm.trans hiso⟩
    · rintro (⟨hB, hiso⟩ | ⟨hA, hiso⟩)
      · exact ⟨c'_v, hstrict, JB, hJB_card, hstB.trans hB, hJB_iso.trans hiso⟩
      · exact ⟨c'_v, hstrict, sideComp G' hadj'.symm, hJA_card, hstA.trans hA, hJA_iso.trans hiso⟩

private theorem bicentroidal_subcase_22 {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree)
    (σ : V ≃ W) (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hdeg : ∀ v : V, G.degree v = H.degree (σ v))
    {c₁ c₂ : V} {d₁ d₂ : W} (hG12 : G.Adj c₁ c₂) (hH12 : H.Adj d₁ d₂)
    {M : ℕ} (h2M : 2 ≤ M)
    (hM1G : Nat.card (sideComp G hG12.symm).supp = M)
    (hM2G : Nat.card (sideComp G hG12).supp = M)
    (hM1H : Nat.card (sideComp H hH12.symm).supp = M)
    (hM2H : Nat.card (sideComp H hH12).supp = M)
    (hd1G : 3 ≤ G.degree c₁) (hd2G : G.degree c₂ = 2)
    (hd1H : 3 ≤ H.degree d₁) (hd2H : H.degree d₂ = 2) :
    Nonempty (G ≃g H) := by
  let A1 := sideComp G hG12.symm
  let B1 := sideComp G hG12
  let A2 := sideComp H hH12.symm
  let B2 := sideComp H hH12
  let rB1 : B1.supp := ⟨⟨c₂, hG12.ne'⟩, rfl⟩
  let rB2 : B2.supp := ⟨⟨d₂, hH12.ne'⟩, rfl⟩
  have hdegB1 : B1.toSimpleGraph.degree rB1 = 1 := by
    rw [show B1.toSimpleGraph.degree rB1 = G.degree c₂ - 1 from zz0b hG hG12]; omega
  have hdegB2 : B2.toSimpleGraph.degree rB2 = 1 := by
    rw [show B2.toSimpleGraph.degree rB2 = H.degree d₂ - 1 from zz0b hH hH12]; omega
  obtain ⟨b1v, hb1_adj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdegB1
  obtain ⟨b2v, hb2_adj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdegB2
  let b1 : ({rB1}ᶜ : Set B1.supp) := ⟨b1v, hb1_adj.ne'⟩
  let b2 : ({rB2}ᶜ : Set B2.supp) := ⟨b2v, hb2_adj.ne'⟩
  let B1' := B1.toSimpleGraph.induce {rB1}ᶜ
  let B2' := B2.toSimpleGraph.induce {rB2}ᶜ
  have hAiso : RootedIso A1.toSimpleGraph ⟨⟨c₁, hG12.ne⟩, rfl⟩
      A2.toSimpleGraph ⟨⟨d₁, hH12.ne⟩, rfl⟩ := by
    obtain ⟨x, hx⟩ := zz08 hG c₁ B1
    have hv : G.degree x.val.val = 1 := hx
    have hvB : x.val.val ∈ branchSet B1 := ⟨x.val, x.prop, rfl⟩
    have hcard_res := zz06 hG hG12.symm hM2G hM1G h2M hd1G hv hvB
    have hhasG : hasStrictResidual (zz00 hG hv) (M - 1)
        A1.toSimpleGraph ⟨⟨c₁, hG12.ne⟩, rfl⟩ :=
      (hcard_res.2 A1.toSimpleGraph ⟨⟨c₁, hG12.ne⟩, rfl⟩).mpr (RootedIso.refl _ _)
    have hw : H.degree (σ x.val.val) = 1 := by rw [← hdeg]; exact hv
    have hhasH : hasStrictResidual (zz00 hH hw) (M - 1)
        A1.toSimpleGraph ⟨⟨c₁, hG12.ne⟩, rfl⟩ :=
      (hasStrictResidual_iso (zz00 hG hv) (zz00 hH hw)
        (cards x.val.val).some (M - 1) _ _).mp hhasG
    by_cases hwB : σ x.val.val ∈ branchSet B2
    · have hcardH := zz06 hH hH12.symm hM2H hM1H h2M hd1H hw hwB
      exact ((hcardH.2 _ _).mp hhasH).symm
    · exfalso
      have hwA : σ x.val.val ∈ branchSet A2 := by rw [zz05 hH hH12]; exact hwB
      have hcntG : strictSizeCount (G.induce {x.val.val}ᶜ) (M - 1) = 1 := hcard_res.1
      have hcntH : strictSizeCount (H.induce {σ x.val.val}ᶜ) (M - 1) = 2 :=
        (zz01 hH hH12 hM1H hM2H h2M hd2H b2 hb2_adj hw hwA).1
      have heq := strictSizeCount_iso (cards x.val.val).some (M - 1)
      omega
  have hB'iso : RootedIso B2' b2 B1' b1 := by
    let IG := {v : V // G.degree v = 1 ∧ v ∈ branchSet A1}
    let IH := {w : W // H.degree w = 1 ∧ w ∈ branchSet A2}
    have hIGne : Nonempty IG := by
      obtain ⟨x, hx⟩ := zz08 hG c₂ A1
      exact ⟨⟨x.val.val, hx, ⟨x.val, x.prop, rfl⟩⟩⟩
    obtain ⟨φ, hφ⟩ := side_leaves_equiv hG hH hG12 hH12 (by omega) hAiso
    have hcntG (v : V) (hv : G.degree v = 1) :
        strictSizeCount (G.induce {v}ᶜ) (M - 1) = 2 ↔ v ∈ branchSet A1 := by
      by_cases hvA : v ∈ branchSet A1
      · have h2 := (zz01 hG hG12 hM1G hM2G h2M hd2G b1 hb1_adj hv hvA).1
        rw [h2]; simp [hvA]
      · have hvB : v ∈ branchSet B1 := by
          have := zz05 hG hG12; by_contra hnb; exact hvA (this.symm ▸ hnb)
        have h1 := (zz06 hG hG12.symm hM2G hM1G h2M hd1G hv hvB).1
        rw [h1]; simp [hvA]
    have hcntH (w : W) (hw : H.degree w = 1) :
        strictSizeCount (H.induce {w}ᶜ) (M - 1) = 2 ↔ w ∈ branchSet A2 := by
      by_cases hwA : w ∈ branchSet A2
      · have h2 := (zz01 hH hH12 hM1H hM2H h2M hd2H b2 hb2_adj hw hwA).1
        rw [h2]; simp [hwA]
      · have hwB : w ∈ branchSet B2 := by
          have := zz05 hH hH12; by_contra hnb; exact hwA (this.symm ▸ hnb)
        have h1 := (zz06 hH hH12.symm hM2H hM1H h2M hd1H hw hwB).1
        rw [h1]; simp [hwA]
    let σA : IG ≃ IH :=
      Equiv.subtypeEquiv σ fun v => by
        constructor
        · rintro ⟨hv, hvA⟩
          have hw : H.degree (σ v) = 1 := by rw [← hdeg]; exact hv
          refine ⟨hw, (hcntH (σ v) hw).mp ?_⟩
          rw [← strictSizeCount_iso (cards v).some (M - 1)]
          exact (hcntG v hv).mpr hvA
        · rintro ⟨hw, hwA⟩
          have hv : G.degree v = 1 := by rw [hdeg]; exact hw
          refine ⟨hv, (hcntG v hv).mp ?_⟩
          rw [strictSizeCount_iso (cards v).some (M - 1)]
          exact (hcntH (σ v) hw).mpr hwA
    have hsum_raw :
        (∑ v : IG, strictBranchCount (zz00 hG v.prop.1) B1' b1) =
        ∑ w : IH, strictBranchCount (zz00 hH w.prop.1) B1' b1 := by
      refine Fintype.sum_equiv σA _ _ fun v => ?_
      have hw : H.degree (σ v.val) = 1 := by rw [← hdeg]; exact v.prop.1
      exact strictBranchCount_iso (zz00 hG v.prop.1) (zz00 hH hw)
        (cards v.val).some B1' b1
    let fG (v : IG) : Prop :=
      ∃ (hvc2 : v.val ≠ c₂) (hv_mem : (⟨v.val, hvc2⟩ : ({c₂}ᶜ : Set V)) ∈ A1.supp) (hvc1 : v.val ≠ c₁),
        RootedIso (A1.toSimpleGraph.induce {⟨⟨v.val, hvc2⟩, hv_mem⟩}ᶜ)
          ⟨⟨⟨c₁, hG12.ne⟩, rfl⟩, fun h => hvc1 (congrArg (fun z : A1.supp => z.val.val) h.symm)⟩ B1' b1
    let fH (w : IH) : Prop :=
      ∃ (hwd2 : w.val ≠ d₂) (hw_mem : (⟨w.val, hwd2⟩ : ({d₂}ᶜ : Set W)) ∈ A2.supp) (hwd1 : w.val ≠ d₁),
        RootedIso (A2.toSimpleGraph.induce {⟨⟨w.val, hwd2⟩, hw_mem⟩}ᶜ)
          ⟨⟨⟨d₁, hH12.ne⟩, rfl⟩, fun h => hwd1 (congrArg (fun z : A2.supp => z.val.val) h.symm)⟩ B1' b1
    have hLHS : (∑ v : IG, strictBranchCount (zz00 hG v.prop.1) B1' b1) =
        ∑ v : IG, ((1 : ℕ) + if fG v then 1 else 0) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcard := (zz01 hG hG12 hM1G hM2G h2M hd2G b1 hb1_adj v.prop.1 v.prop.2).2.1 B1' b1
      rw [hcard, if_pos (RootedIso.refl _ _)]
      congr 1
      apply if_congr _ rfl rfl
      dsimp only [fG, A1]
      constructor
      · intro h
        obtain ⟨z, hz, hvz⟩ := v.prop.2
        have hvc2 : v.val ≠ c₂ := hvz ▸ z.prop
        have hv_mem : (⟨v.val, hvc2⟩ : ({c₂}ᶜ : Set V)) ∈ (sideComp G hG12.symm).supp := by
          have : (⟨v.val, hvc2⟩ : ({c₂}ᶜ : Set V)) = z := Subtype.ext hvz.symm
          rw [this]; exact hz
        have hvc1 : v.val ≠ c₁ := fun heq => by have := v.prop.1; rw [heq] at this; omega
        exact ⟨hvc2, hv_mem, hvc1, h⟩
      · rintro ⟨_, _, _, h⟩; exact h
    have hRHS : (∑ w : IH, strictBranchCount (zz00 hH w.prop.1) B1' b1) =
        ∑ w : IH, ((if RootedIso B2' b2 B1' b1 then (1 : ℕ) else 0) + if fH w then 1 else 0) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcard := (zz01 hH hH12 hM1H hM2H h2M hd2H b2 hb2_adj w.prop.1 w.prop.2).2.1 B1' b1
      rw [hcard]
      congr 1
      apply if_congr _ rfl rfl
      dsimp only [fH, A2]
      constructor
      · intro h
        obtain ⟨z, hz, hwz⟩ := w.prop.2
        have hwd2 : w.val ≠ d₂ := hwz ▸ z.prop
        have hw_mem : (⟨w.val, hwd2⟩ : ({d₂}ᶜ : Set W)) ∈ (sideComp H hH12.symm).supp := by
          have : (⟨w.val, hwd2⟩ : ({d₂}ᶜ : Set W)) = z := Subtype.ext hwz.symm
          rw [this]; exact hz
        have hwd1 : w.val ≠ d₁ := fun heq => by have := w.prop.1; rw [heq] at this; omega
        exact ⟨hwd2, hw_mem, hwd1, h⟩
      · rintro ⟨_, _, _, h⟩; exact h
    rw [hLHS, hRHS] at hsum_raw
    exact zz0y hIGne (RootedIso B2' b2 B1' b1) fG fH φ (fun v => by
      obtain ⟨hvy, hwy', hv_mem, hw_mem, hvx, hwx', hdel⟩ := hφ v
      constructor
      · rintro ⟨_, _, _, hr⟩; exact ⟨hwy', hw_mem, hwx', hdel.symm.trans hr⟩
      · rintro ⟨_, _, _, hr⟩; exact ⟨hvy, hv_mem, hvx, hdel.trans hr⟩) hsum_raw
  have hBiso : RootedIso B1.toSimpleGraph rB1 B2.toSimpleGraph rB2 :=
    zz0j hdegB1 hdegB2 hb1_adj hb2_adj hB'iso.symm
  exact zz0n hG hH hG12 hH12 hAiso hBiso

private theorem zz0q {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree)
    (σ : V ≃ W) (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hdeg : ∀ v : V, G.degree v = H.degree (σ v))
    {c₁ c₂ : V} {d₁ d₂ : W} (hG12 : G.Adj c₁ c₂) (hH12 : H.Adj d₁ d₂)
    {M : ℕ} (h3M : 3 ≤ M)
    (hM1G : Nat.card (sideComp G hG12.symm).supp = M)
    (hM2G : Nat.card (sideComp G hG12).supp = M)
    (hM1H : Nat.card (sideComp H hH12.symm).supp = M)
    (hM2H : Nat.card (sideComp H hH12).supp = M)
    (hd1G : G.degree c₁ = 2) (hd2G : G.degree c₂ = 2)
    (hd1H : H.degree d₁ = 2) (hd2H : H.degree d₂ = 2)
    (u1G : ({(⟨⟨c₁, hG12.ne⟩, rfl⟩ : (sideComp G hG12.symm).supp)}ᶜ : Set (sideComp G hG12.symm).supp))
    (hu1G : (sideComp G hG12.symm).toSimpleGraph.Adj ⟨⟨c₁, hG12.ne⟩, rfl⟩ u1G.val)
    (u2G : ({(⟨⟨c₂, hG12.ne'⟩, rfl⟩ : (sideComp G hG12).supp)}ᶜ : Set (sideComp G hG12).supp))
    (hu2G : (sideComp G hG12).toSimpleGraph.Adj ⟨⟨c₂, hG12.ne'⟩, rfl⟩ u2G.val)
    (u1H : ({(⟨⟨d₁, hH12.ne⟩, rfl⟩ : (sideComp H hH12.symm).supp)}ᶜ : Set (sideComp H hH12.symm).supp))
    (hu1H : (sideComp H hH12.symm).toSimpleGraph.Adj ⟨⟨d₁, hH12.ne⟩, rfl⟩ u1H.val)
    (u2H : ({(⟨⟨d₂, hH12.ne'⟩, rfl⟩ : (sideComp H hH12).supp)}ᶜ : Set (sideComp H hH12).supp))
    (hu2H : (sideComp H hH12).toSimpleGraph.Adj ⟨⟨d₂, hH12.ne'⟩, rfl⟩ u2H.val)
    (hleG : stemLen ((sideComp G hG12.symm).toSimpleGraph.induce {⟨⟨c₁, hG12.ne⟩, rfl⟩}ᶜ) u1G ≤
            stemLen ((sideComp G hG12).toSimpleGraph.induce {⟨⟨c₂, hG12.ne'⟩, rfl⟩}ᶜ) u2G)
    (hltG : stemLen ((sideComp G hG12.symm).toSimpleGraph.induce {⟨⟨c₁, hG12.ne⟩, rfl⟩}ᶜ) u1G < M - 1)
    (hleH : stemLen ((sideComp H hH12.symm).toSimpleGraph.induce {⟨⟨d₁, hH12.ne⟩, rfl⟩}ᶜ) u1H ≤
            stemLen ((sideComp H hH12).toSimpleGraph.induce {⟨⟨d₂, hH12.ne'⟩, rfl⟩}ᶜ) u2H)
    (hltH : stemLen ((sideComp H hH12.symm).toSimpleGraph.induce {⟨⟨d₁, hH12.ne⟩, rfl⟩}ᶜ) u1H < M - 1) :
    Nonempty (G ≃g H) := by
  have h2M : 2 ≤ M := by omega
  let A1 := sideComp G hG12.symm
  let B1 := sideComp G hG12
  let A2 := sideComp H hH12.symm
  let B2 := sideComp H hH12
  let r1G : A1.supp := ⟨⟨c₁, hG12.ne⟩, rfl⟩
  let r2G : B1.supp := ⟨⟨c₂, hG12.ne'⟩, rfl⟩
  let r1H : A2.supp := ⟨⟨d₁, hH12.ne⟩, rfl⟩
  let r2H : B2.supp := ⟨⟨d₂, hH12.ne'⟩, rfl⟩
  have hdegA1 : A1.toSimpleGraph.degree r1G = 1 := by
    rw [show A1.toSimpleGraph.degree r1G = G.degree c₁ - 1 from zz0b hG hG12.symm]; omega
  have hdegB1 : B1.toSimpleGraph.degree r2G = 1 := by
    rw [show B1.toSimpleGraph.degree r2G = G.degree c₂ - 1 from zz0b hG hG12]; omega
  have hdegA2 : A2.toSimpleGraph.degree r1H = 1 := by
    rw [show A2.toSimpleGraph.degree r1H = H.degree d₁ - 1 from zz0b hH hH12.symm]; omega
  have hdegB2 : B2.toSimpleGraph.degree r2H = 1 := by
    rw [show B2.toSimpleGraph.degree r2H = H.degree d₂ - 1 from zz0b hH hH12]; omega
  let A1' := A1.toSimpleGraph.induce {r1G}ᶜ
  let B1' := B1.toSimpleGraph.induce {r2G}ᶜ
  let A2' := A2.toSimpleGraph.induce {r1H}ᶜ
  let B2' := B2.toSimpleGraph.induce {r2H}ᶜ
  let h0G := stemLen A1' u1G
  let h0H := stemLen A2' u1H
  have hgt_del (v : V) (hv : G.degree v = 1) (hvA : v ∈ branchSet A1) :
      ∃ (hvc2 : v ≠ c₂) (hv_mem : (⟨v, hvc2⟩ : ({c₂}ᶜ : Set V)) ∈ (sideComp G hG12.symm).supp) (hvc1 : v ≠ c₁),
        h0G < stemLen ((sideComp G hG12.symm).toSimpleGraph.induce {⟨⟨v, hvc2⟩, hv_mem⟩}ᶜ)
          ⟨⟨⟨c₁, hG12.ne⟩, rfl⟩, fun h => hvc1 (congrArg (fun z : (sideComp G hG12.symm).supp => z.val.val) h.symm)⟩ := by
    obtain ⟨z, hz, hvz⟩ := hvA
    have hvc2 : v ≠ c₂ := hvz ▸ z.prop
    have hv_mem : (⟨v, hvc2⟩ : ({c₂}ᶜ : Set V)) ∈ A1.supp := by
      have : (⟨v, hvc2⟩ : ({c₂}ᶜ : Set V)) = z := Subtype.ext hvz.symm
      rwa [this]
    have hvc1 : v ≠ c₁ := fun heq => by rw [heq] at hv; omega
    refine ⟨hvc2, hv_mem, hvc1, ?_⟩
    have hcardA1 : 3 ≤ Nat.card A1.supp := h3M.trans_eq hM1G.symm
    have hvne : (⟨⟨v, hvc2⟩, hv_mem⟩ : A1.supp) ≠ r1G := fun h =>
      hvc1 (congrArg (fun z : A1.supp => z.val.val) h)
    have hvdegA : Nat.card (A1.toSimpleGraph.neighborSet ⟨⟨v, hvc2⟩, hv_mem⟩) = 1 := by
      rw [zz02]
      have hbr := zz0a hG c₂ A1 ⟨⟨v, hvc2⟩, hv_mem⟩
      rw [zz03 hG hG12.symm, if_neg hvne, Nat.sub_zero] at hbr
      exact hbr.trans hv
    have hrdegA : Nat.card (A1.toSimpleGraph.neighborSet r1G) = 1 := by
      rw [zz02]; exact hdegA1
    have hst := (zz0e (U := A1.supp) (zz09 hG c₂ A1)
      hcardA1 hrdegA hvdegA hvne hu1G).1
    have hcard_c : Nat.card ({r1G}ᶜ : Set A1.supp) = M - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({r1G} : Set A1.supp),
        ← Nat.card_eq_fintype_card, hM1G]
    exact hst (by rw [hcard_c]; exact hltG)
  have hgt_delB (v : V) (hv : G.degree v = 1) (hvB : v ∈ branchSet B1) :
      ∃ (hvc1 : v ≠ c₁) (hv_mem : (⟨v, hvc1⟩ : ({c₁}ᶜ : Set V)) ∈ (sideComp G hG12).supp) (hvc2 : v ≠ c₂),
        h0G < stemLen ((sideComp G hG12).toSimpleGraph.induce {⟨⟨v, hvc1⟩, hv_mem⟩}ᶜ)
          ⟨⟨⟨c₂, hG12.ne'⟩, rfl⟩, fun h => hvc2 (congrArg (fun z : (sideComp G hG12).supp => z.val.val) h.symm)⟩ := by
    obtain ⟨z, hz, hvz⟩ := hvB
    have hvc1 : v ≠ c₁ := hvz ▸ z.prop
    have hv_mem : (⟨v, hvc1⟩ : ({c₁}ᶜ : Set V)) ∈ B1.supp := by
      have : (⟨v, hvc1⟩ : ({c₁}ᶜ : Set V)) = z := Subtype.ext hvz.symm
      rwa [this]
    have hvc2 : v ≠ c₂ := fun heq => by rw [heq] at hv; omega
    refine ⟨hvc1, hv_mem, hvc2, ?_⟩
    have hcardB1 : 3 ≤ Nat.card B1.supp := h3M.trans_eq hM2G.symm
    have hvne : (⟨⟨v, hvc1⟩, hv_mem⟩ : B1.supp) ≠ r2G := fun h =>
      hvc2 (congrArg (fun z : B1.supp => z.val.val) h)
    have hvdegB : Nat.card (B1.toSimpleGraph.neighborSet ⟨⟨v, hvc1⟩, hv_mem⟩) = 1 := by
      rw [zz02]
      have hbr := zz0a hG c₁ B1 ⟨⟨v, hvc1⟩, hv_mem⟩
      rw [zz03 hG hG12, if_neg hvne, Nat.sub_zero] at hbr
      exact hbr.trans hv
    have hrdegB : Nat.card (B1.toSimpleGraph.neighborSet r2G) = 1 := by
      rw [zz02]; exact hdegB1
    have hst := zz0e (U := B1.supp) (zz09 hG c₁ B1)
      hcardB1 hrdegB hvdegB hvne hu2G
    have hcard_c : Nat.card ({r2G}ᶜ : Set B1.supp) = M - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({r2G} : Set B1.supp),
        ← Nat.card_eq_fintype_card, hM2G]
    have hconnB1' : B1'.Connected :=
      (zz09 hG c₁ B1).connected.induce_compl_singleton_of_degree_eq_one hdegB1
    by_cases hBl : stemLen B1' u2G < M - 1
    · exact hleG.trans_lt (hst.1 (by rw [hcard_c]; exact hBl))
    · have hBeq : stemLen B1' u2G = Nat.card ({r2G}ᶜ : Set B1.supp) := by
        have := zz0s hconnB1' u2G; omega
      have hst2 : stemLen (B1.toSimpleGraph.induce {⟨⟨v, hvc1⟩, hv_mem⟩}ᶜ)
          ⟨r2G, fun h => hvc2 (congrArg (fun z : B1.supp => z.val.val) h.symm)⟩ =
          Nat.card ({r2G}ᶜ : Set B1.supp) := hst.2 hBeq
      rw [hst2, hcard_c]
      exact hltG
  have hgt_delH (w : W) (hw : H.degree w = 1) (hwA : w ∈ branchSet A2) :
      ∃ (hwd2 : w ≠ d₂) (hw_mem : (⟨w, hwd2⟩ : ({d₂}ᶜ : Set W)) ∈ (sideComp H hH12.symm).supp) (hwd1 : w ≠ d₁),
        h0H < stemLen ((sideComp H hH12.symm).toSimpleGraph.induce {⟨⟨w, hwd2⟩, hw_mem⟩}ᶜ)
          ⟨⟨⟨d₁, hH12.ne⟩, rfl⟩, fun h => hwd1 (congrArg (fun z : (sideComp H hH12.symm).supp => z.val.val) h.symm)⟩ := by
    obtain ⟨z, hz, hwz⟩ := hwA
    have hwd2 : w ≠ d₂ := hwz ▸ z.prop
    have hw_mem : (⟨w, hwd2⟩ : ({d₂}ᶜ : Set W)) ∈ A2.supp := by
      have : (⟨w, hwd2⟩ : ({d₂}ᶜ : Set W)) = z := Subtype.ext hwz.symm
      rwa [this]
    have hwd1 : w ≠ d₁ := fun heq => by rw [heq] at hw; omega
    refine ⟨hwd2, hw_mem, hwd1, ?_⟩
    have hcardA2 : 3 ≤ Nat.card A2.supp := h3M.trans_eq hM1H.symm
    have hwne : (⟨⟨w, hwd2⟩, hw_mem⟩ : A2.supp) ≠ r1H := fun h =>
      hwd1 (congrArg (fun z : A2.supp => z.val.val) h)
    have hwdegA : Nat.card (A2.toSimpleGraph.neighborSet ⟨⟨w, hwd2⟩, hw_mem⟩) = 1 := by
      rw [zz02]
      have hbr := zz0a hH d₂ A2 ⟨⟨w, hwd2⟩, hw_mem⟩
      rw [zz03 hH hH12.symm, if_neg hwne, Nat.sub_zero] at hbr
      exact hbr.trans hw
    have hrdegA : Nat.card (A2.toSimpleGraph.neighborSet r1H) = 1 := by
      rw [zz02]; exact hdegA2
    have hst := (zz0e (U := A2.supp) (zz09 hH d₂ A2)
      hcardA2 hrdegA hwdegA hwne hu1H).1
    have hcard_c : Nat.card ({r1H}ᶜ : Set A2.supp) = M - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({r1H} : Set A2.supp),
        ← Nat.card_eq_fintype_card, hM1H]
    exact hst (by rw [hcard_c]; exact hltH)
  have hgt_delBH (w : W) (hw : H.degree w = 1) (hwB : w ∈ branchSet B2) :
      ∃ (hwd1 : w ≠ d₁) (hw_mem : (⟨w, hwd1⟩ : ({d₁}ᶜ : Set W)) ∈ (sideComp H hH12).supp) (hwd2 : w ≠ d₂),
        h0H < stemLen ((sideComp H hH12).toSimpleGraph.induce {⟨⟨w, hwd1⟩, hw_mem⟩}ᶜ)
          ⟨⟨⟨d₂, hH12.ne'⟩, rfl⟩, fun h => hwd2 (congrArg (fun z : (sideComp H hH12).supp => z.val.val) h.symm)⟩ := by
    obtain ⟨z, hz, hwz⟩ := hwB
    have hwd1 : w ≠ d₁ := hwz ▸ z.prop
    have hw_mem : (⟨w, hwd1⟩ : ({d₁}ᶜ : Set W)) ∈ B2.supp := by
      have : (⟨w, hwd1⟩ : ({d₁}ᶜ : Set W)) = z := Subtype.ext hwz.symm
      rwa [this]
    have hwd2 : w ≠ d₂ := fun heq => by rw [heq] at hw; omega
    refine ⟨hwd1, hw_mem, hwd2, ?_⟩
    have hcardB2 : 3 ≤ Nat.card B2.supp := h3M.trans_eq hM2H.symm
    have hwne : (⟨⟨w, hwd1⟩, hw_mem⟩ : B2.supp) ≠ r2H := fun h =>
      hwd2 (congrArg (fun z : B2.supp => z.val.val) h)
    have hwdegB : Nat.card (B2.toSimpleGraph.neighborSet ⟨⟨w, hwd1⟩, hw_mem⟩) = 1 := by
      rw [zz02]
      have hbr := zz0a hH d₁ B2 ⟨⟨w, hwd1⟩, hw_mem⟩
      rw [zz03 hH hH12, if_neg hwne, Nat.sub_zero] at hbr
      exact hbr.trans hw
    have hrdegB : Nat.card (B2.toSimpleGraph.neighborSet r2H) = 1 := by
      rw [zz02]; exact hdegB2
    have hst := zz0e (U := B2.supp) (zz09 hH d₁ B2)
      hcardB2 hrdegB hwdegB hwne hu2H
    have hcard_c : Nat.card ({r2H}ᶜ : Set B2.supp) = M - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({r2H} : Set B2.supp),
        ← Nat.card_eq_fintype_card, hM2H]
    have hconnB2' : B2'.Connected :=
      (zz09 hH d₁ B2).connected.induce_compl_singleton_of_degree_eq_one hdegB2
    by_cases hBl : stemLen B2' u2H < M - 1
    · exact hleH.trans_lt (hst.1 (by rw [hcard_c]; exact hBl))
    · have hBeq : stemLen B2' u2H = Nat.card ({r2H}ᶜ : Set B2.supp) := by
        have := zz0s hconnB2' u2H; omega
      have hst2 : stemLen (B2.toSimpleGraph.induce {⟨⟨w, hwd1⟩, hw_mem⟩}ᶜ)
          ⟨r2H, fun h => hwd2 (congrArg (fun z : B2.supp => z.val.val) h.symm)⟩ =
          Nat.card ({r2H}ᶜ : Set B2.supp) := hst.2 hBeq
      rw [hst2, hcard_c]
      exact hltH
  have hminG (v : V) (hv : G.degree v = 1) (h : ℕ)
      (hhas : hasStrictBranchStem (zz00 hG hv) (M - 1) h) : h0G ≤ h := by
    by_cases hvA : v ∈ branchSet A1
    · rcases ((zz01 hG hG12 hM1G hM2G h2M hd2G u2G hu2G hv hvA).2.2.1 h).mp hhas with
        hB | hA
      · exact hleG.trans hB.le
      · obtain ⟨_, _, _, hlt⟩ := hgt_del v hv hvA; rw [hA] at hlt; exact hlt.le
    · have hvB : v ∈ branchSet B1 := by
        have := zz05 hG hG12; by_contra hnb; exact hvA (this.symm ▸ hnb)
      rcases ((zz01 hG hG12.symm hM2G hM1G h2M hd1G u1G hu1G hv hvB).2.2.1 h).mp hhas with
        hA | hB
      · exact hA.le
      · obtain ⟨_, _, _, hlt⟩ := hgt_delB v hv hvB; rw [hB] at hlt; exact hlt.le
  have hminH (w : W) (hw : H.degree w = 1) (h : ℕ)
      (hhas : hasStrictBranchStem (zz00 hH hw) (M - 1) h) : h0H ≤ h := by
    by_cases hwA : w ∈ branchSet A2
    · rcases ((zz01 hH hH12 hM1H hM2H h2M hd2H u2H hu2H hw hwA).2.2.1 h).mp hhas with
        hB | hA
      · exact hleH.trans hB.le
      · obtain ⟨_, _, _, hlt⟩ := hgt_delH w hw hwA; rw [hA] at hlt; exact hlt.le
    · have hwB : w ∈ branchSet B2 := by
        have := zz05 hH hH12; by_contra hnb; exact hwA (this.symm ▸ hnb)
      rcases ((zz01 hH hH12.symm hM2H hM1H h2M hd1H u1H hu1H hw hwB).2.2.1 h).mp hhas with
        hA | hB
      · exact hA.le
      · obtain ⟨_, _, _, hlt⟩ := hgt_delBH w hw hwB; rw [hB] at hlt; exact hlt.le
  have hh0_eq : h0G = h0H := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := zz08 hH d₁ B2
      have hhasH : hasStrictBranchStem (zz00 hH hx) (M - 1) h0H :=
        ((zz01 hH hH12.symm hM2H hM1H h2M hd1H u1H hu1H hx
          ⟨x.val, x.prop, rfl⟩).2.2.1 h0H).mpr (Or.inl rfl)
      let v : V := σ.symm x.val.val
      have hv_eq : σ v = x.val.val := σ.apply_symm_apply x.val.val
      have hv : G.degree v = 1 := by rw [hdeg, hv_eq]; exact hx
      have ecard : G.induce {v}ᶜ ≃g H.induce {x.val.val}ᶜ := by
        rw [← hv_eq]; exact (cards v).some
      have hhasG : hasStrictBranchStem (zz00 hG hv) (M - 1) h0H :=
        (zz0r (zz00 hG hv) (zz00 hH hx)
          ecard (M - 1) h0H).mpr hhasH
      exact hminG v hv h0H hhasG
    · obtain ⟨x, hx⟩ := zz08 hG c₁ B1
      have hhasG : hasStrictBranchStem (zz00 hG hx) (M - 1) h0G :=
        ((zz01 hG hG12.symm hM2G hM1G h2M hd1G u1G hu1G hx
          ⟨x.val, x.prop, rfl⟩).2.2.1 h0G).mpr (Or.inl rfl)
      have hw : H.degree (σ x.val.val) = 1 := by rw [← hdeg]; exact hx
      have hhasH : hasStrictBranchStem (zz00 hH hw) (M - 1) h0G :=
        (zz0r (zz00 hG hx) (zz00 hH hw)
          (cards x.val.val).some (M - 1) h0G).mp hhasG
      exact hminH (σ x.val.val) hw h0G hhasH
  have hall_min_iff :
      (∀ (v : V) (hv : G.degree v = 1), hasStrictBranchStem (zz00 hG hv) (M - 1) h0G) ↔
      (∀ (w : W) (hw : H.degree w = 1), hasStrictBranchStem (zz00 hH hw) (M - 1) h0H) := by
    rw [← hh0_eq]
    constructor
    · intro hall w hw
      obtain ⟨v, rfl⟩ := σ.surjective w
      have hv : G.degree v = 1 := by rw [hdeg]; exact hw
      exact (zz0r (zz00 hG hv) (zz00 hH hw)
        (cards v).some (M - 1) h0G).mp (hall v hv)
    · intro hall v hv
      have hw : H.degree (σ v) = 1 := by rw [← hdeg]; exact hv
      exact (zz0r (zz00 hG hv) (zz00 hH hw)
        (cards v).some (M - 1) h0G).mpr (hall (σ v) hw)
  have hG_all_iff :
      (∀ (v : V) (hv : G.degree v = 1), hasStrictBranchStem (zz00 hG hv) (M - 1) h0G) ↔
      stemLen B1' u2G = h0G := by
    constructor
    · intro hall
      obtain ⟨x, hx⟩ := zz08 hG c₂ A1
      rcases ((zz01 hG hG12 hM1G hM2G h2M hd2G u2G hu2G hx
        ⟨x.val, x.prop, rfl⟩).2.2.1 h0G).mp (hall x.val.val hx) with hB | hA
      · exact hB
      · obtain ⟨_, _, _, hlt⟩ := hgt_del x.val.val hx ⟨x.val, x.prop, rfl⟩; rw [hA] at hlt; omega
    · intro hBeq v hv
      by_cases hvA : v ∈ branchSet A1
      · exact ((zz01 hG hG12 hM1G hM2G h2M hd2G u2G hu2G hv hvA).2.2.1 h0G).mpr
          (Or.inl hBeq)
      · have hvB : v ∈ branchSet B1 := by
          have := zz05 hG hG12; by_contra hnb; exact hvA (this.symm ▸ hnb)
        exact ((zz01 hG hG12.symm hM2G hM1G h2M hd1G u1G hu1G hv hvB).2.2.1 h0G).mpr
          (Or.inl rfl)
  have hH_all_iff :
      (∀ (w : W) (hw : H.degree w = 1), hasStrictBranchStem (zz00 hH hw) (M - 1) h0H) ↔
      stemLen B2' u2H = h0H := by
    constructor
    · intro hall
      obtain ⟨x, hx⟩ := zz08 hH d₂ A2
      rcases ((zz01 hH hH12 hM1H hM2H h2M hd2H u2H hu2H hx
        ⟨x.val, x.prop, rfl⟩).2.2.1 h0H).mp (hall x.val.val hx) with hB | hA
      · exact hB
      · obtain ⟨_, _, _, hlt⟩ := hgt_delH x.val.val hx ⟨x.val, x.prop, rfl⟩; rw [hA] at hlt; omega
    · intro hBeq w hw
      by_cases hwA : w ∈ branchSet A2
      · exact ((zz01 hH hH12 hM1H hM2H h2M hd2H u2H hu2H hw hwA).2.2.1 h0H).mpr
          (Or.inl hBeq)
      · have hwB : w ∈ branchSet B2 := by
          have := zz05 hH hH12; by_contra hnb; exact hwA (this.symm ▸ hnb)
        exact ((zz01 hH hH12.symm hM2H hM1H h2M hd1H u1H hu1H hw hwB).2.2.1 h0H).mpr
          (Or.inl rfl)
  have hminIso_iff {U : Type} (F : SimpleGraph U) (r : U) :
      (∃ (v : V) (hv : G.degree v = 1),
        hasStrictBranchStemIso (zz00 hG hv) (M - 1) h0G F r) ↔
      (∃ (w : W) (hw : H.degree w = 1),
        hasStrictBranchStemIso (zz00 hH hw) (M - 1) h0H F r) := by
    rw [← hh0_eq]
    constructor
    · rintro ⟨v, hv, hhas⟩
      have hw : H.degree (σ v) = 1 := by rw [← hdeg]; exact hv
      exact ⟨σ v, hw, (hasStrictBranchStemIso_iso (zz00 hG hv) (zz00 hH hw)
        (cards v).some (M - 1) h0G F r).mp hhas⟩
    · rintro ⟨w, hw, hhas⟩
      obtain ⟨v, rfl⟩ := σ.surjective w
      have hv : G.degree v = 1 := by rw [hdeg]; exact hw
      exact ⟨v, hv, (hasStrictBranchStemIso_iso (zz00 hG hv) (zz00 hH hw)
        (cards v).some (M - 1) h0G F r).mpr hhas⟩
  by_cases heqB : stemLen B1' u2G = h0G
  · have heqB' : stemLen B2' u2H = h0H := hH_all_iff.mp (hall_min_iff.mp (hG_all_iff.mpr heqB))
    have hG_pair {U : Type} (F : SimpleGraph U) (r : U) :
        (∃ (v : V) (hv : G.degree v = 1),
          hasStrictBranchStemIso (zz00 hG hv) (M - 1) h0G F r) ↔
        RootedIso A1' u1G F r ∨ RootedIso B1' u2G F r := by
      constructor
      · rintro ⟨v, hv, hhas⟩
        by_cases hvA : v ∈ branchSet A1
        · rcases ((zz01 hG hG12 hM1G hM2G h2M hd2G u2G hu2G hv hvA).2.2.2 h0G F r).mp hhas with
            ⟨_, hB⟩ | ⟨hA, _⟩
          · exact Or.inr hB
          · obtain ⟨_, _, _, hlt⟩ := hgt_del v hv hvA; rw [hA] at hlt; omega
        · have hvB : v ∈ branchSet B1 := by
            have := zz05 hG hG12; by_contra hnb; exact hvA (this.symm ▸ hnb)
          rcases ((zz01 hG hG12.symm hM2G hM1G h2M hd1G u1G hu1G hv hvB).2.2.2 h0G F r).mp hhas with
            ⟨_, hA⟩ | ⟨hB, _⟩
          · exact Or.inl hA
          · obtain ⟨_, _, _, hlt⟩ := hgt_delB v hv hvB; rw [hB] at hlt; omega
      · rintro (hA | hB)
        · obtain ⟨x, hx⟩ := zz08 hG c₁ B1
          exact ⟨x.val.val, hx, ((zz01 hG hG12.symm hM2G hM1G h2M hd1G u1G hu1G hx
            ⟨x.val, x.prop, rfl⟩).2.2.2 h0G F r).mpr (Or.inl ⟨rfl, hA⟩)⟩
        · obtain ⟨x, hx⟩ := zz08 hG c₂ A1
          exact ⟨x.val.val, hx, ((zz01 hG hG12 hM1G hM2G h2M hd2G u2G hu2G hx
            ⟨x.val, x.prop, rfl⟩).2.2.2 h0G F r).mpr (Or.inl ⟨heqB, hB⟩)⟩
    have hH_pair {U : Type} (F : SimpleGraph U) (r : U) :
        (∃ (w : W) (hw : H.degree w = 1),
          hasStrictBranchStemIso (zz00 hH hw) (M - 1) h0H F r) ↔
        RootedIso A2' u1H F r ∨ RootedIso B2' u2H F r := by
      constructor
      · rintro ⟨w, hw, hhas⟩
        by_cases hwA : w ∈ branchSet A2
        · rcases ((zz01 hH hH12 hM1H hM2H h2M hd2H u2H hu2H hw hwA).2.2.2 h0H F r).mp hhas with
            ⟨_, hB⟩ | ⟨hA, _⟩
          · exact Or.inr hB
          · obtain ⟨_, _, _, hlt⟩ := hgt_delH w hw hwA; rw [hA] at hlt; omega
        · have hwB : w ∈ branchSet B2 := by
            have := zz05 hH hH12; by_contra hnb; exact hwA (this.symm ▸ hnb)
          rcases ((zz01 hH hH12.symm hM2H hM1H h2M hd1H u1H hu1H hw hwB).2.2.2 h0H F r).mp hhas with
            ⟨_, hA⟩ | ⟨hB, _⟩
          · exact Or.inl hA
          · obtain ⟨_, _, _, hlt⟩ := hgt_delBH w hw hwB; rw [hB] at hlt; omega
      · rintro (hA | hB)
        · obtain ⟨x, hx⟩ := zz08 hH d₁ B2
          exact ⟨x.val.val, hx, ((zz01 hH hH12.symm hM2H hM1H h2M hd1H u1H hu1H hx
            ⟨x.val, x.prop, rfl⟩).2.2.2 h0H F r).mpr (Or.inl ⟨rfl, hA⟩)⟩
        · obtain ⟨x, hx⟩ := zz08 hH d₂ A2
          exact ⟨x.val.val, hx, ((zz01 hH hH12 hM1H hM2H h2M hd2H u2H hu2H hx
            ⟨x.val, x.prop, rfl⟩).2.2.2 h0H F r).mpr (Or.inl ⟨heqB', hB⟩)⟩
    have hpair {U : Type} (F : SimpleGraph U) (r : U) :
        (RootedIso A1' u1G F r ∨ RootedIso B1' u2G F r) ↔
        (RootedIso A2' u1H F r ∨ RootedIso B2' u2H F r) := by
      rw [← hG_pair, ← hH_pair]; exact hminIso_iff F r
    have hmatch : (RootedIso A1' u1G A2' u1H ∧ RootedIso B1' u2G B2' u2H) ∨
        (RootedIso A1' u1G B2' u2H ∧ RootedIso B1' u2G A2' u1H) := by
      rcases (hpair A1' u1G).mp (Or.inl (RootedIso.refl _ _)) with hAA | hAB
      · left
        refine ⟨hAA.symm, ?_⟩
        by_cases hBA : RootedIso B1' u2G A1' u1G
        · rcases (hpair B2' u2H).mpr (Or.inr (RootedIso.refl _ _)) with h1 | h2
          · exact hBA.trans h1
          · exact h2
        · rcases (hpair B1' u2G).mp (Or.inr (RootedIso.refl _ _)) with h1 | h2
          · exact (hBA (h1.symm.trans hAA)).elim
          · exact h2.symm
      · right
        refine ⟨hAB.symm, ?_⟩
        by_cases hBA : RootedIso B1' u2G A1' u1G
        · rcases (hpair A2' u1H).mpr (Or.inl (RootedIso.refl _ _)) with h1 | h2
          · exact hBA.trans h1
          · exact h2
        · rcases (hpair B1' u2G).mp (Or.inr (RootedIso.refl _ _)) with h1 | h2
          · exact h1.symm
          · exact (hBA (h2.symm.trans hAB)).elim
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact zz0n hG hH hG12 hH12
        (zz0j hdegA1 hdegA2 hu1G hu1H h1)
        (zz0j hdegB1 hdegB2 hu2G hu2H h2)
    · exact zz0n hG hH hG12 hH12.symm
        (zz0j hdegA1 hdegB2 hu1G hu2H h1)
        (zz0j hdegB1 hdegA2 hu2G hu1H h2)
  · have hneB' : stemLen B2' u2H ≠ h0H := fun h =>
      heqB (hG_all_iff.mp (hall_min_iff.mpr (hH_all_iff.mpr h)))
    have hA1'iso : RootedIso A1' u1G A2' u1H := by
      obtain ⟨x, hx⟩ := zz08 hG c₁ B1
      have hhasG : ∃ (v : V) (hv : G.degree v = 1),
          hasStrictBranchStemIso (zz00 hG hv) (M - 1) h0G A1' u1G :=
        ⟨x.val.val, hx, ((zz01 hG hG12.symm hM2G hM1G h2M hd1G u1G hu1G hx
          ⟨x.val, x.prop, rfl⟩).2.2.2 h0G A1' u1G).mpr (Or.inl ⟨rfl, RootedIso.refl _ _⟩)⟩
      obtain ⟨w, hw, hhasH⟩ := (hminIso_iff A1' u1G).mp hhasG
      by_cases hwA : w ∈ branchSet A2
      · exfalso
        rcases ((zz01 hH hH12 hM1H hM2H h2M hd2H u2H hu2H hw hwA).2.2.2 h0H A1' u1G).mp hhasH with
          ⟨hB, _⟩ | ⟨hA, _⟩
        · exact hneB' hB
        · obtain ⟨_, _, _, hlt⟩ := hgt_delH w hw hwA; rw [hA] at hlt; omega
      · have hwB : w ∈ branchSet B2 := by
          have := zz05 hH hH12; by_contra hnb; exact hwA (this.symm ▸ hnb)
        rcases ((zz01 hH hH12.symm hM2H hM1H h2M hd1H u1H hu1H hw hwB).2.2.2 h0H A1' u1G).mp hhasH with
          ⟨_, hA⟩ | ⟨hB, _⟩
        · exact hA.symm
        · obtain ⟨_, _, _, hlt⟩ := hgt_delBH w hw hwB; rw [hB] at hlt; omega
    have hAiso : RootedIso A1.toSimpleGraph r1G A2.toSimpleGraph r1H :=
      zz0j hdegA1 hdegA2 hu1G hu1H hA1'iso
    let IG := {v : V // G.degree v = 1 ∧ v ∈ branchSet A1}
    let IH := {w : W // H.degree w = 1 ∧ w ∈ branchSet A2}
    have hIGne : Nonempty IG := by
      obtain ⟨x, hx⟩ := zz08 hG c₂ A1
      exact ⟨⟨x.val.val, hx, ⟨x.val, x.prop, rfl⟩⟩⟩
    obtain ⟨φ, hφ⟩ := side_leaves_equiv hG hH hG12 hH12 (by omega) hAiso
    have hnotminG (v : V) (hv : G.degree v = 1) :
        ¬ hasStrictBranchStem (zz00 hG hv) (M - 1) h0G ↔ v ∈ branchSet A1 := by
      by_cases hvA : v ∈ branchSet A1
      · constructor
        · intro _; exact hvA
        · intro _ hhas
          rcases ((zz01 hG hG12 hM1G hM2G h2M hd2G u2G hu2G hv hvA).2.2.1 h0G).mp hhas with
            hB | hA
          · exact heqB hB
          · obtain ⟨_, _, _, hlt⟩ := hgt_del v hv hvA; rw [hA] at hlt; omega
      · have hvB : v ∈ branchSet B1 := by
          have := zz05 hG hG12; by_contra hnb; exact hvA (this.symm ▸ hnb)
        have hhas : hasStrictBranchStem (zz00 hG hv) (M - 1) h0G :=
          ((zz01 hG hG12.symm hM2G hM1G h2M hd1G u1G hu1G hv hvB).2.2.1 h0G).mpr (Or.inl rfl)
        simp [hvA, hhas]
    have hnotminH (w : W) (hw : H.degree w = 1) :
        ¬ hasStrictBranchStem (zz00 hH hw) (M - 1) h0H ↔ w ∈ branchSet A2 := by
      by_cases hwA : w ∈ branchSet A2
      · constructor
        · intro _; exact hwA
        · intro _ hhas
          rcases ((zz01 hH hH12 hM1H hM2H h2M hd2H u2H hu2H hw hwA).2.2.1 h0H).mp hhas with
            hB | hA
          · exact hneB' hB
          · obtain ⟨_, _, _, hlt⟩ := hgt_delH w hw hwA; rw [hA] at hlt; omega
      · have hwB : w ∈ branchSet B2 := by
          have := zz05 hH hH12; by_contra hnb; exact hwA (this.symm ▸ hnb)
        have hhas : hasStrictBranchStem (zz00 hH hw) (M - 1) h0H :=
          ((zz01 hH hH12.symm hM2H hM1H h2M hd1H u1H hu1H hw hwB).2.2.1 h0H).mpr (Or.inl rfl)
        simp [hwA, hhas]
    let σA : IG ≃ IH :=
      Equiv.subtypeEquiv σ fun v => by
        constructor
        · rintro ⟨hv, hvA⟩
          have hw : H.degree (σ v) = 1 := by rw [← hdeg]; exact hv
          refine ⟨hw, (hnotminH (σ v) hw).mp ?_⟩
          rw [← hh0_eq, ← zz0r (zz00 hG hv) (zz00 hH hw)
            (cards v).some (M - 1) h0G]
          exact (hnotminG v hv).mpr hvA
        · rintro ⟨hw, hwA⟩
          have hv : G.degree v = 1 := by rw [hdeg]; exact hw
          refine ⟨hv, (hnotminG v hv).mp ?_⟩
          rw [zz0r (zz00 hG hv) (zz00 hH hw)
            (cards v).some (M - 1) h0G, hh0_eq]
          exact (hnotminH (σ v) hw).mpr hwA
    have hsum_raw :
        (∑ v : IG, strictBranchCount (zz00 hG v.prop.1) B1' u2G) =
        ∑ w : IH, strictBranchCount (zz00 hH w.prop.1) B1' u2G := by
      refine Fintype.sum_equiv σA _ _ fun v => ?_
      have hw : H.degree (σ v.val) = 1 := by rw [← hdeg]; exact v.prop.1
      exact strictBranchCount_iso (zz00 hG v.prop.1) (zz00 hH hw)
        (cards v.val).some B1' u2G
    let fG (v : IG) : Prop :=
      ∃ (hvc2 : v.val ≠ c₂) (hv_mem : (⟨v.val, hvc2⟩ : ({c₂}ᶜ : Set V)) ∈ A1.supp) (hvc1 : v.val ≠ c₁),
        RootedIso (A1.toSimpleGraph.induce {⟨⟨v.val, hvc2⟩, hv_mem⟩}ᶜ)
          ⟨r1G, fun h => hvc1 (congrArg (fun z : A1.supp => z.val.val) h.symm)⟩ B1' u2G
    let fH (w : IH) : Prop :=
      ∃ (hwd2 : w.val ≠ d₂) (hw_mem : (⟨w.val, hwd2⟩ : ({d₂}ᶜ : Set W)) ∈ A2.supp) (hwd1 : w.val ≠ d₁),
        RootedIso (A2.toSimpleGraph.induce {⟨⟨w.val, hwd2⟩, hw_mem⟩}ᶜ)
          ⟨r1H, fun h => hwd1 (congrArg (fun z : A2.supp => z.val.val) h.symm)⟩ B1' u2G
    have hLHS : (∑ v : IG, strictBranchCount (zz00 hG v.prop.1) B1' u2G) =
        ∑ v : IG, ((1 : ℕ) + if fG v then 1 else 0) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcard := (zz01 hG hG12 hM1G hM2G h2M hd2G u2G hu2G v.prop.1 v.prop.2).2.1 B1' u2G
      rw [hcard, if_pos (RootedIso.refl _ _)]
      congr 1
      apply if_congr _ rfl rfl
      dsimp only [fG, A1, r1G]
      constructor
      · intro h
        obtain ⟨z, hz, hvz⟩ := v.prop.2
        have hvc2 : v.val ≠ c₂ := hvz ▸ z.prop
        have hv_mem : (⟨v.val, hvc2⟩ : ({c₂}ᶜ : Set V)) ∈ (sideComp G hG12.symm).supp := by
          have : (⟨v.val, hvc2⟩ : ({c₂}ᶜ : Set V)) = z := Subtype.ext hvz.symm
          rw [this]; exact hz
        have hvc1 : v.val ≠ c₁ := fun heq => by have := v.prop.1; rw [heq] at this; omega
        exact ⟨hvc2, hv_mem, hvc1, h⟩
      · rintro ⟨_, _, _, h⟩; exact h
    have hRHS : (∑ w : IH, strictBranchCount (zz00 hH w.prop.1) B1' u2G) =
        ∑ w : IH, ((if RootedIso B2' u2H B1' u2G then (1 : ℕ) else 0) + if fH w then 1 else 0) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcard := (zz01 hH hH12 hM1H hM2H h2M hd2H u2H hu2H w.prop.1 w.prop.2).2.1 B1' u2G
      rw [hcard]
      congr 1
      apply if_congr _ rfl rfl
      dsimp only [fH, A2, r1H]
      constructor
      · intro h
        obtain ⟨z, hz, hwz⟩ := w.prop.2
        have hwd2 : w.val ≠ d₂ := hwz ▸ z.prop
        have hw_mem : (⟨w.val, hwd2⟩ : ({d₂}ᶜ : Set W)) ∈ (sideComp H hH12.symm).supp := by
          have : (⟨w.val, hwd2⟩ : ({d₂}ᶜ : Set W)) = z := Subtype.ext hwz.symm
          rw [this]; exact hz
        have hwd1 : w.val ≠ d₁ := fun heq => by have := w.prop.1; rw [heq] at this; omega
        exact ⟨hwd2, hw_mem, hwd1, h⟩
      · rintro ⟨_, _, _, h⟩; exact h
    rw [hLHS, hRHS] at hsum_raw
    have hB'iso : RootedIso B2' u2H B1' u2G :=
      zz0y hIGne (RootedIso B2' u2H B1' u2G) fG fH φ (fun v => by
        obtain ⟨hvy, hwy', hv_mem, hw_mem, hvx, hwx', hdel⟩ := hφ v
        constructor
        · rintro ⟨_, _, _, hr⟩; exact ⟨hwy', hw_mem, hwx', hdel.symm.trans hr⟩
        · rintro ⟨_, _, _, hr⟩; exact ⟨hvy, hv_mem, hvx, hdel.trans hr⟩) hsum_raw
    have hBiso : RootedIso B1.toSimpleGraph r2G B2.toSimpleGraph r2H :=
      zz0j hdegB1 hdegB2 hu2G hu2H hB'iso.symm
    exact zz0n hG hH hG12 hH12 hAiso hBiso

private theorem zz0k {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {c c' : V} (hadj : G.Adj c c')
    (hdegc : G.degree c = 2)
    (u : ({(⟨⟨c, hadj.ne⟩, rfl⟩ : (sideComp G hadj.symm).supp)}ᶜ : Set (sideComp G hadj.symm).supp))
    (hu : (sideComp G hadj.symm).toSimpleGraph.Adj ⟨⟨c, hadj.ne⟩, rfl⟩ u.val)
    (heq : stemLen ((sideComp G hadj.symm).toSimpleGraph.induce {⟨⟨c, hadj.ne⟩, rfl⟩}ᶜ) u =
           Nat.card ({(⟨⟨c, hadj.ne⟩, rfl⟩ : (sideComp G hadj.symm).supp)}ᶜ :
             Set (sideComp G hadj.symm).supp)) :
    ∀ x ∈ branchSet (sideComp G hadj.symm), G.degree x ≤ 2 := by
  let A := sideComp G hadj.symm
  let rA : A.supp := ⟨⟨c, hadj.ne⟩, rfl⟩
  have hdegA : A.toSimpleGraph.degree rA = 1 := by
    rw [show A.toSimpleGraph.degree rA = G.degree c - 1 from zz0b hG hadj.symm]; omega
  have hconnA1 : (A.toSimpleGraph.induce {rA}ᶜ).Connected :=
    (zz09 hG c' A).connected.induce_compl_singleton_of_degree_eq_one hdegA
  obtain ⟨hu1, hall⟩ := deg_le_two_of_stemLen_eq_card hconnA1 u heq
  rintro x ⟨z, hz, rfl⟩
  by_cases hzr : (⟨z, hz⟩ : A.supp) = rA
  · have : z.val = c := congrArg (fun w : A.supp => w.val.val) hzr
    rw [this]; omega
  · have hbr := zz0a hG c' A ⟨z, hz⟩
    rw [zz03 hG hadj.symm, if_neg hzr, Nat.sub_zero] at hbr
    dsimp only at hbr
    have hdel : (A.toSimpleGraph.induce {rA}ᶜ).degree ⟨⟨z, hz⟩, hzr⟩ =
        A.toSimpleGraph.degree ⟨z, hz⟩ - if A.toSimpleGraph.Adj rA ⟨z, hz⟩ then 1 else 0 := by
      convert zz12 A.toSimpleGraph rA ⟨⟨z, hz⟩, hzr⟩
      exact Iff.rfl
    by_cases had : A.toSimpleGraph.Adj rA ⟨z, hz⟩
    · obtain ⟨_, _, huA⟩ := degree_eq_one_iff_existsUnique_adj.mp hdegA
      have hzu : (⟨⟨z, hz⟩, hzr⟩ : ({rA}ᶜ : Set A.supp)) = u :=
        Subtype.ext ((huA _ had).trans (huA _ hu).symm)
      rw [hzu, if_pos had] at hdel
      omega
    · rw [if_neg had, Nat.sub_zero] at hdel
      have := hall ⟨⟨z, hz⟩, hzr⟩
      omega

theorem bicentroidal_reconstruct {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hn : 3 ≤ Fintype.card V) (hG : G.IsTree) (hH : H.IsTree)
    (hnotpath : ¬ ∀ x : V, G.degree x ≤ 2)
    (σ : V ≃ W) (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (c : V) (hc : IsCentroid G c)
    (K₀ : (G.induce {c}ᶜ).ConnectedComponent) (hK₀ : 2 * Nat.card K₀.supp = Fintype.card V) :
    Nonempty (G ≃g H) := by
  obtain ⟨_, hdeg⟩ := deck_edges_degree hn G H σ cards
  have hcardVW : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  let c' : V := (branchRoot hG c K₀).val.val
  have hadjG : G.Adj c c' := zz07 hG c K₀
  have hK₀_eq : sideComp G hadjG = K₀ := (branchRoot hG c K₀).prop
  let M : ℕ := Nat.card (sideComp G hadjG).supp
  have h2M_eq : 2 * M = Fintype.card V := by
    show 2 * Nat.card (sideComp G hadjG).supp = Fintype.card V
    rw [hK₀_eq]; exact hK₀
  have h2M : 2 ≤ M := by omega
  have hMA : Nat.card (sideComp G hadjG.symm).supp = M := by
    have := zz0c hG hadjG
    rw [Nat.card_eq_fintype_card (α := V)] at this
    change Nat.card (sideComp G hadjG.symm).supp + M = Fintype.card V at this
    omega
  have hMB : Nat.card (sideComp G hadjG).supp = M := rfl
  have hhalfG : halfDart G ⟨(c, c'), hadjG⟩ := by
    unfold halfDart
    rw [Nat.card_eq_fintype_card (α := V)]
    exact h2M_eq
  have hc' : IsCentroid G c' := (centroid_of_halfDart hG hhalfG).2
  let d : W := σ c
  let d' : W := σ c'
  have hcentH (x : V) (hx : IsCentroid G x) : IsCentroid H (σ x) := by
    obtain ⟨ex⟩ := cards x
    intro L
    let eL := ConnectedComponent.map ex.symm.toHom L
    have hsz : Nat.card L.supp = Nat.card eL.supp := by
      have hmem (w : ({σ x}ᶜ : Set W)) : w ∈ L.supp ↔ ex.symm w ∈ eL.supp := by
        change (H.induce {σ x}ᶜ).connectedComponentMk w = L ↔
          (G.induce {x}ᶜ).connectedComponentMk (ex.symm w) = ConnectedComponent.map ex.symm.toHom L
        constructor
        · rintro rfl; exact (ConnectedComponent.map_mk ex.symm.toHom w).symm
        · intro h
          have h1 := congrArg (ConnectedComponent.map ex.toHom) h
          have h2 : ConnectedComponent.map ex.toHom (ConnectedComponent.map ex.symm.toHom L) = L := by
            induction L using ConnectedComponent.ind with | h z => simp
          rw [ConnectedComponent.map_mk, h2] at h1
          simpa using h1
      exact Nat.card_congr (Equiv.subtypeEquiv ex.symm.toEquiv hmem)
    rw [hsz, Nat.card_eq_fintype_card (α := W), ← hcardVW, ← Nat.card_eq_fintype_card (α := V)]
    exact hx eL
  have hd_cent : IsCentroid H d := hcentH c hc
  have hd'_cent : IsCentroid H d' := hcentH c' hc'
  have hdd'ne : d' ≠ d := fun h => hadjG.ne' (σ.injective h)
  have ⟨hadjH, hhalfH⟩ := centroids_adjacent hH hdd'ne hd_cent hd'_cent
  have hMB' : Nat.card (sideComp H hadjH).supp = M := by
    rw [Nat.card_eq_fintype_card (α := W), ← hcardVW] at hhalfH
    change 2 * Nat.card (sideComp H hadjH).supp = Fintype.card V at hhalfH
    omega
  have hMA' : Nat.card (sideComp H hadjH.symm).supp = M := by
    have := zz0c hH hadjH
    rw [Nat.card_eq_fintype_card (α := W), ← hcardVW, hMB'] at this
    omega
  have hdeg_c_ge : 2 ≤ G.degree c := zz0d hG hadjG (by omega)
  have hdeg_c'_ge : 2 ≤ G.degree c' := zz0d hG hadjG.symm (by omega)
  have hdeg_d_eq : H.degree d = G.degree c := (hdeg c).symm
  have hdeg_d'_eq : H.degree d' = G.degree c' := (hdeg c').symm
  let AG := sideComp G hadjG.symm
  let BG := sideComp G hadjG
  let AH := sideComp H hadjH.symm
  let BH := sideComp H hadjH
  let rAG : AG.supp := ⟨⟨c, hadjG.ne⟩, rfl⟩
  let rBG : BG.supp := ⟨⟨c', hadjG.ne'⟩, rfl⟩
  let rAH : AH.supp := ⟨⟨d, hadjH.ne⟩, rfl⟩
  let rBH : BH.supp := ⟨⟨d', hadjH.ne'⟩, rfl⟩
  by_cases hG_c3 : 3 ≤ G.degree c
  · by_cases hG_c'3 : 3 ≤ G.degree c'
    · have hresG {U : Type} (F : SimpleGraph U) (r : U) :
          (∃ (v : V) (hv : G.degree v = 1), hasStrictResidual (zz00 hG hv) (M - 1) F r) ↔
            RootedIso AG.toSimpleGraph rAG F r ∨ RootedIso BG.toSimpleGraph rBG F r := by
        constructor
        · rintro ⟨v, hv, hres⟩
          by_cases hvA : v ∈ branchSet AG
          · exact Or.inr (((zz06 hG hadjG hMA hMB h2M hG_c'3 hv hvA).2 F r).mp hres)
          · have hvB : v ∈ branchSet BG := by
              have := zz05 hG hadjG; by_contra hnb; exact hvA (this.symm ▸ hnb)
            exact Or.inl (((zz06 hG hadjG.symm hMB hMA h2M hG_c3 hv hvB).2 F r).mp hres)
        · rintro (hA | hB)
          · obtain ⟨x, hx⟩ := zz08 hG c BG
            exact ⟨x.val.val, hx, ((zz06 hG hadjG.symm hMB hMA h2M hG_c3 hx
              ⟨x.val, x.prop, rfl⟩).2 F r).mpr hA⟩
          · obtain ⟨x, hx⟩ := zz08 hG c' AG
            exact ⟨x.val.val, hx, ((zz06 hG hadjG hMA hMB h2M hG_c'3 hx
              ⟨x.val, x.prop, rfl⟩).2 F r).mpr hB⟩
      have hresH {U : Type} (F : SimpleGraph U) (r : U) :
          (∃ (w : W) (hw : H.degree w = 1), hasStrictResidual (zz00 hH hw) (M - 1) F r) ↔
            RootedIso AH.toSimpleGraph rAH F r ∨ RootedIso BH.toSimpleGraph rBH F r := by
        constructor
        · rintro ⟨w, hw, hres⟩
          by_cases hwA : w ∈ branchSet AH
          · exact Or.inr (((zz06 hH hadjH hMA' hMB' h2M (by omega) hw hwA).2 F r).mp hres)
          · have hwB : w ∈ branchSet BH := by
              have := zz05 hH hadjH; by_contra hnb; exact hwA (this.symm ▸ hnb)
            exact Or.inl (((zz06 hH hadjH.symm hMB' hMA' h2M (by omega) hw hwB).2 F r).mp hres)
        · rintro (hA | hB)
          · obtain ⟨x, hx⟩ := zz08 hH d BH
            exact ⟨x.val.val, hx, ((zz06 hH hadjH.symm hMB' hMA' h2M (by omega) hx
              ⟨x.val, x.prop, rfl⟩).2 F r).mpr hA⟩
          · obtain ⟨x, hx⟩ := zz08 hH d' AH
            exact ⟨x.val.val, hx, ((zz06 hH hadjH hMA' hMB' h2M (by omega) hx
              ⟨x.val, x.prop, rfl⟩).2 F r).mpr hB⟩
      have hiff {U : Type} (F : SimpleGraph U) (r : U) :
          (RootedIso AG.toSimpleGraph rAG F r ∨ RootedIso BG.toSimpleGraph rBG F r) ↔
          (RootedIso AH.toSimpleGraph rAH F r ∨ RootedIso BH.toSimpleGraph rBH F r) := by
        rw [← hresG F r, ← hresH F r]
        constructor
        · rintro ⟨v, hv, hres⟩
          have hw : H.degree (σ v) = 1 := by rw [← hdeg]; exact hv
          exact ⟨σ v, hw, (hasStrictResidual_iso (zz00 hG hv) (zz00 hH hw)
            (cards v).some (M - 1) F r).mp hres⟩
        · rintro ⟨w, hw, hres⟩
          obtain ⟨v, rfl⟩ := σ.surjective w
          have hv : G.degree v = 1 := by rw [hdeg]; exact hw
          exact ⟨v, hv, (hasStrictResidual_iso (zz00 hG hv) (zz00 hH hw)
            (cards v).some (M - 1) F r).mpr hres⟩
      have hmatch : (RootedIso AG.toSimpleGraph rAG AH.toSimpleGraph rAH ∧
            RootedIso BG.toSimpleGraph rBG BH.toSimpleGraph rBH) ∨
          (RootedIso AG.toSimpleGraph rAG BH.toSimpleGraph rBH ∧
            RootedIso BG.toSimpleGraph rBG AH.toSimpleGraph rAH) := by
        rcases (hiff AG.toSimpleGraph rAG).mp (Or.inl (RootedIso.refl _ _)) with hAA | hAB
        · left
          refine ⟨hAA.symm, ?_⟩
          by_cases hBA : RootedIso BG.toSimpleGraph rBG AG.toSimpleGraph rAG
          · rcases (hiff BH.toSimpleGraph rBH).mpr (Or.inr (RootedIso.refl _ _)) with h1 | h2
            · exact hBA.trans h1
            · exact h2
          · rcases (hiff BG.toSimpleGraph rBG).mp (Or.inr (RootedIso.refl _ _)) with h1 | h2
            · exact (hBA (h1.symm.trans hAA)).elim
            · exact h2.symm
        · right
          refine ⟨hAB.symm, ?_⟩
          by_cases hBA : RootedIso BG.toSimpleGraph rBG AG.toSimpleGraph rAG
          · rcases (hiff AH.toSimpleGraph rAH).mpr (Or.inl (RootedIso.refl _ _)) with h1 | h2
            · exact hBA.trans h1
            · exact h2
          · rcases (hiff BG.toSimpleGraph rBG).mp (Or.inr (RootedIso.refl _ _)) with h1 | h2
            · exact h1.symm
            · exact (hBA (h2.symm.trans hAB)).elim
      rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact zz0n hG hH hadjG hadjH h1 h2
      · exact zz0n hG hH hadjG hadjH.symm h1 h2
    · exact bicentroidal_subcase_22 hG hH σ cards hdeg hadjG hadjH h2M hMA hMB hMA' hMB'
        hG_c3 (by omega) (by omega) (by omega)
  · by_cases hG_c'3 : 3 ≤ G.degree c'
    · exact bicentroidal_subcase_22 hG hH σ cards hdeg hadjG.symm hadjH.symm h2M hMB hMA hMB' hMA'
        hG_c'3 (by omega) (by omega) (by omega)
    · have hdegc2 : G.degree c = 2 := by omega
      have hdegc'2 : G.degree c' = 2 := by omega
      have hdegd2 : H.degree d = 2 := by omega
      have hdegd'2 : H.degree d' = 2 := by omega
      have hdegAG : AG.toSimpleGraph.degree rAG = 1 := by
        rw [show AG.toSimpleGraph.degree rAG = G.degree c - 1 from zz0b hG hadjG.symm]; omega
      have hdegBG : BG.toSimpleGraph.degree rBG = 1 := by
        rw [show BG.toSimpleGraph.degree rBG = G.degree c' - 1 from zz0b hG hadjG]; omega
      have hdegAH : AH.toSimpleGraph.degree rAH = 1 := by
        rw [show AH.toSimpleGraph.degree rAH = H.degree d - 1 from zz0b hH hadjH.symm]; omega
      have hdegBH : BH.toSimpleGraph.degree rBH = 1 := by
        rw [show BH.toSimpleGraph.degree rBH = H.degree d' - 1 from zz0b hH hadjH]; omega
      obtain ⟨aGv, haG_adj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdegAG
      obtain ⟨bGv, hbG_adj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdegBG
      obtain ⟨aHv, haH_adj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdegAH
      obtain ⟨bHv, hbH_adj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdegBH
      let aG : ({rAG}ᶜ : Set AG.supp) := ⟨aGv, haG_adj.ne'⟩
      let bG : ({rBG}ᶜ : Set BG.supp) := ⟨bGv, hbG_adj.ne'⟩
      let aH : ({rAH}ᶜ : Set AH.supp) := ⟨aHv, haH_adj.ne'⟩
      let bH : ({rBH}ᶜ : Set BH.supp) := ⟨bHv, hbH_adj.ne'⟩
      have h3M : 3 ≤ M := by
        by_contra hlt
        have hMeq : M = 2 := by omega
        have hcard4 : Fintype.card V = 4 := by omega
        have hsum6 : ∑ y : V, G.degree y = 6 := by
          rw [G.sum_degrees_eq_twice_card_edges]
          have he := hG.card_edgeFinset
          omega
        apply hnotpath
        intro x
        by_cases hxc : x = c
        · rw [hxc]; omega
        by_cases hxc' : x = c'
        · rw [hxc']; omega
        have hsub : ({c, c', x} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := fun y : V => G.degree y) hsub
        rw [Finset.sum_insert (by simp [hadjG.ne, Ne.symm hxc]),
          Finset.sum_insert (by simp [Ne.symm hxc']), Finset.sum_singleton] at hle
        omega
      have hcard_AG1 : Nat.card ({rAG}ᶜ : Set AG.supp) = M - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({rAG} : Set AG.supp),
          ← Nat.card_eq_fintype_card, hMA]
      have hcard_BG1 : Nat.card ({rBG}ᶜ : Set BG.supp) = M - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({rBG} : Set BG.supp),
          ← Nat.card_eq_fintype_card, hMB]
      have hcard_AH1 : Nat.card ({rAH}ᶜ : Set AH.supp) = M - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({rAH} : Set AH.supp),
          ← Nat.card_eq_fintype_card, hMA']
      have hcard_BH1 : Nat.card ({rBH}ᶜ : Set BH.supp) = M - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({rBH} : Set BH.supp),
          ← Nat.card_eq_fintype_card, hMB']
      have hnot_both_G : stemLen (AG.toSimpleGraph.induce {rAG}ᶜ) aG < M - 1 ∨
          stemLen (BG.toSimpleGraph.induce {rBG}ᶜ) bG < M - 1 := by
        by_contra h
        push Not at h
        have h1 : stemLen (AG.toSimpleGraph.induce {rAG}ᶜ) aG = Nat.card ({rAG}ᶜ : Set AG.supp) := by
          have := zz0s ((zz09 hG c' AG).connected.induce_compl_singleton_of_degree_eq_one hdegAG) aG
          omega
        have h2 : stemLen (BG.toSimpleGraph.induce {rBG}ᶜ) bG = Nat.card ({rBG}ᶜ : Set BG.supp) := by
          have := zz0s ((zz09 hG c BG).connected.induce_compl_singleton_of_degree_eq_one hdegBG) bG
          omega
        apply hnotpath
        intro x
        by_cases hxA : x ∈ branchSet AG
        · exact zz0k hG hadjG hdegc2 aG haG_adj h1 x hxA
        · have hxB : x ∈ branchSet BG := by
            have := zz05 hG hadjG; by_contra hnb; exact hxA (this.symm ▸ hnb)
          exact zz0k hG hadjG.symm hdegc'2 bG hbG_adj h2 x hxB
      have hnot_both_H : stemLen (AH.toSimpleGraph.induce {rAH}ᶜ) aH < M - 1 ∨
          stemLen (BH.toSimpleGraph.induce {rBH}ᶜ) bH < M - 1 := by
        by_contra h
        push Not at h
        have h1 : stemLen (AH.toSimpleGraph.induce {rAH}ᶜ) aH = Nat.card ({rAH}ᶜ : Set AH.supp) := by
          have := zz0s ((zz09 hH d' AH).connected.induce_compl_singleton_of_degree_eq_one hdegAH) aH
          omega
        have h2 : stemLen (BH.toSimpleGraph.induce {rBH}ᶜ) bH = Nat.card ({rBH}ᶜ : Set BH.supp) := by
          have := zz0s ((zz09 hH d BH).connected.induce_compl_singleton_of_degree_eq_one hdegBH) bH
          omega
        apply hnotpath
        intro x
        rw [hdeg x]
        by_cases hyA : σ x ∈ branchSet AH
        · exact zz0k hH hadjH hdegd2 aH haH_adj h1 (σ x) hyA
        · have hyB : σ x ∈ branchSet BH := by
            have := zz05 hH hadjH; by_contra hnb; exact hyA (this.symm ▸ hnb)
          exact zz0k hH hadjH.symm hdegd'2 bH hbH_adj h2 (σ x) hyB
      dsimp only [AG, BG, AH, BH, rAG, rBG, rAH, rBH] at hnot_both_G hnot_both_H
      by_cases hGord : stemLen ((sideComp G hadjG.symm).toSimpleGraph.induce {⟨⟨c, hadjG.ne⟩, rfl⟩}ᶜ) aG ≤
          stemLen ((sideComp G hadjG).toSimpleGraph.induce {⟨⟨c', hadjG.ne'⟩, rfl⟩}ᶜ) bG
      · by_cases hHord : stemLen ((sideComp H hadjH.symm).toSimpleGraph.induce {⟨⟨d, hadjH.ne⟩, rfl⟩}ᶜ) aH ≤
            stemLen ((sideComp H hadjH).toSimpleGraph.induce {⟨⟨d', hadjH.ne'⟩, rfl⟩}ᶜ) bH
        · exact zz0q hG hH σ cards hdeg hadjG hadjH h3M
            hMA hMB hMA' hMB' hdegc2 hdegc'2 hdegd2 hdegd'2
            aG haG_adj bG hbG_adj aH haH_adj bH hbH_adj
            hGord (by rcases hnot_both_G with h | h <;> omega)
            hHord (by rcases hnot_both_H with h | h <;> omega)
        · exact zz0q hG hH σ cards hdeg hadjG hadjH.symm h3M
            hMA hMB hMB' hMA' hdegc2 hdegc'2 hdegd'2 hdegd2
            aG haG_adj bG hbG_adj bH hbH_adj aH haH_adj
            hGord (by rcases hnot_both_G with h | h <;> omega)
            (by omega) (by rcases hnot_both_H with h | h <;> omega)
      · by_cases hHord : stemLen ((sideComp H hadjH.symm).toSimpleGraph.induce {⟨⟨d, hadjH.ne⟩, rfl⟩}ᶜ) aH ≤
            stemLen ((sideComp H hadjH).toSimpleGraph.induce {⟨⟨d', hadjH.ne'⟩, rfl⟩}ᶜ) bH
        · exact zz0q hG hH σ cards hdeg hadjG.symm hadjH h3M
            hMB hMA hMA' hMB' hdegc'2 hdegc2 hdegd2 hdegd'2
            bG hbG_adj aG haG_adj aH haH_adj bH hbH_adj
            (by omega) (by rcases hnot_both_G with h | h <;> omega)
            hHord (by rcases hnot_both_H with h | h <;> omega)
        · exact zz0q hG hH σ cards hdeg hadjG.symm hadjH.symm h3M
            hMB hMA hMB' hMA' hdegc'2 hdegc2 hdegd'2 hdegd2
            bG hbG_adj aG haG_adj bH hbH_adj aH haH_adj
            (by omega) (by rcases hnot_both_G with h | h <;> omega)
            (by omega) (by rcases hnot_both_H with h | h <;> omega)

end KellyTree


namespace KellyTree

open SimpleGraph ReconstructionConjecture
open scoped BigOperators Classical

private theorem card_comp_equiv_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {c : V} {d : W}
    (e : G.induce {c}ᶜ ≃g H.induce {d}ᶜ) :
    ∃ p : (G.induce {c}ᶜ).ConnectedComponent ≃ (H.induce {d}ᶜ).ConnectedComponent,
      (∀ K, Nat.card (p K).supp = Nat.card K.supp) ∧
      (∀ K, Nonempty (K.toSimpleGraph ≃g (p K).toSimpleGraph)) := by
  let p : (G.induce {c}ᶜ).ConnectedComponent ≃ (H.induce {d}ᶜ).ConnectedComponent :=
    { toFun := ConnectedComponent.map e.toHom
      invFun := ConnectedComponent.map e.symm.toHom
      left_inv := fun K => by induction K using ConnectedComponent.ind with | h v => simp [ConnectedComponent.map_mk]
      right_inv := fun L => by induction L using ConnectedComponent.ind with | h w => simp [ConnectedComponent.map_mk] }
  have hmem (K : (G.induce {c}ᶜ).ConnectedComponent) (x : ({c}ᶜ : Set V)) :
      x ∈ K.supp ↔ e x ∈ (p K).supp := by
    change (G.induce {c}ᶜ).connectedComponentMk x = K ↔
      (H.induce {d}ᶜ).connectedComponentMk (e x) = ConnectedComponent.map e.toHom K
    constructor
    · rintro rfl; exact (ConnectedComponent.map_mk e.toHom x).symm
    · intro h
      have h1 := congrArg (ConnectedComponent.map e.symm.toHom) h
      have h2 : ConnectedComponent.map e.symm.toHom (ConnectedComponent.map e.toHom K) = K := p.left_inv K
      rw [ConnectedComponent.map_mk, h2] at h1
      simpa using h1
  refine ⟨p, fun K => (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (hmem K))).symm, fun K => ?_⟩
  exact ⟨{ toEquiv := Equiv.subtypeEquiv e.toEquiv (hmem K)
           map_rel_iff' := fun {a b} => e.map_rel_iff (a := a.val) (b := b.val) }⟩

private theorem rootedIso_of_card_le_two {U₁ U₂ : Type} [Finite U₁] [Finite U₂]
    {T₁ : SimpleGraph U₁} {T₂ : SimpleGraph U₂}
    (hT₁ : T₁.Connected) (hT₂ : T₂.Connected)
    (hcard : Nat.card U₁ = Nat.card U₂) (hle : Nat.card U₁ ≤ 2)
    (r₁ : U₁) (r₂ : U₂) : RootedIso T₁ r₁ T₂ r₂ := by
  let : Fintype U₁ := Fintype.ofFinite U₁
  let : Fintype U₂ := Fintype.ofFinite U₂
  have hc1 : Fintype.card U₁ = Fintype.card U₂ := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hcard
  have hc2 : Fintype.card U₁ ≤ 2 := by rw [← Nat.card_eq_fintype_card]; exact hle
  have d1 (x : U₁) : T₁.degree x ≤ 1 := by have := T₁.degree_lt_card_verts x; omega
  have d2 (x : U₂) : T₂.degree x ≤ 1 := by have := T₂.degree_lt_card_verts x; omega
  exact rootedPathIso hT₁ hT₂ hc1 (fun x => (d1 x).trans (by decide))
    (fun x => (d2 x).trans (by decide)) r₁ r₂ (d1 r₁) (d2 r₂)

private theorem asym_leaf_in_B {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {c r₁ u : V} (hadj : G.Adj c r₁)
    {M : ℕ} (hMB : Nat.card (sideComp G hadj).supp = M)
    (hMR : Nat.card (sideComp G hadj.symm).supp = M + 1)
    (h2M : 2 ≤ M) (hdegc : 3 ≤ G.degree c)
    (hu : G.degree u = 1) (huB : u ∈ branchSet (sideComp G hadj)) :
    let G' := G.induce {u}ᶜ
    let hG' := zz00 hG hu
    ¬ isBicentroidal G' ∧
    ((∀ K : (G.induce {c}ᶜ).ConnectedComponent, Nat.card K.supp ≠ M - 1) →
      ∀ {U : Type} (F : SimpleGraph U) (r : U),
        hasStrictResidual hG' (M - 1) F r ↔
          RootedIso (sideComp G hadj.symm).toSimpleGraph ⟨⟨c, hadj.ne⟩, rfl⟩ F r) := by
  intro G' hG'
  have hdegr₁ : 2 ≤ G.degree r₁ := zz0d hG hadj.symm (by omega)
  have huc : u ≠ c := fun h => by rw [h] at hu; omega
  have hur₁ : u ≠ r₁ := fun h => by rw [h] at hu; omega
  have hu_mem : (⟨u, huc⟩ : ({c}ᶜ : Set V)) ∈ (sideComp G hadj).supp := by
    obtain ⟨z, hz, hzu⟩ := huB
    have : (⟨u, huc⟩ : ({c}ᶜ : Set V)) = z := Subtype.ext hzu.symm
    rwa [this]
  let c_u : ({u}ᶜ : Set V) := ⟨c, huc.symm⟩
  let r₁_u : ({u}ᶜ : Set V) := ⟨r₁, hur₁.symm⟩
  have hadj' : G'.Adj c_u r₁_u := hadj
  have hcardV : Fintype.card V = 2 * M + 1 := by
    have := zz0c hG hadj
    rw [Nat.card_eq_fintype_card (α := V), hMR, hMB] at this
    omega
  have hcardG' : Fintype.card ({u}ᶜ : Set V) = 2 * M := by
    rw [Fintype.card_compl_set, @Fintype.card_unique ({u} : Set V), hcardV]; omega
  obtain ⟨hRiso, hBiso⟩ := delete_leaf_edge_sides hG hadj.symm hu hur₁ huc hu_mem
  have hJB_card : Nat.card (sideComp G' hadj').supp = M - 1 := by
    have h1 := hBiso.nat_card_eq
    have h2 : Nat.card ({(⟨⟨u, huc⟩, hu_mem⟩ : (sideComp G hadj).supp)}ᶜ :
        Set (sideComp G hadj).supp) = M - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set,
        @Fintype.card_unique ({(⟨⟨u, huc⟩, hu_mem⟩ : (sideComp G hadj).supp)} :
          Set (sideComp G hadj).supp),
        ← Nat.card_eq_fintype_card, hMB]
    exact h1.trans h2
  obtain ⟨hinj, hother, _, _, _⟩ := zz0f hG hu huc
  let ι : G'.induce {c_u}ᶜ →g G.induce {c}ᶜ :=
    { toFun := fun z => ⟨z.val.val, fun h => z.prop (Subtype.ext h)⟩
      map_rel' := fun h => h }
  have hKu : (G.induce {c}ᶜ).connectedComponentMk ⟨u, huc⟩ = sideComp G hadj := hu_mem
  have hproj_JB : ConnectedComponent.map ι (sideComp G' hadj') = sideComp G hadj := rfl
  have hother_card (J : (G'.induce {c_u}ᶜ).ConnectedComponent) (hJne : J ≠ sideComp G' hadj') :
      Nat.card J.supp = Nat.card (ConnectedComponent.map ι J).supp ∧
      ConnectedComponent.map ι J ≠ sideComp G hadj := by
    have hne : ConnectedComponent.map ι J ≠ sideComp G hadj := fun heq =>
      hJne (hinj (heq.trans hproj_JB.symm))
    have hne' : ConnectedComponent.map ι J ≠ (G.induce {c}ᶜ).connectedComponentMk ⟨u, huc⟩ := by
      rwa [hKu]
    exact ⟨(hother J hne').nat_card_eq, hne⟩
  have hstrict : IsStrictCentroid G' c_u := by
    intro J
    rw [Nat.card_eq_fintype_card (α := ({u}ᶜ : Set V)), hcardG']
    by_cases hJ : J = sideComp G' hadj'
    · rw [hJ, hJB_card]; omega
    · obtain ⟨hJeq, hKne⟩ := hother_card J hJ
      have hlt := zz15 hG hdegc (sideComp G hadj)
        (ConnectedComponent.map ι J) hKne
      rw [hMB, hcardV] at hlt
      omega
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨h1, h2⟩ := centroid_of_halfDart hG' hp
    have e1 := zz0l hG' hstrict h1
    have e2 := zz0l hG' hstrict h2
    exact p.adj.ne (e1.trans e2.symm)
  · intro hno U F r
    have huniq : ∀ J : (G'.induce {c_u}ᶜ).ConnectedComponent,
        Nat.card J.supp = M - 1 → J = sideComp G' hadj' := by
      intro J hJsz
      by_contra hne
      obtain ⟨hJeq, _⟩ := hother_card J hne
      exact hno (ConnectedComponent.map ι J) (hJeq.symm.trans hJsz)
    constructor
    · rintro ⟨x, hx, K, hKsz, _, hres⟩
      have hxc : x = c_u := zz0l hG' hstrict (fun J => (hx J).le)
      subst hxc
      have hKe : K = sideComp G' hadj' := huniq K hKsz
      subst hKe
      have hreq : (branchRoot hG' c_u (sideComp G' hadj')).val.val = r₁_u :=
        congrArg (fun z : (sideComp G' hadj').supp => z.val.val)
          (zz03 hG' hadj')
      have hcgr := zz0z
        (zz07 hG' c_u (sideComp G' hadj')).symm hadj'.symm hreq
      exact hRiso.symm.trans (hcgr.symm.trans hres)
    · intro hiso
      refine ⟨c_u, hstrict, sideComp G' hadj', hJB_card, huniq, ?_⟩
      have hreq : (branchRoot hG' c_u (sideComp G' hadj')).val.val = r₁_u :=
        congrArg (fun z : (sideComp G' hadj').supp => z.val.val)
          (zz03 hG' hadj')
      have hcgr := zz0z
        (zz07 hG' c_u (sideComp G' hadj')).symm hadj'.symm hreq
      exact hcgr.trans (hRiso.trans hiso)

private theorem zz0m {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {c r₁ v : V} (hadj : G.Adj c r₁)
    {M : ℕ} (hMB : Nat.card (sideComp G hadj).supp = M)
    (hMR : Nat.card (sideComp G hadj.symm).supp = M + 1)
    (h2M : 2 ≤ M) (hdegc : 3 ≤ G.degree c)
    (hv : G.degree v = 1) (hvR : v ∈ branchSet (sideComp G hadj.symm)) :
    let B := sideComp G hadj
    let rB : B.supp := ⟨⟨r₁, hadj.ne'⟩, rfl⟩
    let R := sideComp G hadj.symm
    let G' := G.induce {v}ᶜ
    have hvc : v ≠ c := fun h => by rw [h] at hv; omega
    have hvr₁ : v ≠ r₁ := fun h => by
      have := zz0d hG hadj.symm (by omega); rw [h] at hv; omega
    have hv_mem : (⟨v, hvr₁⟩ : ({r₁}ᶜ : Set V)) ∈ R.supp := by
      obtain ⟨z, hz, hzv⟩ := hvR
      have : (⟨v, hvr₁⟩ : ({r₁}ᶜ : Set V)) = z := Subtype.ext hzv.symm
      rwa [this]
    let Rv := R.toSimpleGraph.induce {⟨⟨v, hvr₁⟩, hv_mem⟩}ᶜ
    let rRv : ({(⟨⟨v, hvr₁⟩, hv_mem⟩ : R.supp)}ᶜ : Set R.supp) :=
      ⟨⟨⟨c, hadj.ne⟩, rfl⟩, fun h => hvc (congrArg (fun z : R.supp => z.val.val) h.symm)⟩
    isBicentroidal G' ∧
    (∀ {U : Type} (F : SimpleGraph U) (r : U),
      halfTreeCount G' F r =
        (if RootedIso B.toSimpleGraph rB F r then 1 else 0) +
        (if RootedIso Rv rRv F r then 1 else 0)) ∧
    (∀ {U : Type} (F : SimpleGraph U) (r : U),
      hasHalfTree G' F r ↔ RootedIso B.toSimpleGraph rB F r ∨ RootedIso Rv rRv F r) ∧
    (∀ {U₁ U₂ : Type} (F₁ : SimpleGraph U₁) (s₁ : U₁) (F₂ : SimpleGraph U₂) (s₂ : U₂),
      hasOtherHalfOfDegOne G' F₁ s₁ F₂ s₂ ↔
        (RootedIso B.toSimpleGraph rB F₁ s₁ ∧
          Nat.card (Rv.neighborSet rRv) = 1 ∧ RootedIso Rv rRv F₂ s₂) ∨
        (RootedIso Rv rRv F₁ s₁ ∧
          Nat.card (B.toSimpleGraph.neighborSet rB) = 1 ∧ RootedIso B.toSimpleGraph rB F₂ s₂)) := by
  intro B rB R G' hvc hvr₁ hv_mem Rv rRv
  let hG' := zz00 hG hv
  let c_v : ({v}ᶜ : Set V) := ⟨c, hvc.symm⟩
  let r₁_v : ({v}ᶜ : Set V) := ⟨r₁, hvr₁.symm⟩
  have hadj' : G'.Adj c_v r₁_v := hadj
  have hcardV : Fintype.card V = 2 * M + 1 := by
    have := zz0c hG hadj
    rw [Nat.card_eq_fintype_card (α := V), hMR, hMB] at this
    omega
  have hcardG' : Fintype.card ({v}ᶜ : Set V) = 2 * M := by
    rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set V), hcardV]; omega
  obtain ⟨hBiso, hRiso⟩ := delete_leaf_edge_sides hG hadj hv hvc hvr₁ hv_mem
  have hB_card : Nat.card (sideComp G' hadj').supp = M := hBiso.nat_card_eq.trans hMB
  let p₁ : G'.Dart := ⟨(c_v, r₁_v), hadj'⟩
  have hp₁ : halfDart G' p₁ := by
    unfold halfDart
    rw [Nat.card_eq_fintype_card (α := ({v}ᶜ : Set V)), hcardG']
    change 2 * Nat.card (sideComp G' hadj').supp = 2 * M
    rw [hB_card]
  obtain ⟨hc_v, hr₁_v⟩ := centroid_of_halfDart hG' hp₁
  obtain ⟨_, _, hdarts⟩ := bicentroid_unique_pair hG' hadj'.ne' hc_v hr₁_v
  refine ⟨⟨p₁, hp₁⟩, ?_, ?_, ?_⟩
  · intro U F r
    rw [halfTreeCount_eq hG' hadj' hc_v hr₁_v F r]
    congr 1
    · exact if_congr ⟨fun h => hBiso.symm.trans h, fun h => hBiso.trans h⟩ rfl rfl
    · exact if_congr ⟨fun h => hRiso.symm.trans h, fun h => hRiso.trans h⟩ rfl rfl
  · intro U F r
    constructor
    · rintro ⟨q, hqh, hqiso⟩
      rcases (hdarts q).mp hqh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hqe : q = p₁ := Dart.ext _ _ (Prod.ext h1 h2)
        subst hqe
        exact Or.inl (hBiso.symm.trans hqiso)
      · have hqe : q = p₁.symm := Dart.ext _ _ (Prod.ext h1 h2)
        subst hqe
        exact Or.inr (hRiso.symm.trans hqiso)
    · rintro (hB | hR)
      · exact ⟨p₁, hp₁, hBiso.trans hB⟩
      · exact ⟨p₁.symm, (hdarts p₁.symm).mpr (Or.inr ⟨rfl, rfl⟩), hRiso.trans hR⟩
  · intro U₁ U₂ F₁ s₁ F₂ s₂
    constructor
    · rintro ⟨q, hqh, h1, hdeg, h2⟩
      rcases (hdarts q).mp hqh with ⟨hf, hs⟩ | ⟨hf, hs⟩
      · have hqe : q = p₁ := Dart.ext _ _ (Prod.ext hf hs)
        subst hqe
        left
        exact ⟨hBiso.symm.trans h1, hRiso.nat_card_neighborSet_root.symm.trans hdeg, hRiso.symm.trans h2⟩
      · have hqe : q = p₁.symm := Dart.ext _ _ (Prod.ext hf hs)
        subst hqe
        right
        exact ⟨hRiso.symm.trans h1, hBiso.nat_card_neighborSet_root.symm.trans hdeg, hBiso.symm.trans h2⟩
    · rintro (⟨h1, hdeg, h2⟩ | ⟨h1, hdeg, h2⟩)
      · exact ⟨p₁, hp₁, hBiso.trans h1, hRiso.nat_card_neighborSet_root.trans hdeg, hRiso.trans h2⟩
      · exact ⟨p₁.symm, (hdarts p₁.symm).mpr (Or.inr ⟨rfl, rfl⟩),
          hRiso.trans h1, hBiso.nat_card_neighborSet_root.trans hdeg, hBiso.trans h2⟩

private theorem asym_deg_three_structure {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {c r₁ : V} (hadj : G.Adj c r₁)
    {M : ℕ} (hMB : Nat.card (sideComp G hadj).supp = M)
    (hMR : Nat.card (sideComp G hadj.symm).supp = M + 1)
    (h3M : 3 ≤ M) (hdegc : 3 ≤ G.degree c)
    (K₂ : (G.induce {c}ᶜ).ConnectedComponent) (hK₂ : Nat.card K₂.supp = M - 1) :
    let R := sideComp G hadj.symm
    let rR : R.supp := ⟨⟨c, hadj.ne⟩, rfl⟩
    ∃ (w : V) (_hw : G.degree w = 1) (_hwR : w ∈ branchSet R)
      (hwr₁ : w ≠ r₁) (hw_mem : (⟨w, hwr₁⟩ : ({r₁}ᶜ : Set V)) ∈ R.supp)
      (hwc : w ≠ c),
      R.toSimpleGraph.degree ⟨⟨w, hwr₁⟩, hw_mem⟩ = 1 ∧
      R.toSimpleGraph.Adj rR ⟨⟨w, hwr₁⟩, hw_mem⟩ ∧
      Nat.card ((R.toSimpleGraph.induce {⟨⟨w, hwr₁⟩, hw_mem⟩}ᶜ).neighborSet
        ⟨rR, fun h => hwc (congrArg (fun z : R.supp => z.val.val) h.symm)⟩) = 1 ∧
      (∃ v₀ : V, G.degree v₀ = 1 ∧ v₀ ∈ branchSet R ∧ v₀ ≠ w) ∧
      (∀ (v : V), G.degree v = 1 → v ∈ branchSet R → v ≠ w →
        ∃ (hvr₁ : v ≠ r₁) (hv_mem : (⟨v, hvr₁⟩ : ({r₁}ᶜ : Set V)) ∈ R.supp) (hvc : v ≠ c),
          Nat.card ((R.toSimpleGraph.induce {⟨⟨v, hvr₁⟩, hv_mem⟩}ᶜ).neighborSet
            ⟨rR, fun h => hvc (congrArg (fun z : R.supp => z.val.val) h.symm)⟩) = 2) := by
  intro R rR
  have hcardV : Fintype.card V = 2 * M + 1 := by
    have := zz0c hG hadj
    rw [Nat.card_eq_fintype_card (α := V), hMR, hMB] at this
    omega
  let B₁ := sideComp G hadj
  have hK₂ne : K₂ ≠ B₁ := fun h => by rw [h, hMB] at hK₂; omega
  have hsum := sum_branch_cards G c
  rw [hcardV] at hsum
  have hcard_comp : Fintype.card (G.induce {c}ᶜ).ConnectedComponent = G.degree c :=
    zz0x hG c
  let S := (Finset.univ.erase B₁).erase K₂
  have hsum_split : Nat.card B₁.supp + Nat.card K₂.supp + ∑ K ∈ S, Nat.card K.supp = 2 * M := by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun K : (G.induce {c}ᶜ).ConnectedComponent => Nat.card K.supp) (Finset.mem_univ B₁)
    have hm2 : K₂ ∈ Finset.univ.erase B₁ := Finset.mem_erase.mpr ⟨hK₂ne, Finset.mem_univ K₂⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase B₁)
      (fun K : (G.induce {c}ᶜ).ConnectedComponent => Nat.card K.supp) hm2
    change Nat.card B₁.supp + Nat.card K₂.supp +
      ∑ K ∈ (Finset.univ.erase B₁).erase K₂, Nat.card K.supp = 2 * M
    omega
  have hS_sum : ∑ K ∈ S, Nat.card K.supp = 1 := by rw [hMB, hK₂] at hsum_split; omega
  have hpos (K : (G.induce {c}ᶜ).ConnectedComponent) : 1 ≤ Nat.card K.supp := by
    have : Nonempty K.supp := K.nonempty_supp.to_subtype
    exact Nat.card_pos
  have hS_card_le : S.card ≤ 1 := by
    have hle : ∑ _K ∈ S, (1 : ℕ) ≤ ∑ K ∈ S, Nat.card K.supp :=
      Finset.sum_le_sum fun K _ => hpos K
    rw [Finset.sum_const, smul_eq_mul, mul_one, hS_sum] at hle
    exact hle
  have hS_card_eq : S.card = G.degree c - 2 := by
    have hm2 : K₂ ∈ Finset.univ.erase B₁ := Finset.mem_erase.mpr ⟨hK₂ne, Finset.mem_univ K₂⟩
    rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem (Finset.mem_univ B₁),
      Finset.card_univ, hcard_comp]
    omega
  have hdegc3 : G.degree c = 3 := by omega
  have hS_card1 : S.card = 1 := by omega
  obtain ⟨K₃, hS_eq⟩ := Finset.card_eq_one.mp hS_card1
  have hK₃_mem : K₃ ∈ S := by rw [hS_eq]; exact Finset.mem_singleton_self K₃
  have hK₃_ne1 : K₃ ≠ B₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hK₃_mem).2).1
  have hK₃_ne2 : K₃ ≠ K₂ := (Finset.mem_erase.mp hK₃_mem).1
  have hK₃_card : Nat.card K₃.supp = 1 := by
    rw [hS_eq, Finset.sum_singleton] at hS_sum; exact hS_sum
  have hKall (K : (G.induce {c}ᶜ).ConnectedComponent) : K = B₁ ∨ K = K₂ ∨ K = K₃ := by
    by_cases h1 : K = B₁
    · exact Or.inl h1
    · by_cases h2 : K = K₂
      · exact Or.inr (Or.inl h2)
      · right; right
        have hm : K ∈ S := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ K⟩⟩
        rw [hS_eq] at hm
        exact Finset.mem_singleton.mp hm
  let w : V := (branchRoot hG c K₃).val.val
  have hadj_cw : G.Adj c w := zz07 hG c K₃
  have hw : G.degree w = 1 := by
    have h1 : Fintype.card K₃.supp = 1 := by rw [← Nat.card_eq_fintype_card]; exact hK₃_card
    have : Subsingleton K₃.supp := Fintype.card_le_one_iff_subsingleton.mp h1.le
    have hdw : K₃.toSimpleGraph.degree (branchRoot hG c K₃) = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_neighborFinset] at hy
      exact hy.ne (Subsingleton.elim _ y)
    have hbr := zz0a hG c K₃ (branchRoot hG c K₃)
    rw [if_pos rfl] at hbr
    change K₃.toSimpleGraph.degree (branchRoot hG c K₃) = G.degree w - 1 at hbr
    have hposw : 1 ≤ G.degree w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨c, (G.mem_neighborFinset _ _).mpr hadj_cw.symm⟩
    omega
  have hwR : w ∈ branchSet R := by
    rw [zz05 hG hadj]
    rintro ⟨z, hz, hzw⟩
    have hz' : z = (branchRoot hG c K₃).val := Subtype.ext hzw
    exact hK₃_ne1 ((branchRoot hG c K₃).prop.symm.trans (hz' ▸ hz))
  have hwr₁ : w ≠ r₁ := by
    obtain ⟨z, _, hzw⟩ := hwR; rw [← hzw]; exact z.prop
  have hw_mem : (⟨w, hwr₁⟩ : ({r₁}ᶜ : Set V)) ∈ R.supp := by
    obtain ⟨z, hz, hzw⟩ := hwR
    have : (⟨w, hwr₁⟩ : ({r₁}ᶜ : Set V)) = z := Subtype.ext hzw.symm
    rwa [this]
  have hwc : w ≠ c := hadj_cw.ne'
  have hdegR : R.toSimpleGraph.degree rR = 2 := by
    rw [show R.toSimpleGraph.degree rR = G.degree c - 1 from zz0b hG hadj.symm]; omega
  have hdegwR : R.toSimpleGraph.degree ⟨⟨w, hwr₁⟩, hw_mem⟩ = 1 := by
    have hne : (⟨⟨w, hwr₁⟩, hw_mem⟩ : R.supp) ≠ rR := fun h =>
      hwc (congrArg (fun z : R.supp => z.val.val) h)
    have hbr := zz0a hG r₁ R ⟨⟨w, hwr₁⟩, hw_mem⟩
    rw [zz03 hG hadj.symm, if_neg hne, Nat.sub_zero] at hbr
    exact hbr.trans hw
  have hadjR_cw : R.toSimpleGraph.Adj rR ⟨⟨w, hwr₁⟩, hw_mem⟩ := hadj_cw
  have hdeg_del_w : Nat.card ((R.toSimpleGraph.induce {⟨⟨w, hwr₁⟩, hw_mem⟩}ᶜ).neighborSet
      ⟨rR, fun h => hwc (congrArg (fun z : R.supp => z.val.val) h.symm)⟩) = 1 := by
    rw [zz02]
    have hd := zz12 R.toSimpleGraph ⟨⟨w, hwr₁⟩, hw_mem⟩
      ⟨rR, fun h => hwc (congrArg (fun z : R.supp => z.val.val) h.symm)⟩
    rw [if_pos hadjR_cw.symm, hdegR] at hd
    exact hd
  have hv0 : ∃ v₀ : V, G.degree v₀ = 1 ∧ v₀ ∈ branchSet R ∧ v₀ ≠ w := by
    obtain ⟨x, hx⟩ := zz08 hG c K₂
    have hxR : x.val.val ∈ branchSet R := by
      rw [zz05 hG hadj]
      rintro ⟨z, hz, hzx⟩
      have hz' : z = x.val := Subtype.ext hzx
      exact hK₂ne (x.prop.symm.trans (hz' ▸ hz))
    have hxne : x.val.val ≠ w := fun heq => by
      have hz' : x.val = (branchRoot hG c K₃).val := Subtype.ext heq
      exact hK₃_ne2 ((branchRoot hG c K₃).prop.symm.trans (hz' ▸ x.prop))
    exact ⟨x.val.val, hx, hxR, hxne⟩
  refine ⟨w, hw, hwR, hwr₁, hw_mem, hwc, hdegwR, hadjR_cw, hdeg_del_w, hv0, ?_⟩
  intro v hv hvR hvw
  have hvr₁ : v ≠ r₁ := by obtain ⟨z, _, hzv⟩ := hvR; rw [← hzv]; exact z.prop
  have hv_mem : (⟨v, hvr₁⟩ : ({r₁}ᶜ : Set V)) ∈ R.supp := by
    obtain ⟨z, hz, hzv⟩ := hvR
    have : (⟨v, hvr₁⟩ : ({r₁}ᶜ : Set V)) = z := Subtype.ext hzv.symm
    rwa [this]
  have hvc : v ≠ c := fun h => by rw [h] at hv; omega
  refine ⟨hvr₁, hv_mem, hvc, ?_⟩
  have hnotadj : ¬ G.Adj c v := by
    intro hadj_cv
    let Kv := (G.induce {c}ᶜ).connectedComponentMk ⟨v, hvc⟩
    have hbrv : branchRoot hG c Kv = ⟨⟨v, hvc⟩, rfl⟩ := by
      symm
      rw [← zz0g hG c Kv]
      exact hadj_cv
    have hcard_Kv : Nat.card Kv.supp = 1 := by
      by_contra hne1
      have h2 : 2 ≤ Fintype.card Kv.supp := by
        have := hpos Kv
        rw [Nat.card_eq_fintype_card] at this hne1
        omega
      have : Nontrivial Kv.supp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hpos_deg := (zz09 hG c Kv).connected.preconnected.degree_pos_of_nontrivial
        (branchRoot hG c Kv)
      have hbr := zz0a hG c Kv (branchRoot hG c Kv)
      rw [if_pos rfl] at hbr
      have hval : (branchRoot hG c Kv).val.val = v :=
        congrArg (fun z : Kv.supp => z.val.val) hbrv
      rw [hval, hv] at hbr
      omega
    rcases hKall Kv with h1 | h2 | h3
    · rw [h1, hMB] at hcard_Kv; omega
    · rw [h2, hK₂] at hcard_Kv; omega
    · have hweq : (⟨v, hvc⟩ : ({c}ᶜ : Set V)) = (branchRoot hG c K₃).val :=
        (zz0w hG c K₃).unique ⟨h3, hadj_cv⟩
          ⟨(branchRoot hG c K₃).prop, hadj_cw⟩
      exact hvw (congrArg Subtype.val hweq)
  have hnotadjR : ¬ R.toSimpleGraph.Adj ⟨⟨v, hvr₁⟩, hv_mem⟩ rR := fun h => hnotadj h.symm
  rw [zz02]
  have hd := zz12 R.toSimpleGraph ⟨⟨v, hvr₁⟩, hv_mem⟩
    ⟨rR, fun h => hvc (congrArg (fun z : R.supp => z.val.val) h.symm)⟩
  rw [if_neg hnotadjR, Nat.sub_zero, hdegR] at hd
  exact hd

private theorem asymmetric_half_subcase_31 {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree)
    (σ : V ≃ W) (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hdeg : ∀ v : V, G.degree v = H.degree (σ v))
    {c r₁ : V} {d r'₁ : W} (hadjG : G.Adj c r₁) (hadjH : H.Adj d r'₁)
    {M : ℕ} (h2M : 2 ≤ M)
    (hMBG : Nat.card (sideComp G hadjG).supp = M)
    (hMRG : Nat.card (sideComp G hadjG.symm).supp = M + 1)
    (hMBH : Nat.card (sideComp H hadjH).supp = M)
    (hMRH : Nat.card (sideComp H hadjH.symm).supp = M + 1)
    (hdegc : 3 ≤ G.degree c) (hdegd : 3 ≤ H.degree d)
    (hnoG : ∀ K : (G.induce {c}ᶜ).ConnectedComponent, Nat.card K.supp ≠ M - 1)
    (hnoH : ∀ L : (H.induce {d}ᶜ).ConnectedComponent, Nat.card L.supp ≠ M - 1) :
    Nonempty (G ≃g H) := by
  let BG := sideComp G hadjG
  let RG := sideComp G hadjG.symm
  let BH := sideComp H hadjH
  let RH := sideComp H hadjH.symm
  let rBG : BG.supp := ⟨⟨r₁, hadjG.ne'⟩, rfl⟩
  let rRG : RG.supp := ⟨⟨c, hadjG.ne⟩, rfl⟩
  let rBH : BH.supp := ⟨⟨r'₁, hadjH.ne'⟩, rfl⟩
  let rRH : RH.supp := ⟨⟨d, hadjH.ne⟩, rfl⟩
  have hRiso : RootedIso RG.toSimpleGraph rRG RH.toSimpleGraph rRH := by
    obtain ⟨x, hx⟩ := zz08 hG c BG
    have hxB : x.val.val ∈ branchSet BG := ⟨x.val, x.prop, rfl⟩
    have hGcard := asym_leaf_in_B hG hadjG hMBG hMRG h2M hdegc hx hxB
    have hhasG : hasStrictResidual (zz00 hG hx) (M - 1) RG.toSimpleGraph rRG :=
      (hGcard.2 hnoG RG.toSimpleGraph rRG).mpr (RootedIso.refl _ _)
    have hw : H.degree (σ x.val.val) = 1 := by rw [← hdeg]; exact hx
    have hnotbiH : ¬ isBicentroidal (H.induce {σ x.val.val}ᶜ) := by
      rw [← isBicentroidal_iso (cards x.val.val).some]; exact hGcard.1
    have hhasH : hasStrictResidual (zz00 hH hw) (M - 1) RG.toSimpleGraph rRG :=
      (hasStrictResidual_iso (zz00 hG hx) (zz00 hH hw)
        (cards x.val.val).some (M - 1) RG.toSimpleGraph rRG).mp hhasG
    have hwB : σ x.val.val ∈ branchSet BH := by
      by_contra hnotB
      have hwR : σ x.val.val ∈ branchSet RH := by rw [zz05 hH hadjH]; exact hnotB
      exact hnotbiH (zz0m hH hadjH hMBH hMRH h2M hdegd hw hwR).1
    exact ((asym_leaf_in_B hH hadjH hMBH hMRH h2M hdegd hw hwB).2 hnoH RG.toSimpleGraph rRG).mp hhasH |>.symm
  let IG := {v : V // G.degree v = 1 ∧ v ∈ branchSet RG}
  let IH := {w : W // H.degree w = 1 ∧ w ∈ branchSet RH}
  have hIGne : Nonempty IG := by
    obtain ⟨x, hx⟩ := zz08 hG r₁ RG
    exact ⟨⟨x.val.val, hx, ⟨x.val, x.prop, rfl⟩⟩⟩
  have hbiG (v : V) (hv : G.degree v = 1) :
      isBicentroidal (G.induce {v}ᶜ) ↔ v ∈ branchSet RG := by
    by_cases hvR : v ∈ branchSet RG
    · exact ⟨fun _ => hvR, fun _ => (zz0m hG hadjG hMBG hMRG h2M hdegc hv hvR).1⟩
    · have hvB : v ∈ branchSet BG := by
        have := zz05 hG hadjG; by_contra hnb; exact hvR (this.symm ▸ hnb)
      have hnb := (asym_leaf_in_B hG hadjG hMBG hMRG h2M hdegc hv hvB).1
      simp [hvR, hnb]
  have hbiH (w : W) (hw : H.degree w = 1) :
      isBicentroidal (H.induce {w}ᶜ) ↔ w ∈ branchSet RH := by
    by_cases hwR : w ∈ branchSet RH
    · exact ⟨fun _ => hwR, fun _ => (zz0m hH hadjH hMBH hMRH h2M hdegd hw hwR).1⟩
    · have hwB : w ∈ branchSet BH := by
        have := zz05 hH hadjH; by_contra hnb; exact hwR (this.symm ▸ hnb)
      have hnb := (asym_leaf_in_B hH hadjH hMBH hMRH h2M hdegd hw hwB).1
      simp [hwR, hnb]
  let σR : IG ≃ IH :=
    Equiv.subtypeEquiv σ fun v => by
      constructor
      · rintro ⟨hv, hvR⟩
        have hw : H.degree (σ v) = 1 := by rw [← hdeg]; exact hv
        exact ⟨hw, (hbiH (σ v) hw).mp ((isBicentroidal_iso (cards v).some).mp ((hbiG v hv).mpr hvR))⟩
      · rintro ⟨hw, hwR⟩
        have hv : G.degree v = 1 := by rw [hdeg]; exact hw
        exact ⟨hv, (hbiG v hv).mp ((isBicentroidal_iso (cards v).some).mpr ((hbiH (σ v) hw).mpr hwR))⟩
  obtain ⟨φ, hφ⟩ := side_leaves_equiv hG hH hadjG hadjH (by omega) hRiso
  have hsum_raw :
      (∑ v : IG, halfTreeCount (G.induce {v.val}ᶜ) BG.toSimpleGraph rBG) =
      ∑ w : IH, halfTreeCount (H.induce {w.val}ᶜ) BG.toSimpleGraph rBG := by
    refine Fintype.sum_equiv σR _ _ fun v => ?_
    have hw : H.degree (σ v.val) = 1 := by rw [← hdeg]; exact v.prop.1
    exact halfTreeCount_iso (zz00 hG v.prop.1) (zz00 hH hw)
      (cards v.val).some BG.toSimpleGraph rBG
  let fG (v : IG) : Prop :=
    ∃ (hvr₁ : v.val ≠ r₁) (hv_mem : (⟨v.val, hvr₁⟩ : ({r₁}ᶜ : Set V)) ∈ RG.supp) (hvc : v.val ≠ c),
      RootedIso (RG.toSimpleGraph.induce {⟨⟨v.val, hvr₁⟩, hv_mem⟩}ᶜ)
        ⟨rRG, fun h => hvc (congrArg (fun z : RG.supp => z.val.val) h.symm)⟩ BG.toSimpleGraph rBG
  let fH (w : IH) : Prop :=
    ∃ (hwr₁ : w.val ≠ r'₁) (hw_mem : (⟨w.val, hwr₁⟩ : ({r'₁}ᶜ : Set W)) ∈ RH.supp) (hwd : w.val ≠ d),
      RootedIso (RH.toSimpleGraph.induce {⟨⟨w.val, hwr₁⟩, hw_mem⟩}ᶜ)
        ⟨rRH, fun h => hwd (congrArg (fun z : RH.supp => z.val.val) h.symm)⟩ BG.toSimpleGraph rBG
  have hLHS : (∑ v : IG, halfTreeCount (G.induce {v.val}ᶜ) BG.toSimpleGraph rBG) =
      ∑ v : IG, ((1 : ℕ) + if fG v then 1 else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hcard := (zz0m hG hadjG hMBG hMRG h2M hdegc v.prop.1 v.prop.2).2.1 BG.toSimpleGraph rBG
    rw [hcard, if_pos (RootedIso.refl _ _)]
    congr 1
    apply if_congr _ rfl rfl
    dsimp only [fG, RG, rRG]
    constructor
    · intro h
      obtain ⟨z, hz, hvz⟩ := v.prop.2
      have hvr₁ : v.val ≠ r₁ := hvz ▸ z.prop
      have hv_mem : (⟨v.val, hvr₁⟩ : ({r₁}ᶜ : Set V)) ∈ (sideComp G hadjG.symm).supp := by
        have : (⟨v.val, hvr₁⟩ : ({r₁}ᶜ : Set V)) = z := Subtype.ext hvz.symm
        rwa [this]
      have hvc : v.val ≠ c := fun heq => by have := v.prop.1; rw [heq] at this; omega
      exact ⟨hvr₁, hv_mem, hvc, h⟩
    · rintro ⟨_, _, _, h⟩; exact h
  have hRHS : (∑ w : IH, halfTreeCount (H.induce {w.val}ᶜ) BG.toSimpleGraph rBG) =
      ∑ w : IH, ((if RootedIso BH.toSimpleGraph rBH BG.toSimpleGraph rBG then (1 : ℕ) else 0) +
        if fH w then 1 else 0) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    have hcard := (zz0m hH hadjH hMBH hMRH h2M hdegd w.prop.1 w.prop.2).2.1 BG.toSimpleGraph rBG
    rw [hcard]
    congr 1
    apply if_congr _ rfl rfl
    dsimp only [fH, RH, rRH]
    constructor
    · intro h
      obtain ⟨z, hz, hwz⟩ := w.prop.2
      have hwr₁ : w.val ≠ r'₁ := hwz ▸ z.prop
      have hw_mem : (⟨w.val, hwr₁⟩ : ({r'₁}ᶜ : Set W)) ∈ (sideComp H hadjH.symm).supp := by
        have : (⟨w.val, hwr₁⟩ : ({r'₁}ᶜ : Set W)) = z := Subtype.ext hwz.symm
        rwa [this]
      have hwd : w.val ≠ d := fun heq => by have := w.prop.1; rw [heq] at this; omega
      exact ⟨hwr₁, hw_mem, hwd, h⟩
    · rintro ⟨_, _, _, h⟩; exact h
  rw [hLHS, hRHS] at hsum_raw
  have hBiso : RootedIso BH.toSimpleGraph rBH BG.toSimpleGraph rBG :=
    zz0y hIGne (RootedIso BH.toSimpleGraph rBH BG.toSimpleGraph rBG)
      fG fH φ (fun v => by
        obtain ⟨hvy, hwy', hv_mem, hw_mem, hvx, hwx', hdel⟩ := hφ v
        constructor
        · rintro ⟨_, _, _, hr⟩; exact ⟨hwy', hw_mem, hwx', hdel.symm.trans hr⟩
        · rintro ⟨_, _, _, hr⟩; exact ⟨hvy, hv_mem, hvx, hdel.trans hr⟩) hsum_raw
  exact zz0n hG hH hadjG hadjH hRiso hBiso.symm

private theorem asymmetric_half_subcase_32 {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree)
    (σ : V ≃ W) (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hdeg : ∀ v : V, G.degree v = H.degree (σ v))
    {c r₁ : V} {d r'₁ : W} (hadjG : G.Adj c r₁) (hadjH : H.Adj d r'₁)
    {M : ℕ} (h3M : 3 ≤ M)
    (hMBG : Nat.card (sideComp G hadjG).supp = M)
    (hMRG : Nat.card (sideComp G hadjG.symm).supp = M + 1)
    (hMBH : Nat.card (sideComp H hadjH).supp = M)
    (hMRH : Nat.card (sideComp H hadjH.symm).supp = M + 1)
    (hdegc : 3 ≤ G.degree c) (hdegd : 3 ≤ H.degree d)
    (K₂ : (G.induce {c}ᶜ).ConnectedComponent) (hK₂ : Nat.card K₂.supp = M - 1)
    (L₂ : (H.induce {d}ᶜ).ConnectedComponent) (hL₂ : Nat.card L₂.supp = M - 1) :
    Nonempty (G ≃g H) := by
  have h2M : 2 ≤ M := by omega
  let BG := sideComp G hadjG
  let RG := sideComp G hadjG.symm
  let BH := sideComp H hadjH
  let RH := sideComp H hadjH.symm
  let rBG : BG.supp := ⟨⟨r₁, hadjG.ne'⟩, rfl⟩
  let rRG : RG.supp := ⟨⟨c, hadjG.ne⟩, rfl⟩
  let rBH : BH.supp := ⟨⟨r'₁, hadjH.ne'⟩, rfl⟩
  let rRH : RH.supp := ⟨⟨d, hadjH.ne⟩, rfl⟩
  obtain ⟨wG, hwG, hwGR, hwGr₁, hwG_mem, hwGc, hdegwG, hadjwG, hdelwG, ⟨vG0, hvG0, hvG0R, hvG0ne⟩, hdegOtherG⟩ :=
    asym_deg_three_structure hG hadjG hMBG hMRG h3M hdegc K₂ hK₂
  obtain ⟨wH, hwH, hwHR, hwHr₁, hwH_mem, hwHd, hdegwH, hadjwH, hdelwH, ⟨vH0, hvH0, hvH0R, hvH0ne⟩, hdegOtherH⟩ :=
    asym_deg_three_structure hH hadjH hMBH hMRH h3M hdegd L₂ hL₂
  have hallG : ∀ (v : V) (hv : G.degree v = 1),
      isBicentroidal (G.induce {v}ᶜ) → hasHalfTree (G.induce {v}ᶜ) BG.toSimpleGraph rBG := by
    intro v hv hbi
    have hvR : v ∈ branchSet RG := by
      by_contra hnotR
      have hvB : v ∈ branchSet BG := by
        have := zz05 hG hadjG; by_contra hnb; exact hnotR (this.symm ▸ hnb)
      exact (asym_leaf_in_B hG hadjG hMBG hMRG h2M hdegc hv hvB).1 hbi
    exact ((zz0m hG hadjG hMBG hMRG h2M hdegc hv hvR).2.2.1 BG.toSimpleGraph rBG).mpr
      (Or.inl (RootedIso.refl _ _))
  have hallH : ∀ (w : W) (hw : H.degree w = 1),
      isBicentroidal (H.induce {w}ᶜ) → hasHalfTree (H.induce {w}ᶜ) BG.toSimpleGraph rBG := by
    intro w hw hbi
    obtain ⟨v, rfl⟩ := σ.surjective w
    have hv : G.degree v = 1 := by rw [hdeg]; exact hw
    have hbiG : isBicentroidal (G.induce {v}ᶜ) := (isBicentroidal_iso (cards v).some).mpr hbi
    exact (hasHalfTree_iso (zz00 hG hv) (zz00 hH hw)
      (cards v).some BG.toSimpleGraph rBG).mp (hallG v hv hbiG)
  have hBiso : RootedIso BG.toSimpleGraph rBG BH.toSimpleGraph rBH := by
    have h1 := ((zz0m hH hadjH hMBH hMRH h2M hdegd hwH hwHR).2.2.1 BG.toSimpleGraph rBG).mp
      (hallH wH hwH (zz0m hH hadjH hMBH hMRH h2M hdegd hwH hwHR).1)
    have h2 := ((zz0m hH hadjH hMBH hMRH h2M hdegd hvH0 hvH0R).2.2.1 BG.toSimpleGraph rBG).mp
      (hallH vH0 hvH0 (zz0m hH hadjH hMBH hMRH h2M hdegd hvH0 hvH0R).1)
    rcases h1 with hB | hRw
    · exact hB.symm
    · rcases h2 with hB | hRv
      · exact hB.symm
      · exfalso
        have hdeg_eq := (hRw.trans hRv.symm).nat_card_neighborSet_root
        obtain ⟨_, _, _, hd2⟩ := hdegOtherH vH0 hvH0 hvH0R hvH0ne
        omega
  let RGw := RG.toSimpleGraph.induce {⟨⟨wG, hwGr₁⟩, hwG_mem⟩}ᶜ
  let rRGw : ({(⟨⟨wG, hwGr₁⟩, hwG_mem⟩ : RG.supp)}ᶜ : Set RG.supp) :=
    ⟨rRG, fun h => hwGc (congrArg (fun z : RG.supp => z.val.val) h.symm)⟩
  let RHw := RH.toSimpleGraph.induce {⟨⟨wH, hwHr₁⟩, hwH_mem⟩}ᶜ
  let rRHw : ({(⟨⟨wH, hwHr₁⟩, hwH_mem⟩ : RH.supp)}ᶜ : Set RH.supp) :=
    ⟨rRH, fun h => hwHd (congrArg (fun z : RH.supp => z.val.val) h.symm)⟩
  have hotherG : hasOtherHalfOfDegOne (G.induce {wG}ᶜ) BG.toSimpleGraph rBG RGw rRGw :=
    ((zz0m hG hadjG hMBG hMRG h2M hdegc hwG hwGR).2.2.2
      BG.toSimpleGraph rBG RGw rRGw).mpr (Or.inl ⟨RootedIso.refl _ _, hdelwG, RootedIso.refl _ _⟩)
  have hbiG_w : isBicentroidal (G.induce {wG}ᶜ) :=
    (zz0m hG hadjG hMBG hMRG h2M hdegc hwG hwGR).1
  have hw_im : H.degree (σ wG) = 1 := by rw [← hdeg]; exact hwG
  have hbiH_im : isBicentroidal (H.induce {σ wG}ᶜ) :=
    (isBicentroidal_iso (cards wG).some).mp hbiG_w
  have hotherH_im : hasOtherHalfOfDegOne (H.induce {σ wG}ᶜ) BG.toSimpleGraph rBG RGw rRGw :=
    (hasOtherHalfOfDegOne_iso (zz00 hG hwG) (zz00 hH hw_im)
      (cards wG).some BG.toSimpleGraph rBG RGw rRGw).mp hotherG
  have himR : σ wG ∈ branchSet RH := by
    by_contra hnotR
    have himB : σ wG ∈ branchSet BH := by
      have := zz05 hH hadjH; by_contra hnb; exact hnotR (this.symm ▸ hnb)
    exact (asym_leaf_in_B hH hadjH hMBH hMRH h2M hdegd hw_im himB).1 hbiH_im
  have him_eq : σ wG = wH := by
    by_contra hne
    rcases ((zz0m hH hadjH hMBH hMRH h2M hdegd hw_im himR).2.2.2
        BG.toSimpleGraph rBG RGw rRGw).mp hotherH_im with ⟨_, hdeg1, _⟩ | ⟨hRvB, hdegB1, _⟩
    · obtain ⟨_, _, _, hd2⟩ := hdegOtherH (σ wG) hw_im himR hne
      omega
    · obtain ⟨_, _, _, hd2⟩ := hdegOtherH (σ wG) hw_im himR hne
      have hdeg_eq := (hRvB.trans hBiso).nat_card_neighborSet_root
      dsimp only [BH, rBH] at hdeg_eq
      omega
  have hotherH_w : hasOtherHalfOfDegOne (H.induce {wH}ᶜ) BG.toSimpleGraph rBG RGw rRGw := by
    rw [← him_eq]; exact hotherH_im
  have hRw_iso : RootedIso RGw rRGw RHw rRHw := by
    rcases ((zz0m hH hadjH hMBH hMRH h2M hdegd hwH hwHR).2.2.2
        BG.toSimpleGraph rBG RGw rRGw).mp hotherH_w with ⟨_, _, hiso⟩ | ⟨h1, _, h2⟩
    · exact hiso.symm
    · exact (h1.trans (hBiso.trans h2)).symm
  have hRiso : RootedIso RG.toSimpleGraph rRG RH.toSimpleGraph rRH :=
    rootedIso_add_leaf_at_root hdegwG hdegwH hadjwG hadjwH hRw_iso
  exact zz0n hG hH hadjG hadjH hRiso hBiso

theorem asymmetric_half_reconstruct {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hn : 3 ≤ Fintype.card V) (hG : G.IsTree) (hH : H.IsTree)
    (σ : V ≃ W) (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (c : V) (hdegc : 3 ≤ G.degree c)
    (K₁ : (G.induce {c}ᶜ).ConnectedComponent) (hK₁ : 2 * Nat.card K₁.supp = Fintype.card V - 1) :
    Nonempty (G ≃g H) := by
  obtain ⟨_, hdeg⟩ := deck_edges_degree hn G H σ cards
  have hcardVW : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  let d : W := σ c
  have hdegd : 3 ≤ H.degree d := by rw [← hdeg c]; exact hdegc
  let M : ℕ := Nat.card K₁.supp
  have h2M_eq : 2 * M = Fintype.card V - 1 := hK₁
  have h2M : 2 ≤ M := by
    have := G.degree_lt_card_verts c
    omega
  obtain ⟨ec⟩ := cards c
  obtain ⟨p, hp_card, hp_iso⟩ := card_comp_equiv_of_iso ec
  by_cases hM2 : M = 2
  · have hcard5 : Fintype.card V = 5 := by omega
    have hle2 (K : (G.induce {c}ᶜ).ConnectedComponent) : Nat.card K.supp ≤ 2 := by
      by_cases hK : K = K₁
      · rw [hK]; exact hM2.le
      · have hlt := zz15 hG hdegc K₁ K hK
        omega
    refine iso_of_branch_equiv hG hH c d p fun K => ?_
    obtain ⟨eK⟩ := hp_iso K
    exact rootedIso_of_card_le_two K.connected_toSimpleGraph (p K).connected_toSimpleGraph
      (Nat.card_congr eK.toEquiv) (hle2 K) (branchRoot hG c K) (branchRoot hH d (p K))
  · have h3M : 3 ≤ M := by omega
    let r₁ : V := (branchRoot hG c K₁).val.val
    have hadjG : G.Adj c r₁ := zz07 hG c K₁
    have hK₁_eq : sideComp G hadjG = K₁ := (branchRoot hG c K₁).prop
    have hMBG : Nat.card (sideComp G hadjG).supp = M := by rw [hK₁_eq]
    have hMRG : Nat.card (sideComp G hadjG.symm).supp = M + 1 := by
      have := zz0c hG hadjG
      rw [Nat.card_eq_fintype_card (α := V), hMBG] at this
      omega
    let L₁ := p K₁
    have hL₁_card : Nat.card L₁.supp = M := hp_card K₁
    let r'₁ : W := (branchRoot hH d L₁).val.val
    have hadjH : H.Adj d r'₁ := zz07 hH d L₁
    have hL₁_eq : sideComp H hadjH = L₁ := (branchRoot hH d L₁).prop
    have hMBH : Nat.card (sideComp H hadjH).supp = M := by rw [hL₁_eq]; exact hL₁_card
    have hMRH : Nat.card (sideComp H hadjH.symm).supp = M + 1 := by
      have := zz0c hH hadjH
      rw [Nat.card_eq_fintype_card (α := W), ← hcardVW, hMBH] at this
      omega
    by_cases hex : ∃ K : (G.induce {c}ᶜ).ConnectedComponent, Nat.card K.supp = M - 1
    · obtain ⟨K₂, hK₂⟩ := hex
      exact asymmetric_half_subcase_32 hG hH σ cards hdeg hadjG hadjH h3M
        hMBG hMRG hMBH hMRH hdegc hdegd K₂ hK₂ (p K₂) ((hp_card K₂).trans hK₂)
    · push Not at hex
      have hnoH : ∀ L : (H.induce {d}ᶜ).ConnectedComponent, Nat.card L.supp ≠ M - 1 := by
        intro L hL
        obtain ⟨K, rfl⟩ := p.surjective L
        rw [hp_card] at hL
        exact hex K hL
      exact asymmetric_half_subcase_31 hG hH σ cards hdeg hadjG hadjH h2M
        hMBG hMRG hMBH hMRH hdegc hdegd hex hnoH

end KellyTree


namespace KellyTree

open SimpleGraph ReconstructionConjecture
open scoped BigOperators Classical

private theorem nat_card_compl_singleton {U : Type*} [Finite U] (x : U) :
    Nat.card ({x}ᶜ : Set U) = Nat.card U - 1 := by
  let : Fintype U := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({x} : Set U),
    Nat.card_eq_fintype_card]

private def symRootNeighbor {V : Type} {G : SimpleGraph V} {c r₁ r₂ : V}
    (hadj1 : G.Adj c r₁) (hadj2 : G.Adj c r₂) (hrne : r₁ ≠ r₂) :
    ({(⟨⟨c, hadj2.ne⟩, rfl⟩ : (sideComp G hadj2.symm).supp)}ᶜ :
      Set (sideComp G hadj2.symm).supp) :=
  ⟨⟨⟨r₁, hrne⟩, (sideComp G hadj2.symm).mem_supp_of_adj_mem_supp rfl hadj1⟩,
    fun h => hadj1.ne' (congrArg (fun z : (sideComp G hadj2.symm).supp => z.val.val) h)⟩

private theorem zz0o {V : Type} {G : SimpleGraph V} (hG : G.IsTree)
    {c r₁ r₂ : V} (hadj1 : G.Adj c r₁) (hadj2 : G.Adj c r₂) (hrne : r₁ ≠ r₂) :
    sideComp G hadj1 ≠ sideComp G hadj2 := by
  intro heq
  have h1 : (⟨r₁, hadj1.ne'⟩ : ({c}ᶜ : Set V)) ∈ (sideComp G hadj2).supp := heq
  have huniq := (zz0w hG c (sideComp G hadj2)).unique ⟨h1, hadj1⟩ ⟨rfl, hadj2⟩
  exact hrne (congrArg Subtype.val huniq)

private theorem zz0i {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {c r₁ r₂ : V}
    (hadj1 : G.Adj c r₁) (hadj2 : G.Adj c r₂) (hrne : r₁ ≠ r₂) (hdegc : G.degree c = 2) :
    RootedIso
      ((sideComp G hadj2.symm).toSimpleGraph.induce {⟨⟨c, hadj2.ne⟩, rfl⟩}ᶜ)
      (symRootNeighbor hadj1 hadj2 hrne)
      (sideComp G hadj1).toSimpleGraph ⟨⟨r₁, hadj1.ne'⟩, rfl⟩ := by
  let S₁ := sideComp G hadj2.symm
  let rS₁ : S₁.supp := ⟨⟨c, hadj2.ne⟩, rfl⟩
  let B₁ := sideComp G hadj1
  let B₂ := sideComp G hadj2
  have hBne : B₁ ≠ B₂ := zz0o hG hadj1 hadj2 hrne
  obtain ⟨K₂, hK₂ne, hKall, _⟩ := zz0h hG hdegc B₂
  have hK₂eq : K₂ = B₁ := by
    rcases hKall B₁ with h | h
    · exact (hBne h).elim
    · exact h.symm
  subst hK₂eq
  have hmem_B1 (x : ({rS₁}ᶜ : Set S₁.supp)) :
      ∃ hxc : x.val.val.val ≠ c, (⟨x.val.val.val, hxc⟩ : ({c}ᶜ : Set V)) ∈ B₁.supp := by
    have hxc : x.val.val.val ≠ c := fun h =>
      x.prop (Subtype.ext (Subtype.ext h))
    refine ⟨hxc, ?_⟩
    have hnotB2 : (G.induce {c}ᶜ).connectedComponentMk ⟨x.val.val.val, hxc⟩ ≠ B₂ := by
      intro heq
      have hx2 : x.val.val.val ∈ branchSet B₂ := ⟨⟨x.val.val.val, hxc⟩, heq, rfl⟩
      have hx1 : x.val.val.val ∈ branchSet S₁ := ⟨x.val.val, x.val.prop, rfl⟩
      rw [zz05 hG hadj2] at hx1
      exact hx1 hx2
    rcases hKall ((G.induce {c}ᶜ).connectedComponentMk ⟨x.val.val.val, hxc⟩) with h | h
    · exact (hnotB2 h).elim
    · exact h
  have hmem_S1 (y : B₁.supp) :
      ∃ hyr2 : y.val.val ≠ r₂, (⟨y.val.val, hyr2⟩ : ({r₂}ᶜ : Set V)) ∈ S₁.supp := by
    have hyS1 : y.val.val ∈ branchSet S₁ := by
      rw [zz05 hG hadj2]
      rintro ⟨z, hz, hzy⟩
      have hz' : z = y.val := Subtype.ext hzy
      exact hBne (y.prop.symm.trans (hz' ▸ hz))
    obtain ⟨z, hz, hzy⟩ := hyS1
    have hyr2 : y.val.val ≠ r₂ := hzy ▸ z.prop
    refine ⟨hyr2, ?_⟩
    have : (⟨y.val.val, hyr2⟩ : ({r₂}ᶜ : Set V)) = z := Subtype.ext hzy.symm
    rwa [this]
  let e : (S₁.toSimpleGraph.induce {rS₁}ᶜ) ≃g B₁.toSimpleGraph :=
    { toEquiv :=
        { toFun := fun x => ⟨⟨x.val.val.val, (hmem_B1 x).1⟩, (hmem_B1 x).2⟩
          invFun := fun y =>
            ⟨⟨⟨y.val.val, (hmem_S1 y).1⟩, (hmem_S1 y).2⟩,
              fun h => y.val.prop (congrArg (fun z : S₁.supp => z.val.val) h)⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))
          right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
      map_rel_iff' := Iff.rfl }
  exact ⟨e, Subtype.ext (Subtype.ext rfl)⟩

private theorem zz04 {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {c r₁ r₂ v : V}
    (hadj1 : G.Adj c r₁) (hadj2 : G.Adj c r₂) (hrne : r₁ ≠ r₂)
    (hdegc : G.degree c = 2)
    {M : ℕ} (hMB1 : Nat.card (sideComp G hadj1).supp = M)
    (hMB2 : Nat.card (sideComp G hadj2).supp = M) (h2M : 2 ≤ M)
    (hv : G.degree v = 1) (hvS1 : v ∈ branchSet (sideComp G hadj2.symm)) :
    let S₁ := sideComp G hadj2.symm
    let rS₁ : S₁.supp := ⟨⟨c, hadj2.ne⟩, rfl⟩
    let S₂ := sideComp G hadj1.symm
    let rS₂ : S₂.supp := ⟨⟨c, hadj1.ne⟩, rfl⟩
    let S₂' := S₂.toSimpleGraph.induce {rS₂}ᶜ
    let u₂ := symRootNeighbor hadj2 hadj1 hrne.symm
    let G' := G.induce {v}ᶜ
    have hvc : v ≠ c := fun h => by rw [h] at hv; omega
    have hvr₂ : v ≠ r₂ := by obtain ⟨z, _, hzv⟩ := hvS1; rw [← hzv]; exact z.prop
    have hv_mem : (⟨v, hvr₂⟩ : ({r₂}ᶜ : Set V)) ∈ S₁.supp := by
      obtain ⟨z, hz, hzv⟩ := hvS1
      have : (⟨v, hvr₂⟩ : ({r₂}ᶜ : Set V)) = z := Subtype.ext hzv.symm
      rwa [this]
    let S₁v := S₁.toSimpleGraph.induce {⟨⟨v, hvr₂⟩, hv_mem⟩}ᶜ
    let rS₁v : ({(⟨⟨v, hvr₂⟩, hv_mem⟩ : S₁.supp)}ᶜ : Set S₁.supp) :=
      ⟨rS₁, fun h => hvc (congrArg (fun z : S₁.supp => z.val.val) h.symm)⟩
    (∀ {U : Type} (F : SimpleGraph U) (r : U),
      halfTreeCount G' F r =
        (if RootedIso S₂' u₂ F r then 1 else 0) +
        (if RootedIso S₁v rS₁v F r then 1 else 0)) ∧
    (∀ h : ℕ, hasHalfTreeStem G' h ↔ stemLen S₂' u₂ = h ∨ stemLen S₁v rS₁v = h) ∧
    (∀ {U : Type} (h : ℕ) (F : SimpleGraph U) (r : U),
      hasHalfTreeStemIso G' h F r ↔
        (stemLen S₂' u₂ = h ∧ RootedIso S₂' u₂ F r) ∨
        (stemLen S₁v rS₁v = h ∧ RootedIso S₁v rS₁v F r)) := by
  intro S₁ rS₁ S₂ rS₂ S₂' u₂ G' hvc hvr₂ hv_mem S₁v rS₁v
  let hG' := zz00 hG hv
  have hBne : sideComp G hadj1 ≠ sideComp G hadj2 := zz0o hG hadj1 hadj2 hrne
  obtain ⟨K₂, _, hKall, hKsum⟩ := zz0h hG hdegc (sideComp G hadj1)
  have hK₂eq : K₂ = sideComp G hadj2 := by
    rcases hKall (sideComp G hadj2) with h | h
    · exact (hBne h.symm).elim
    · exact h.symm
  rw [hK₂eq, hMB1, hMB2] at hKsum
  have hcardV : Fintype.card V = 2 * M + 1 := by omega
  have hcardG' : Fintype.card ({v}ᶜ : Set V) = 2 * M := by
    rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set V), hcardV]; omega
  let c_v : ({v}ᶜ : Set V) := ⟨c, hvc.symm⟩
  let r₂_v : ({v}ᶜ : Set V) := ⟨r₂, hvr₂.symm⟩
  have hadj2' : G'.Adj c_v r₂_v := hadj2
  obtain ⟨hB2_iso, hS1v_iso⟩ := delete_leaf_edge_sides hG hadj2 hv hvc hvr₂ hv_mem
  have hS2'_iso : RootedIso S₂' u₂ (sideComp G hadj2).toSimpleGraph ⟨⟨r₂, hadj2.ne'⟩, rfl⟩ :=
    zz0i hG hadj2 hadj1 hrne.symm hdegc
  have h1_iso : RootedIso (sideComp G' hadj2').toSimpleGraph ⟨⟨r₂_v, hadj2'.ne'⟩, rfl⟩ S₂' u₂ :=
    hB2_iso.trans hS2'_iso.symm
  have hB2_card : Nat.card (sideComp G' hadj2').supp = M := hB2_iso.nat_card_eq.trans hMB2
  let p₁ : G'.Dart := ⟨(c_v, r₂_v), hadj2'⟩
  have hp₁ : halfDart G' p₁ := by
    unfold halfDart
    rw [Nat.card_eq_fintype_card (α := ({v}ᶜ : Set V)), hcardG']
    change 2 * Nat.card (sideComp G' hadj2').supp = 2 * M
    rw [hB2_card]
  obtain ⟨hc_v, hr₂_v⟩ := centroid_of_halfDart hG' hp₁
  obtain ⟨_, _, hdarts⟩ := bicentroid_unique_pair hG' hadj2'.ne' hc_v hr₂_v
  have hst1 : stemLen (sideComp G' hadj2').toSimpleGraph ⟨⟨r₂_v, hadj2'.ne'⟩, rfl⟩ =
      stemLen S₂' u₂ :=
    stemLen_congr (sideComp G' hadj2').connected_toSimpleGraph h1_iso
  have hst2 : stemLen (sideComp G' hadj2'.symm).toSimpleGraph ⟨⟨c_v, hadj2'.ne⟩, rfl⟩ =
      stemLen S₁v rS₁v :=
    stemLen_congr (sideComp G' hadj2'.symm).connected_toSimpleGraph hS1v_iso
  refine ⟨?_, ?_, ?_⟩
  · intro U F r
    rw [halfTreeCount_eq hG' hadj2' hc_v hr₂_v F r]
    congr 1
    · exact if_congr ⟨fun h => h1_iso.symm.trans h, fun h => h1_iso.trans h⟩ rfl rfl
    · exact if_congr ⟨fun h => hS1v_iso.symm.trans h, fun h => hS1v_iso.trans h⟩ rfl rfl
  · intro h
    constructor
    · rintro ⟨q, hqh, hqst⟩
      rcases (hdarts q).mp hqh with ⟨hf, hs⟩ | ⟨hf, hs⟩
      · have hqe : q = p₁ := Dart.ext _ _ (Prod.ext hf hs)
        subst hqe; exact Or.inl (hst1.symm.trans hqst)
      · have hqe : q = p₁.symm := Dart.ext _ _ (Prod.ext hf hs)
        subst hqe; exact Or.inr (hst2.symm.trans hqst)
    · rintro (h1 | h2)
      · exact ⟨p₁, hp₁, hst1.trans h1⟩
      · exact ⟨p₁.symm, (hdarts p₁.symm).mpr (Or.inr ⟨rfl, rfl⟩), hst2.trans h2⟩
  · intro U h F r
    constructor
    · rintro ⟨q, hqh, hqst, hqiso⟩
      rcases (hdarts q).mp hqh with ⟨hf, hs⟩ | ⟨hf, hs⟩
      · have hqe : q = p₁ := Dart.ext _ _ (Prod.ext hf hs)
        subst hqe; exact Or.inl ⟨hst1.symm.trans hqst, h1_iso.symm.trans hqiso⟩
      · have hqe : q = p₁.symm := Dart.ext _ _ (Prod.ext hf hs)
        subst hqe; exact Or.inr ⟨hst2.symm.trans hqst, hS1v_iso.symm.trans hqiso⟩
    · rintro (⟨h1, hiso⟩ | ⟨h2, hiso⟩)
      · exact ⟨p₁, hp₁, hst1.trans h1, h1_iso.trans hiso⟩
      · exact ⟨p₁.symm, (hdarts p₁.symm).mpr (Or.inr ⟨rfl, rfl⟩), hst2.trans h2, hS1v_iso.trans hiso⟩

private theorem symmetric_half_ordered {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree)
    (σ : V ≃ W) (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hdeg : ∀ v : V, G.degree v = H.degree (σ v))
    {c r₁ r₂ : V} {d r'₁ r'₂ : W}
    (hadjG1 : G.Adj c r₁) (hadjG2 : G.Adj c r₂) (hrneG : r₁ ≠ r₂)
    (hadjH1 : H.Adj d r'₁) (hadjH2 : H.Adj d r'₂) (hrneH : r'₁ ≠ r'₂)
    (hdegc : G.degree c = 2) (hdegd : H.degree d = 2)
    {M : ℕ} (h3M : 3 ≤ M)
    (hMB1G : Nat.card (sideComp G hadjG1).supp = M)
    (hMB2G : Nat.card (sideComp G hadjG2).supp = M)
    (hMB1H : Nat.card (sideComp H hadjH1).supp = M)
    (hMB2H : Nat.card (sideComp H hadjH2).supp = M)
    (hleG : stemLen ((sideComp G hadjG2.symm).toSimpleGraph.induce {⟨⟨c, hadjG2.ne⟩, rfl⟩}ᶜ)
              (symRootNeighbor hadjG1 hadjG2 hrneG) ≤
            stemLen ((sideComp G hadjG1.symm).toSimpleGraph.induce {⟨⟨c, hadjG1.ne⟩, rfl⟩}ᶜ)
              (symRootNeighbor hadjG2 hadjG1 hrneG.symm))
    (hltG : stemLen ((sideComp G hadjG2.symm).toSimpleGraph.induce {⟨⟨c, hadjG2.ne⟩, rfl⟩}ᶜ)
              (symRootNeighbor hadjG1 hadjG2 hrneG) < M)
    (hleH : stemLen ((sideComp H hadjH2.symm).toSimpleGraph.induce {⟨⟨d, hadjH2.ne⟩, rfl⟩}ᶜ)
              (symRootNeighbor hadjH1 hadjH2 hrneH) ≤
            stemLen ((sideComp H hadjH1.symm).toSimpleGraph.induce {⟨⟨d, hadjH1.ne⟩, rfl⟩}ᶜ)
              (symRootNeighbor hadjH2 hadjH1 hrneH.symm))
    (hltH : stemLen ((sideComp H hadjH2.symm).toSimpleGraph.induce {⟨⟨d, hadjH2.ne⟩, rfl⟩}ᶜ)
              (symRootNeighbor hadjH1 hadjH2 hrneH) < M) :
    Nonempty (G ≃g H) := by
  have h2M : 2 ≤ M := by omega
  let S1G := sideComp G hadjG2.symm
  let S2G := sideComp G hadjG1.symm
  let S1H := sideComp H hadjH2.symm
  let S2H := sideComp H hadjH1.symm
  let r1G : S1G.supp := ⟨⟨c, hadjG2.ne⟩, rfl⟩
  let r2G : S2G.supp := ⟨⟨c, hadjG1.ne⟩, rfl⟩
  let r1H : S1H.supp := ⟨⟨d, hadjH2.ne⟩, rfl⟩
  let r2H : S2H.supp := ⟨⟨d, hadjH1.ne⟩, rfl⟩
  let u1G := symRootNeighbor hadjG1 hadjG2 hrneG
  let u2G := symRootNeighbor hadjG2 hadjG1 hrneG.symm
  let u1H := symRootNeighbor hadjH1 hadjH2 hrneH
  let u2H := symRootNeighbor hadjH2 hadjH1 hrneH.symm
  have hu1G : S1G.toSimpleGraph.Adj r1G u1G.val := hadjG1
  have hu2G : S2G.toSimpleGraph.Adj r2G u2G.val := hadjG2
  have hu1H : S1H.toSimpleGraph.Adj r1H u1H.val := hadjH1
  have hu2H : S2H.toSimpleGraph.Adj r2H u2H.val := hadjH2
  have hcardV : Fintype.card V = 2 * M + 1 := by
    obtain ⟨K₂, _, hKall, hKsum⟩ := zz0h hG hdegc (sideComp G hadjG1)
    have hK₂eq : K₂ = sideComp G hadjG2 := by
      rcases hKall (sideComp G hadjG2) with h | h
      · exact ((zz0o hG hadjG1 hadjG2 hrneG) h.symm).elim
      · exact h.symm
    rw [hK₂eq, hMB1G, hMB2G] at hKsum; omega
  have hcardW : Fintype.card W = 2 * M + 1 := (Fintype.card_congr σ).symm.trans hcardV
  have hMS1G : Nat.card S1G.supp = M + 1 := by
    have := zz0c hG hadjG2
    rw [Nat.card_eq_fintype_card (α := V), hcardV, hMB2G] at this
    change Nat.card (sideComp G hadjG2.symm).supp = M + 1; omega
  have hMS2G : Nat.card S2G.supp = M + 1 := by
    have := zz0c hG hadjG1
    rw [Nat.card_eq_fintype_card (α := V), hcardV, hMB1G] at this
    change Nat.card (sideComp G hadjG1.symm).supp = M + 1; omega
  have hMS1H : Nat.card S1H.supp = M + 1 := by
    have := zz0c hH hadjH2
    rw [Nat.card_eq_fintype_card (α := W), hcardW, hMB2H] at this
    change Nat.card (sideComp H hadjH2.symm).supp = M + 1; omega
  have hMS2H : Nat.card S2H.supp = M + 1 := by
    have := zz0c hH hadjH1
    rw [Nat.card_eq_fintype_card (α := W), hcardW, hMB1H] at this
    change Nat.card (sideComp H hadjH1.symm).supp = M + 1; omega
  have hdegS1G : S1G.toSimpleGraph.degree r1G = 1 := by
    rw [show S1G.toSimpleGraph.degree r1G = G.degree c - 1 from zz0b hG hadjG2.symm]; omega
  have hdegS2G : S2G.toSimpleGraph.degree r2G = 1 := by
    rw [show S2G.toSimpleGraph.degree r2G = G.degree c - 1 from zz0b hG hadjG1.symm]; omega
  have hdegS1H : S1H.toSimpleGraph.degree r1H = 1 := by
    rw [show S1H.toSimpleGraph.degree r1H = H.degree d - 1 from zz0b hH hadjH2.symm]; omega
  have hdegS2H : S2H.toSimpleGraph.degree r2H = 1 := by
    rw [show S2H.toSimpleGraph.degree r2H = H.degree d - 1 from zz0b hH hadjH1.symm]; omega
  let S1G' := S1G.toSimpleGraph.induce {r1G}ᶜ
  let S2G' := S2G.toSimpleGraph.induce {r2G}ᶜ
  let S1H' := S1H.toSimpleGraph.induce {r1H}ᶜ
  let S2H' := S2H.toSimpleGraph.induce {r2H}ᶜ
  let h0G := stemLen S1G' u1G
  let h0H := stemLen S1H' u1H
  have hleaf_complG (v : V) (hv : G.degree v = 1) (hnot : v ∉ branchSet S1G) : v ∈ branchSet S2G := by
    have hvB2 : v ∈ branchSet (sideComp G hadjG2) := by
      have := zz05 hG hadjG2; by_contra hnb; exact hnot (this.symm ▸ hnb)
    rw [zz05 hG hadjG1]
    rintro ⟨z, hz, hzv⟩
    obtain ⟨w, hw, hvw⟩ := hvB2
    have hzw : z = w := Subtype.ext (hzv.trans hvw.symm)
    exact zz0o hG hadjG1 hadjG2 hrneG (hz.symm.trans (hzw ▸ hw))
  have hleaf_complH (w : W) (hw : H.degree w = 1) (hnot : w ∉ branchSet S1H) : w ∈ branchSet S2H := by
    have hwB2 : w ∈ branchSet (sideComp H hadjH2) := by
      have := zz05 hH hadjH2; by_contra hnb; exact hnot (this.symm ▸ hnb)
    rw [zz05 hH hadjH1]
    rintro ⟨z, hz, hzw⟩
    obtain ⟨u, hu, hwu⟩ := hwB2
    have hzu : z = u := Subtype.ext (hzw.trans hwu.symm)
    exact zz0o hH hadjH1 hadjH2 hrneH (hz.symm.trans (hzu ▸ hu))
  have hgt_del1G (v : V) (hv : G.degree v = 1) (hv1 : v ∈ branchSet S1G) :
      ∃ (hvr2 : v ≠ r₂) (hv_mem : (⟨v, hvr2⟩ : ({r₂}ᶜ : Set V)) ∈ (sideComp G hadjG2.symm).supp) (hvc : v ≠ c),
        h0G < stemLen ((sideComp G hadjG2.symm).toSimpleGraph.induce {⟨⟨v, hvr2⟩, hv_mem⟩}ᶜ)
          ⟨⟨⟨c, hadjG2.ne⟩, rfl⟩, fun h => hvc (congrArg (fun z : (sideComp G hadjG2.symm).supp => z.val.val) h.symm)⟩ := by
    obtain ⟨z, hz, hvz⟩ := hv1
    have hvr2 : v ≠ r₂ := hvz ▸ z.prop
    have hv_mem : (⟨v, hvr2⟩ : ({r₂}ᶜ : Set V)) ∈ S1G.supp := by
      have : (⟨v, hvr2⟩ : ({r₂}ᶜ : Set V)) = z := Subtype.ext hvz.symm
      rwa [this]
    have hvc : v ≠ c := fun heq => by rw [heq] at hv; omega
    refine ⟨hvr2, hv_mem, hvc, ?_⟩
    have hvne : (⟨⟨v, hvr2⟩, hv_mem⟩ : S1G.supp) ≠ r1G := fun h =>
      hvc (congrArg (fun z : S1G.supp => z.val.val) h)
    have hvdeg : Nat.card (S1G.toSimpleGraph.neighborSet ⟨⟨v, hvr2⟩, hv_mem⟩) = 1 := by
      rw [zz02]
      have hbr := zz0a hG r₂ S1G ⟨⟨v, hvr2⟩, hv_mem⟩
      rw [zz03 hG hadjG2.symm, if_neg hvne, Nat.sub_zero] at hbr
      exact hbr.trans hv
    have hrdeg : Nat.card (S1G.toSimpleGraph.neighborSet r1G) = 1 := by
      rw [zz02]; exact hdegS1G
    have hst := (zz0e (U := S1G.supp) (zz09 hG r₂ S1G)
      (by omega) hrdeg hvdeg hvne hu1G).1
    have hcard_c : Nat.card ({r1G}ᶜ : Set S1G.supp) = M := by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({r1G} : Set S1G.supp),
        ← Nat.card_eq_fintype_card, hMS1G]; omega
    exact hst (by rw [hcard_c]; exact hltG)
  have hgt_del2G (v : V) (hv : G.degree v = 1) (hv2 : v ∈ branchSet S2G) :
      ∃ (hvr1 : v ≠ r₁) (hv_mem : (⟨v, hvr1⟩ : ({r₁}ᶜ : Set V)) ∈ (sideComp G hadjG1.symm).supp) (hvc : v ≠ c),
        h0G < stemLen ((sideComp G hadjG1.symm).toSimpleGraph.induce {⟨⟨v, hvr1⟩, hv_mem⟩}ᶜ)
          ⟨⟨⟨c, hadjG1.ne⟩, rfl⟩, fun h => hvc (congrArg (fun z : (sideComp G hadjG1.symm).supp => z.val.val) h.symm)⟩ := by
    obtain ⟨z, hz, hvz⟩ := hv2
    have hvr1 : v ≠ r₁ := hvz ▸ z.prop
    have hv_mem : (⟨v, hvr1⟩ : ({r₁}ᶜ : Set V)) ∈ S2G.supp := by
      have : (⟨v, hvr1⟩ : ({r₁}ᶜ : Set V)) = z := Subtype.ext hvz.symm
      rwa [this]
    have hvc : v ≠ c := fun heq => by rw [heq] at hv; omega
    refine ⟨hvr1, hv_mem, hvc, ?_⟩
    have hvne : (⟨⟨v, hvr1⟩, hv_mem⟩ : S2G.supp) ≠ r2G := fun h =>
      hvc (congrArg (fun z : S2G.supp => z.val.val) h)
    have hvdeg : Nat.card (S2G.toSimpleGraph.neighborSet ⟨⟨v, hvr1⟩, hv_mem⟩) = 1 := by
      rw [zz02]
      have hbr := zz0a hG r₁ S2G ⟨⟨v, hvr1⟩, hv_mem⟩
      rw [zz03 hG hadjG1.symm, if_neg hvne, Nat.sub_zero] at hbr
      exact hbr.trans hv
    have hrdeg : Nat.card (S2G.toSimpleGraph.neighborSet r2G) = 1 := by
      rw [zz02]; exact hdegS2G
    have hst := zz0e (U := S2G.supp) (zz09 hG r₁ S2G)
      (by omega) hrdeg hvdeg hvne hu2G
    have hcard_c : Nat.card ({r2G}ᶜ : Set S2G.supp) = M := by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({r2G} : Set S2G.supp),
        ← Nat.card_eq_fintype_card, hMS2G]; omega
    have hconn : S2G'.Connected :=
      (zz09 hG r₁ S2G).connected.induce_compl_singleton_of_degree_eq_one hdegS2G
    by_cases hBl : stemLen S2G' u2G < M
    · exact hleG.trans_lt (hst.1 (by rw [hcard_c]; exact hBl))
    · have hBeq : stemLen S2G' u2G = Nat.card ({r2G}ᶜ : Set S2G.supp) := by
        have := zz0s hconn u2G; omega
      have hst2 : stemLen (S2G.toSimpleGraph.induce {⟨⟨v, hvr1⟩, hv_mem⟩}ᶜ)
          ⟨r2G, fun h => hvc (congrArg (fun z : S2G.supp => z.val.val) h.symm)⟩ =
          Nat.card ({r2G}ᶜ : Set S2G.supp) := hst.2 hBeq
      rw [hst2, hcard_c]; exact hltG
  have hgt_del1H (w : W) (hw : H.degree w = 1) (hw1 : w ∈ branchSet S1H) :
      ∃ (hwr2 : w ≠ r'₂) (hw_mem : (⟨w, hwr2⟩ : ({r'₂}ᶜ : Set W)) ∈ (sideComp H hadjH2.symm).supp) (hwd : w ≠ d),
        h0H < stemLen ((sideComp H hadjH2.symm).toSimpleGraph.induce {⟨⟨w, hwr2⟩, hw_mem⟩}ᶜ)
          ⟨⟨⟨d, hadjH2.ne⟩, rfl⟩, fun h => hwd (congrArg (fun z : (sideComp H hadjH2.symm).supp => z.val.val) h.symm)⟩ := by
    obtain ⟨z, hz, hwz⟩ := hw1
    have hwr2 : w ≠ r'₂ := hwz ▸ z.prop
    have hw_mem : (⟨w, hwr2⟩ : ({r'₂}ᶜ : Set W)) ∈ S1H.supp := by
      have : (⟨w, hwr2⟩ : ({r'₂}ᶜ : Set W)) = z := Subtype.ext hwz.symm
      rwa [this]
    have hwd : w ≠ d := fun heq => by rw [heq] at hw; omega
    refine ⟨hwr2, hw_mem, hwd, ?_⟩
    have hwne : (⟨⟨w, hwr2⟩, hw_mem⟩ : S1H.supp) ≠ r1H := fun h =>
      hwd (congrArg (fun z : S1H.supp => z.val.val) h)
    have hwdeg : Nat.card (S1H.toSimpleGraph.neighborSet ⟨⟨w, hwr2⟩, hw_mem⟩) = 1 := by
      rw [zz02]
      have hbr := zz0a hH r'₂ S1H ⟨⟨w, hwr2⟩, hw_mem⟩
      rw [zz03 hH hadjH2.symm, if_neg hwne, Nat.sub_zero] at hbr
      exact hbr.trans hw
    have hrdeg : Nat.card (S1H.toSimpleGraph.neighborSet r1H) = 1 := by
      rw [zz02]; exact hdegS1H
    have hst := (zz0e (U := S1H.supp) (zz09 hH r'₂ S1H)
      (by omega) hrdeg hwdeg hwne hu1H).1
    have hcard_c : Nat.card ({r1H}ᶜ : Set S1H.supp) = M := by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({r1H} : Set S1H.supp),
        ← Nat.card_eq_fintype_card, hMS1H]; omega
    exact hst (by rw [hcard_c]; exact hltH)
  have hgt_del2H (w : W) (hw : H.degree w = 1) (hw2 : w ∈ branchSet S2H) :
      ∃ (hwr1 : w ≠ r'₁) (hw_mem : (⟨w, hwr1⟩ : ({r'₁}ᶜ : Set W)) ∈ (sideComp H hadjH1.symm).supp) (hwd : w ≠ d),
        h0H < stemLen ((sideComp H hadjH1.symm).toSimpleGraph.induce {⟨⟨w, hwr1⟩, hw_mem⟩}ᶜ)
          ⟨⟨⟨d, hadjH1.ne⟩, rfl⟩, fun h => hwd (congrArg (fun z : (sideComp H hadjH1.symm).supp => z.val.val) h.symm)⟩ := by
    obtain ⟨z, hz, hwz⟩ := hw2
    have hwr1 : w ≠ r'₁ := hwz ▸ z.prop
    have hw_mem : (⟨w, hwr1⟩ : ({r'₁}ᶜ : Set W)) ∈ S2H.supp := by
      have : (⟨w, hwr1⟩ : ({r'₁}ᶜ : Set W)) = z := Subtype.ext hwz.symm
      rwa [this]
    have hwd : w ≠ d := fun heq => by rw [heq] at hw; omega
    refine ⟨hwr1, hw_mem, hwd, ?_⟩
    have hwne : (⟨⟨w, hwr1⟩, hw_mem⟩ : S2H.supp) ≠ r2H := fun h =>
      hwd (congrArg (fun z : S2H.supp => z.val.val) h)
    have hwdeg : Nat.card (S2H.toSimpleGraph.neighborSet ⟨⟨w, hwr1⟩, hw_mem⟩) = 1 := by
      rw [zz02]
      have hbr := zz0a hH r'₁ S2H ⟨⟨w, hwr1⟩, hw_mem⟩
      rw [zz03 hH hadjH1.symm, if_neg hwne, Nat.sub_zero] at hbr
      exact hbr.trans hw
    have hrdeg : Nat.card (S2H.toSimpleGraph.neighborSet r2H) = 1 := by
      rw [zz02]; exact hdegS2H
    have hst := zz0e (U := S2H.supp) (zz09 hH r'₁ S2H)
      (by omega) hrdeg hwdeg hwne hu2H
    have hcard_c : Nat.card ({r2H}ᶜ : Set S2H.supp) = M := by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({r2H} : Set S2H.supp),
        ← Nat.card_eq_fintype_card, hMS2H]; omega
    have hconn : S2H'.Connected :=
      (zz09 hH r'₁ S2H).connected.induce_compl_singleton_of_degree_eq_one hdegS2H
    by_cases hBl : stemLen S2H' u2H < M
    · exact hleH.trans_lt (hst.1 (by rw [hcard_c]; exact hBl))
    · have hBeq : stemLen S2H' u2H = Nat.card ({r2H}ᶜ : Set S2H.supp) := by
        have := zz0s hconn u2H; omega
      have hst2 : stemLen (S2H.toSimpleGraph.induce {⟨⟨w, hwr1⟩, hw_mem⟩}ᶜ)
          ⟨r2H, fun h => hwd (congrArg (fun z : S2H.supp => z.val.val) h.symm)⟩ =
          Nat.card ({r2H}ᶜ : Set S2H.supp) := hst.2 hBeq
      rw [hst2, hcard_c]; exact hltH
  have hminG (v : V) (hv : G.degree v = 1) (h : ℕ)
      (hhas : hasHalfTreeStem (G.induce {v}ᶜ) h) : h0G ≤ h := by
    by_cases hv1 : v ∈ branchSet S1G
    · rcases ((zz04 hG hadjG1 hadjG2 hrneG hdegc hMB1G hMB2G h2M hv hv1).2.1 h).mp hhas with
        h2 | h1
      · exact hleG.trans h2.le
      · obtain ⟨_, _, _, hlt⟩ := hgt_del1G v hv hv1; rw [h1] at hlt; exact hlt.le
    · have hv2 := hleaf_complG v hv hv1
      rcases ((zz04 hG hadjG2 hadjG1 hrneG.symm hdegc hMB2G hMB1G h2M hv hv2).2.1 h).mp hhas with
        h1 | h2
      · exact h1.le
      · obtain ⟨_, _, _, hlt⟩ := hgt_del2G v hv hv2; rw [h2] at hlt; exact hlt.le
  have hminH (w : W) (hw : H.degree w = 1) (h : ℕ)
      (hhas : hasHalfTreeStem (H.induce {w}ᶜ) h) : h0H ≤ h := by
    by_cases hw1 : w ∈ branchSet S1H
    · rcases ((zz04 hH hadjH1 hadjH2 hrneH hdegd hMB1H hMB2H h2M hw hw1).2.1 h).mp hhas with
        h2 | h1
      · exact hleH.trans h2.le
      · obtain ⟨_, _, _, hlt⟩ := hgt_del1H w hw hw1; rw [h1] at hlt; exact hlt.le
    · have hw2 := hleaf_complH w hw hw1
      rcases ((zz04 hH hadjH2 hadjH1 hrneH.symm hdegd hMB2H hMB1H h2M hw hw2).2.1 h).mp hhas with
        h1 | h2
      · exact h1.le
      · obtain ⟨_, _, _, hlt⟩ := hgt_del2H w hw hw2; rw [h2] at hlt; exact hlt.le
  have hh0_eq : h0G = h0H := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := zz08 hH r'₁ S2H
      have hhasH : hasHalfTreeStem (H.induce {x.val.val}ᶜ) h0H :=
        ((zz04 hH hadjH2 hadjH1 hrneH.symm hdegd hMB2H hMB1H h2M hx
          ⟨x.val, x.prop, rfl⟩).2.1 h0H).mpr (Or.inl rfl)
      let v : V := σ.symm x.val.val
      have hv_eq : σ v = x.val.val := σ.apply_symm_apply x.val.val
      have hv : G.degree v = 1 := by rw [hdeg, hv_eq]; exact hx
      have ecard : G.induce {v}ᶜ ≃g H.induce {x.val.val}ᶜ := by
        rw [← hv_eq]; exact (cards v).some
      have hhasG : hasHalfTreeStem (G.induce {v}ᶜ) h0H :=
        (zz14 (zz00 hG hv) (zz00 hH hx) ecard h0H).mpr hhasH
      exact hminG v hv h0H hhasG
    · obtain ⟨x, hx⟩ := zz08 hG r₁ S2G
      have hhasG : hasHalfTreeStem (G.induce {x.val.val}ᶜ) h0G :=
        ((zz04 hG hadjG2 hadjG1 hrneG.symm hdegc hMB2G hMB1G h2M hx
          ⟨x.val, x.prop, rfl⟩).2.1 h0G).mpr (Or.inl rfl)
      have hw : H.degree (σ x.val.val) = 1 := by rw [← hdeg]; exact hx
      have hhasH : hasHalfTreeStem (H.induce {σ x.val.val}ᶜ) h0G :=
        (zz14 (zz00 hG hx) (zz00 hH hw)
          (cards x.val.val).some h0G).mp hhasG
      exact hminH (σ x.val.val) hw h0G hhasH
  have hall_min_iff :
      (∀ (v : V), G.degree v = 1 → hasHalfTreeStem (G.induce {v}ᶜ) h0G) ↔
      (∀ (w : W), H.degree w = 1 → hasHalfTreeStem (H.induce {w}ᶜ) h0H) := by
    rw [← hh0_eq]
    constructor
    · intro hall w hw
      obtain ⟨v, rfl⟩ := σ.surjective w
      have hv : G.degree v = 1 := by rw [hdeg]; exact hw
      exact (zz14 (zz00 hG hv) (zz00 hH hw)
        (cards v).some h0G).mp (hall v hv)
    · intro hall v hv
      have hw : H.degree (σ v) = 1 := by rw [← hdeg]; exact hv
      exact (zz14 (zz00 hG hv) (zz00 hH hw)
        (cards v).some h0G).mpr (hall (σ v) hw)
  have hG_all_iff :
      (∀ (v : V), G.degree v = 1 → hasHalfTreeStem (G.induce {v}ᶜ) h0G) ↔
      stemLen S2G' u2G = h0G := by
    constructor
    · intro hall
      obtain ⟨x, hx⟩ := zz08 hG r₂ S1G
      rcases ((zz04 hG hadjG1 hadjG2 hrneG hdegc hMB1G hMB2G h2M hx
        ⟨x.val, x.prop, rfl⟩).2.1 h0G).mp (hall x.val.val hx) with h2 | h1
      · exact h2
      · obtain ⟨_, _, _, hlt⟩ := hgt_del1G x.val.val hx ⟨x.val, x.prop, rfl⟩; rw [h1] at hlt; omega
    · intro h2eq v hv
      by_cases hv1 : v ∈ branchSet S1G
      · exact ((zz04 hG hadjG1 hadjG2 hrneG hdegc hMB1G hMB2G h2M hv hv1).2.1 h0G).mpr
          (Or.inl h2eq)
      · have hv2 := hleaf_complG v hv hv1
        exact ((zz04 hG hadjG2 hadjG1 hrneG.symm hdegc hMB2G hMB1G h2M hv hv2).2.1 h0G).mpr
          (Or.inl rfl)
  have hH_all_iff :
      (∀ (w : W), H.degree w = 1 → hasHalfTreeStem (H.induce {w}ᶜ) h0H) ↔
      stemLen S2H' u2H = h0H := by
    constructor
    · intro hall
      obtain ⟨x, hx⟩ := zz08 hH r'₂ S1H
      rcases ((zz04 hH hadjH1 hadjH2 hrneH hdegd hMB1H hMB2H h2M hx
        ⟨x.val, x.prop, rfl⟩).2.1 h0H).mp (hall x.val.val hx) with h2 | h1
      · exact h2
      · obtain ⟨_, _, _, hlt⟩ := hgt_del1H x.val.val hx ⟨x.val, x.prop, rfl⟩; rw [h1] at hlt; omega
    · intro h2eq w hw
      by_cases hw1 : w ∈ branchSet S1H
      · exact ((zz04 hH hadjH1 hadjH2 hrneH hdegd hMB1H hMB2H h2M hw hw1).2.1 h0H).mpr
          (Or.inl h2eq)
      · have hw2 := hleaf_complH w hw hw1
        exact ((zz04 hH hadjH2 hadjH1 hrneH.symm hdegd hMB2H hMB1H h2M hw hw2).2.1 h0H).mpr
          (Or.inl rfl)
  have hminIso_iff {U : Type} (F : SimpleGraph U) (r : U) :
      (∃ (v : V), G.degree v = 1 ∧ hasHalfTreeStemIso (G.induce {v}ᶜ) h0G F r) ↔
      (∃ (w : W), H.degree w = 1 ∧ hasHalfTreeStemIso (H.induce {w}ᶜ) h0H F r) := by
    rw [← hh0_eq]
    constructor
    · rintro ⟨v, hv, hhas⟩
      have hw : H.degree (σ v) = 1 := by rw [← hdeg]; exact hv
      exact ⟨σ v, hw, (hasHalfTreeStemIso_iso (zz00 hG hv) (zz00 hH hw)
        (cards v).some h0G F r).mp hhas⟩
    · rintro ⟨w, hw, hhas⟩
      obtain ⟨v, rfl⟩ := σ.surjective w
      have hv : G.degree v = 1 := by rw [hdeg]; exact hw
      exact ⟨v, hv, (hasHalfTreeStemIso_iso (zz00 hG hv) (zz00 hH hw)
        (cards v).some h0G F r).mpr hhas⟩
  have hfinish (h1 : RootedIso S1G' u1G S1H' u1H) (h2 : RootedIso S2G' u2G S2H' u2H) :
      Nonempty (G ≃g H) := by
    have hS1 : RootedIso S1G.toSimpleGraph r1G S1H.toSimpleGraph r1H :=
      zz0j hdegS1G hdegS1H hu1G hu1H h1
    have hB2 : RootedIso (sideComp G hadjG2).toSimpleGraph ⟨⟨r₂, hadjG2.ne'⟩, rfl⟩
        (sideComp H hadjH2).toSimpleGraph ⟨⟨r'₂, hadjH2.ne'⟩, rfl⟩ :=
      (zz0i hG hadjG2 hadjG1 hrneG.symm hdegc).symm.trans
        (h2.trans (zz0i hH hadjH2 hadjH1 hrneH.symm hdegd))
    exact zz0n hG hH hadjG2 hadjH2 hS1 hB2
  have hfinish_swap (h1 : RootedIso S1G' u1G S2H' u2H) (h2 : RootedIso S2G' u2G S1H' u1H) :
      Nonempty (G ≃g H) := by
    have hS1 : RootedIso S1G.toSimpleGraph r1G S2H.toSimpleGraph r2H :=
      zz0j hdegS1G hdegS2H hu1G hu2H h1
    have hB2 : RootedIso (sideComp G hadjG2).toSimpleGraph ⟨⟨r₂, hadjG2.ne'⟩, rfl⟩
        (sideComp H hadjH1).toSimpleGraph ⟨⟨r'₁, hadjH1.ne'⟩, rfl⟩ :=
      (zz0i hG hadjG2 hadjG1 hrneG.symm hdegc).symm.trans
        (h2.trans (zz0i hH hadjH1 hadjH2 hrneH hdegd))
    exact zz0n hG hH hadjG2 hadjH1 hS1 hB2
  by_cases heqB : stemLen S2G' u2G = h0G
  · have heqB' : stemLen S2H' u2H = h0H := hH_all_iff.mp (hall_min_iff.mp (hG_all_iff.mpr heqB))
    have hG_pair {U : Type} (F : SimpleGraph U) (r : U) :
        (∃ (v : V), G.degree v = 1 ∧ hasHalfTreeStemIso (G.induce {v}ᶜ) h0G F r) ↔
        RootedIso S1G' u1G F r ∨ RootedIso S2G' u2G F r := by
      constructor
      · rintro ⟨v, hv, hhas⟩
        by_cases hv1 : v ∈ branchSet S1G
        · rcases ((zz04 hG hadjG1 hadjG2 hrneG hdegc hMB1G hMB2G h2M hv hv1).2.2 h0G F r).mp hhas with
            ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2
          · obtain ⟨_, _, _, hlt⟩ := hgt_del1G v hv hv1; rw [h1] at hlt; omega
        · have hv2 := hleaf_complG v hv hv1
          rcases ((zz04 hG hadjG2 hadjG1 hrneG.symm hdegc hMB2G hMB1G h2M hv hv2).2.2 h0G F r).mp hhas with
            ⟨_, h1⟩ | ⟨h2, _⟩
          · exact Or.inl h1
          · obtain ⟨_, _, _, hlt⟩ := hgt_del2G v hv hv2; rw [h2] at hlt; omega
      · rintro (h1 | h2)
        · obtain ⟨x, hx⟩ := zz08 hG r₁ S2G
          exact ⟨x.val.val, hx, ((zz04 hG hadjG2 hadjG1 hrneG.symm hdegc hMB2G hMB1G h2M hx
            ⟨x.val, x.prop, rfl⟩).2.2 h0G F r).mpr (Or.inl ⟨rfl, h1⟩)⟩
        · obtain ⟨x, hx⟩ := zz08 hG r₂ S1G
          exact ⟨x.val.val, hx, ((zz04 hG hadjG1 hadjG2 hrneG hdegc hMB1G hMB2G h2M hx
            ⟨x.val, x.prop, rfl⟩).2.2 h0G F r).mpr (Or.inl ⟨heqB, h2⟩)⟩
    have hH_pair {U : Type} (F : SimpleGraph U) (r : U) :
        (∃ (w : W), H.degree w = 1 ∧ hasHalfTreeStemIso (H.induce {w}ᶜ) h0H F r) ↔
        RootedIso S1H' u1H F r ∨ RootedIso S2H' u2H F r := by
      constructor
      · rintro ⟨w, hw, hhas⟩
        by_cases hw1 : w ∈ branchSet S1H
        · rcases ((zz04 hH hadjH1 hadjH2 hrneH hdegd hMB1H hMB2H h2M hw hw1).2.2 h0H F r).mp hhas with
            ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2
          · obtain ⟨_, _, _, hlt⟩ := hgt_del1H w hw hw1; rw [h1] at hlt; omega
        · have hw2 := hleaf_complH w hw hw1
          rcases ((zz04 hH hadjH2 hadjH1 hrneH.symm hdegd hMB2H hMB1H h2M hw hw2).2.2 h0H F r).mp hhas with
            ⟨_, h1⟩ | ⟨h2, _⟩
          · exact Or.inl h1
          · obtain ⟨_, _, _, hlt⟩ := hgt_del2H w hw hw2; rw [h2] at hlt; omega
      · rintro (h1 | h2)
        · obtain ⟨x, hx⟩ := zz08 hH r'₁ S2H
          exact ⟨x.val.val, hx, ((zz04 hH hadjH2 hadjH1 hrneH.symm hdegd hMB2H hMB1H h2M hx
            ⟨x.val, x.prop, rfl⟩).2.2 h0H F r).mpr (Or.inl ⟨rfl, h1⟩)⟩
        · obtain ⟨x, hx⟩ := zz08 hH r'₂ S1H
          exact ⟨x.val.val, hx, ((zz04 hH hadjH1 hadjH2 hrneH hdegd hMB1H hMB2H h2M hx
            ⟨x.val, x.prop, rfl⟩).2.2 h0H F r).mpr (Or.inl ⟨heqB', h2⟩)⟩
    have hpair {U : Type} (F : SimpleGraph U) (r : U) :
        (RootedIso S1G' u1G F r ∨ RootedIso S2G' u2G F r) ↔
        (RootedIso S1H' u1H F r ∨ RootedIso S2H' u2H F r) := by
      rw [← hG_pair, ← hH_pair]; exact hminIso_iff F r
    have hmatch : (RootedIso S1G' u1G S1H' u1H ∧ RootedIso S2G' u2G S2H' u2H) ∨
        (RootedIso S1G' u1G S2H' u2H ∧ RootedIso S2G' u2G S1H' u1H) := by
      rcases (hpair S1G' u1G).mp (Or.inl (RootedIso.refl _ _)) with h11 | h12
      · left
        refine ⟨h11.symm, ?_⟩
        by_cases h21 : RootedIso S2G' u2G S1G' u1G
        · rcases (hpair S2H' u2H).mpr (Or.inr (RootedIso.refl _ _)) with h1 | h2
          · exact h21.trans h1
          · exact h2
        · rcases (hpair S2G' u2G).mp (Or.inr (RootedIso.refl _ _)) with h1 | h2
          · exact (h21 (h1.symm.trans h11)).elim
          · exact h2.symm
      · right
        refine ⟨h12.symm, ?_⟩
        by_cases h21 : RootedIso S2G' u2G S1G' u1G
        · rcases (hpair S1H' u1H).mpr (Or.inl (RootedIso.refl _ _)) with h1 | h2
          · exact h21.trans h1
          · exact h2
        · rcases (hpair S2G' u2G).mp (Or.inr (RootedIso.refl _ _)) with h1 | h2
          · exact h1.symm
          · exact (h21 (h2.symm.trans h12)).elim
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hfinish h1 h2
    · exact hfinish_swap h1 h2
  · have hneB' : stemLen S2H' u2H ≠ h0H := fun h =>
      heqB (hG_all_iff.mp (hall_min_iff.mpr (hH_all_iff.mpr h)))
    have hS1'iso : RootedIso S1G' u1G S1H' u1H := by
      obtain ⟨x, hx⟩ := zz08 hG r₁ S2G
      have hhasG : ∃ (v : V), G.degree v = 1 ∧ hasHalfTreeStemIso (G.induce {v}ᶜ) h0G S1G' u1G :=
        ⟨x.val.val, hx, ((zz04 hG hadjG2 hadjG1 hrneG.symm hdegc hMB2G hMB1G h2M hx
          ⟨x.val, x.prop, rfl⟩).2.2 h0G S1G' u1G).mpr (Or.inl ⟨rfl, RootedIso.refl _ _⟩)⟩
      obtain ⟨w, hw, hhasH⟩ := (hminIso_iff S1G' u1G).mp hhasG
      by_cases hw1 : w ∈ branchSet S1H
      · exfalso
        rcases ((zz04 hH hadjH1 hadjH2 hrneH hdegd hMB1H hMB2H h2M hw hw1).2.2 h0H S1G' u1G).mp hhasH with
          ⟨h2, _⟩ | ⟨h1, _⟩
        · exact hneB' h2
        · obtain ⟨_, _, _, hlt⟩ := hgt_del1H w hw hw1; rw [h1] at hlt; omega
      · have hw2 := hleaf_complH w hw hw1
        rcases ((zz04 hH hadjH2 hadjH1 hrneH.symm hdegd hMB2H hMB1H h2M hw hw2).2.2 h0H S1G' u1G).mp hhasH with
          ⟨_, h1⟩ | ⟨h2, _⟩
        · exact h1.symm
        · obtain ⟨_, _, _, hlt⟩ := hgt_del2H w hw hw2; rw [h2] at hlt; omega
    have hS1iso : RootedIso S1G.toSimpleGraph r1G S1H.toSimpleGraph r1H :=
      zz0j hdegS1G hdegS1H hu1G hu1H hS1'iso
    let IG := {v : V // G.degree v = 1 ∧ v ∈ branchSet S1G}
    let IH := {w : W // H.degree w = 1 ∧ w ∈ branchSet S1H}
    have hIGne : Nonempty IG := by
      obtain ⟨x, hx⟩ := zz08 hG r₂ S1G
      exact ⟨⟨x.val.val, hx, ⟨x.val, x.prop, rfl⟩⟩⟩
    obtain ⟨φ, hφ⟩ := side_leaves_equiv hG hH hadjG2 hadjH2 (by change 2 ≤ Nat.card S1G.supp; omega) hS1iso
    have hnotminG (v : V) (hv : G.degree v = 1) :
        ¬ hasHalfTreeStem (G.induce {v}ᶜ) h0G ↔ v ∈ branchSet S1G := by
      by_cases hv1 : v ∈ branchSet S1G
      · constructor
        · intro _; exact hv1
        · intro _ hhas
          rcases ((zz04 hG hadjG1 hadjG2 hrneG hdegc hMB1G hMB2G h2M hv hv1).2.1 h0G).mp hhas with
            h2 | h1
          · exact heqB h2
          · obtain ⟨_, _, _, hlt⟩ := hgt_del1G v hv hv1; rw [h1] at hlt; omega
      · have hv2 := hleaf_complG v hv hv1
        have hhas : hasHalfTreeStem (G.induce {v}ᶜ) h0G :=
          ((zz04 hG hadjG2 hadjG1 hrneG.symm hdegc hMB2G hMB1G h2M hv hv2).2.1 h0G).mpr (Or.inl rfl)
        simp [hv1, hhas]
    have hnotminH (w : W) (hw : H.degree w = 1) :
        ¬ hasHalfTreeStem (H.induce {w}ᶜ) h0H ↔ w ∈ branchSet S1H := by
      by_cases hw1 : w ∈ branchSet S1H
      · constructor
        · intro _; exact hw1
        · intro _ hhas
          rcases ((zz04 hH hadjH1 hadjH2 hrneH hdegd hMB1H hMB2H h2M hw hw1).2.1 h0H).mp hhas with
            h2 | h1
          · exact hneB' h2
          · obtain ⟨_, _, _, hlt⟩ := hgt_del1H w hw hw1; rw [h1] at hlt; omega
      · have hw2 := hleaf_complH w hw hw1
        have hhas : hasHalfTreeStem (H.induce {w}ᶜ) h0H :=
          ((zz04 hH hadjH2 hadjH1 hrneH.symm hdegd hMB2H hMB1H h2M hw hw2).2.1 h0H).mpr (Or.inl rfl)
        simp [hw1, hhas]
    let σS1 : IG ≃ IH :=
      Equiv.subtypeEquiv σ fun v => by
        constructor
        · rintro ⟨hv, hv1⟩
          have hw : H.degree (σ v) = 1 := by rw [← hdeg]; exact hv
          refine ⟨hw, (hnotminH (σ v) hw).mp ?_⟩
          rw [← hh0_eq, ← zz14 (zz00 hG hv) (zz00 hH hw)
            (cards v).some h0G]
          exact (hnotminG v hv).mpr hv1
        · rintro ⟨hw, hw1⟩
          have hv : G.degree v = 1 := by rw [hdeg]; exact hw
          refine ⟨hv, (hnotminG v hv).mp ?_⟩
          rw [zz14 (zz00 hG hv) (zz00 hH hw)
            (cards v).some h0G, hh0_eq]
          exact (hnotminH (σ v) hw).mpr hw1
    have hsum_raw :
        (∑ v : IG, halfTreeCount (G.induce {v.val}ᶜ) S2G' u2G) =
        ∑ w : IH, halfTreeCount (H.induce {w.val}ᶜ) S2G' u2G := by
      refine Fintype.sum_equiv σS1 _ _ fun v => ?_
      have hw : H.degree (σ v.val) = 1 := by rw [← hdeg]; exact v.prop.1
      exact halfTreeCount_iso (zz00 hG v.prop.1) (zz00 hH hw)
        (cards v.val).some S2G' u2G
    let fG (v : IG) : Prop :=
      ∃ (hvr2 : v.val ≠ r₂) (hv_mem : (⟨v.val, hvr2⟩ : ({r₂}ᶜ : Set V)) ∈ S1G.supp) (hvc : v.val ≠ c),
        RootedIso (S1G.toSimpleGraph.induce {⟨⟨v.val, hvr2⟩, hv_mem⟩}ᶜ)
          ⟨r1G, fun h => hvc (congrArg (fun z : S1G.supp => z.val.val) h.symm)⟩ S2G' u2G
    let fH (w : IH) : Prop :=
      ∃ (hwr2 : w.val ≠ r'₂) (hw_mem : (⟨w.val, hwr2⟩ : ({r'₂}ᶜ : Set W)) ∈ S1H.supp) (hwd : w.val ≠ d),
        RootedIso (S1H.toSimpleGraph.induce {⟨⟨w.val, hwr2⟩, hw_mem⟩}ᶜ)
          ⟨r1H, fun h => hwd (congrArg (fun z : S1H.supp => z.val.val) h.symm)⟩ S2G' u2G
    have hLHS : (∑ v : IG, halfTreeCount (G.induce {v.val}ᶜ) S2G' u2G) =
        ∑ v : IG, ((1 : ℕ) + if fG v then 1 else 0) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcard := (zz04 hG hadjG1 hadjG2 hrneG hdegc hMB1G hMB2G h2M v.prop.1 v.prop.2).1 S2G' u2G
      rw [hcard, if_pos (RootedIso.refl _ _)]
      congr 1
      apply if_congr _ rfl rfl
      dsimp only [fG, S1G, r1G]
      constructor
      · intro h
        obtain ⟨z, hz, hvz⟩ := v.prop.2
        have hvr2 : v.val ≠ r₂ := hvz ▸ z.prop
        have hv_mem : (⟨v.val, hvr2⟩ : ({r₂}ᶜ : Set V)) ∈ (sideComp G hadjG2.symm).supp := by
          have : (⟨v.val, hvr2⟩ : ({r₂}ᶜ : Set V)) = z := Subtype.ext hvz.symm
          rwa [this]
        have hvc : v.val ≠ c := fun heq => by have := v.prop.1; rw [heq] at this; omega
        exact ⟨hvr2, hv_mem, hvc, h⟩
      · rintro ⟨_, _, _, h⟩; exact h
    have hRHS : (∑ w : IH, halfTreeCount (H.induce {w.val}ᶜ) S2G' u2G) =
        ∑ w : IH, ((if RootedIso S2H' u2H S2G' u2G then (1 : ℕ) else 0) + if fH w then 1 else 0) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcard := (zz04 hH hadjH1 hadjH2 hrneH hdegd hMB1H hMB2H h2M w.prop.1 w.prop.2).1 S2G' u2G
      rw [hcard]
      congr 1
      apply if_congr _ rfl rfl
      dsimp only [fH, S1H, r1H]
      constructor
      · intro h
        obtain ⟨z, hz, hwz⟩ := w.prop.2
        have hwr2 : w.val ≠ r'₂ := hwz ▸ z.prop
        have hw_mem : (⟨w.val, hwr2⟩ : ({r'₂}ᶜ : Set W)) ∈ (sideComp H hadjH2.symm).supp := by
          have : (⟨w.val, hwr2⟩ : ({r'₂}ᶜ : Set W)) = z := Subtype.ext hwz.symm
          rwa [this]
        have hwd : w.val ≠ d := fun heq => by have := w.prop.1; rw [heq] at this; omega
        exact ⟨hwr2, hw_mem, hwd, h⟩
      · rintro ⟨_, _, _, h⟩; exact h
    rw [hLHS, hRHS] at hsum_raw
    have hS2'iso : RootedIso S2H' u2H S2G' u2G :=
      zz0y hIGne (RootedIso S2H' u2H S2G' u2G) fG fH φ (fun v => by
        obtain ⟨hvy, hwy', hv_mem, hw_mem, hvx, hwx', hdel⟩ := hφ v
        constructor
        · rintro ⟨_, _, _, hr⟩; exact ⟨hwy', hw_mem, hwx', hdel.symm.trans hr⟩
        · rintro ⟨_, _, _, hr⟩; exact ⟨hvy, hv_mem, hvx, hdel.trans hr⟩) hsum_raw
    exact hfinish hS1'iso hS2'iso.symm

private theorem sym_not_both_path {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) (hnotpath : ¬ ∀ x : V, G.degree x ≤ 2)
    {c r₁ r₂ : V} (hadj1 : G.Adj c r₁) (hadj2 : G.Adj c r₂) (hrne : r₁ ≠ r₂)
    (hdegc : G.degree c = 2) {M : ℕ}
    (hMB1 : Nat.card (sideComp G hadj1).supp = M)
    (hMB2 : Nat.card (sideComp G hadj2).supp = M) :
    stemLen ((sideComp G hadj2.symm).toSimpleGraph.induce {⟨⟨c, hadj2.ne⟩, rfl⟩}ᶜ)
      (symRootNeighbor hadj1 hadj2 hrne) < M ∨
    stemLen ((sideComp G hadj1.symm).toSimpleGraph.induce {⟨⟨c, hadj1.ne⟩, rfl⟩}ᶜ)
      (symRootNeighbor hadj2 hadj1 hrne.symm) < M := by
  have hcardV : Fintype.card V = 2 * M + 1 := by
    obtain ⟨K₂, _, hKall, hKsum⟩ := zz0h hG hdegc (sideComp G hadj1)
    have hK₂eq : K₂ = sideComp G hadj2 := by
      rcases hKall (sideComp G hadj2) with h | h
      · exact ((zz0o hG hadj1 hadj2 hrne) h.symm).elim
      · exact h.symm
    have : Nonempty V := hG.connected.nonempty
    have : 0 < Fintype.card V := Fintype.card_pos
    rw [hK₂eq, hMB1, hMB2] at hKsum; omega
  have hMS1 : Nat.card (sideComp G hadj2.symm).supp = M + 1 := by
    have := zz0c hG hadj2
    rw [Nat.card_eq_fintype_card (α := V), hcardV, hMB2] at this; omega
  have hMS2 : Nat.card (sideComp G hadj1.symm).supp = M + 1 := by
    have := zz0c hG hadj1
    rw [Nat.card_eq_fintype_card (α := V), hcardV, hMB1] at this; omega
  have hcard_S1' : Nat.card ({(⟨⟨c, hadj2.ne⟩, rfl⟩ : (sideComp G hadj2.symm).supp)}ᶜ :
      Set (sideComp G hadj2.symm).supp) = M := by
    rw [nat_card_compl_singleton, hMS1]; exact Nat.add_sub_cancel M 1
  have hcard_S2' : Nat.card ({(⟨⟨c, hadj1.ne⟩, rfl⟩ : (sideComp G hadj1.symm).supp)}ᶜ :
      Set (sideComp G hadj1.symm).supp) = M := by
    rw [nat_card_compl_singleton, hMS2]; exact Nat.add_sub_cancel M 1
  have hdegS1 : (sideComp G hadj2.symm).toSimpleGraph.degree ⟨⟨c, hadj2.ne⟩, rfl⟩ = 1 := by
    rw [show (sideComp G hadj2.symm).toSimpleGraph.degree ⟨⟨c, hadj2.ne⟩, rfl⟩ = G.degree c - 1
      from zz0b hG hadj2.symm]; omega
  have hdegS2 : (sideComp G hadj1.symm).toSimpleGraph.degree ⟨⟨c, hadj1.ne⟩, rfl⟩ = 1 := by
    rw [show (sideComp G hadj1.symm).toSimpleGraph.degree ⟨⟨c, hadj1.ne⟩, rfl⟩ = G.degree c - 1
      from zz0b hG hadj1.symm]; omega
  by_contra h
  push Not at h
  have h1 : stemLen ((sideComp G hadj2.symm).toSimpleGraph.induce {⟨⟨c, hadj2.ne⟩, rfl⟩}ᶜ)
      (symRootNeighbor hadj1 hadj2 hrne) =
      Nat.card ({(⟨⟨c, hadj2.ne⟩, rfl⟩ : (sideComp G hadj2.symm).supp)}ᶜ :
        Set (sideComp G hadj2.symm).supp) := by
    have hle := zz0s ((zz09 hG r₂ (sideComp G hadj2.symm)).connected.induce_compl_singleton_of_degree_eq_one hdegS1)
      (symRootNeighbor hadj1 hadj2 hrne)
    exact le_antisymm hle (hcard_S1'.symm ▸ h.1)
  have h2 : stemLen ((sideComp G hadj1.symm).toSimpleGraph.induce {⟨⟨c, hadj1.ne⟩, rfl⟩}ᶜ)
      (symRootNeighbor hadj2 hadj1 hrne.symm) =
      Nat.card ({(⟨⟨c, hadj1.ne⟩, rfl⟩ : (sideComp G hadj1.symm).supp)}ᶜ :
        Set (sideComp G hadj1.symm).supp) := by
    have hle := zz0s ((zz09 hG r₁ (sideComp G hadj1.symm)).connected.induce_compl_singleton_of_degree_eq_one hdegS2)
      (symRootNeighbor hadj2 hadj1 hrne.symm)
    exact le_antisymm hle (hcard_S2'.symm ▸ h.2)
  apply hnotpath
  intro x
  by_cases hx1 : x ∈ branchSet (sideComp G hadj2.symm)
  · exact zz0k hG hadj2 hdegc (symRootNeighbor hadj1 hadj2 hrne) hadj1 h1 x hx1
  · have hx2 : x ∈ branchSet (sideComp G hadj1.symm) := by
      have hxB2 : x ∈ branchSet (sideComp G hadj2) := by
        have := zz05 hG hadj2; by_contra hnb; exact hx1 (this.symm ▸ hnb)
      rw [zz05 hG hadj1]
      rintro ⟨z, hz, hzx⟩
      obtain ⟨w, hw, hxw⟩ := hxB2
      exact zz0o hG hadj1 hadj2 hrne (hz.symm.trans ((Subtype.ext (hzx.trans hxw.symm)) ▸ hw))
    exact zz0k hG hadj1 hdegc (symRootNeighbor hadj2 hadj1 hrne.symm) hadj2 h2 x hx2

theorem symmetric_half_reconstruct {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hn : 3 ≤ Fintype.card V) (hG : G.IsTree) (hH : H.IsTree)
    (hnotpath : ¬ ∀ x : V, G.degree x ≤ 2)
    (σ : V ≃ W) (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (c : V) (hdegc : G.degree c = 2)
    (K₁ : (G.induce {c}ᶜ).ConnectedComponent) (hK₁ : 2 * Nat.card K₁.supp = Fintype.card V - 1) :
    Nonempty (G ≃g H) := by
  obtain ⟨_, hdeg⟩ := deck_edges_degree hn G H σ cards
  have hcardVW : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  let d : W := σ c
  have hdegd : H.degree d = 2 := by rw [← hdeg c]; exact hdegc
  let M : ℕ := Nat.card K₁.supp
  have h2M_eq : 2 * M = Fintype.card V - 1 := hK₁
  obtain ⟨K₂, hK₂ne, _, hKsum⟩ := zz0h hG hdegc K₁
  have hK₂_card : Nat.card K₂.supp = M := by omega
  let r₁ : V := (branchRoot hG c K₁).val.val
  let r₂ : V := (branchRoot hG c K₂).val.val
  have hadjG1 : G.Adj c r₁ := zz07 hG c K₁
  have hadjG2 : G.Adj c r₂ := zz07 hG c K₂
  have hK₁_eq : sideComp G hadjG1 = K₁ := (branchRoot hG c K₁).prop
  have hK₂_eq : sideComp G hadjG2 = K₂ := (branchRoot hG c K₂).prop
  have hrneG : r₁ ≠ r₂ := by
    intro heq
    have hsub : (branchRoot hG c K₁).val = (branchRoot hG c K₂).val := Subtype.ext heq
    exact hK₂ne.symm ((branchRoot hG c K₁).prop.symm.trans (hsub ▸ (branchRoot hG c K₂).prop))
  have hMB1G : Nat.card (sideComp G hadjG1).supp = M := by rw [hK₁_eq]
  have hMB2G : Nat.card (sideComp G hadjG2).supp = M := by rw [hK₂_eq]; exact hK₂_card
  have h3M : 3 ≤ M := by
    by_contra hlt
    by_cases hM1 : M ≤ 1
    · apply hnotpath
      intro x
      have := G.degree_lt_card_verts x
      omega
    · have hMeq : M = 2 := by omega
      have hcard5 : Fintype.card V = 5 := by omega
      have hsum8 : ∑ y : V, G.degree y = 8 := by
        rw [G.sum_degrees_eq_twice_card_edges]
        have he := hG.card_edgeFinset
        omega
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hpos (y : V) : 1 ≤ G.degree y := hG.connected.preconnected.degree_pos_of_nontrivial y
      have hdegr1 : 2 ≤ G.degree r₁ := zz0d hG hadjG1.symm (by omega)
      have hdegr2 : 2 ≤ G.degree r₂ := zz0d hG hadjG2.symm (by omega)
      let lb (y : V) : ℕ := if y = c ∨ y = r₁ ∨ y = r₂ then 2 else 1
      have hle (y : V) : lb y ≤ G.degree y := by
        dsimp only [lb]
        split_ifs with h
        · rcases h with rfl | rfl | rfl
          · omega
          · exact hdegr1
          · exact hdegr2
        · exact hpos y
      have hsum_lb : ∑ y : V, lb y = 8 := by
        have h1 : ∑ y : V, lb y = ∑ y : V, ((1 : ℕ) + if y ∈ ({c, r₁, r₂} : Finset V) then 1 else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp only [lb]
          by_cases h : y = c ∨ y = r₁ ∨ y = r₂
          · rw [if_pos h, if_pos (by simp [h])]
          · rw [if_neg h, if_neg (by simp [h])]
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hcard3 : ({c, r₁, r₂} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hadjG1.ne, hadjG2.ne]),
            Finset.card_insert_of_notMem (by simp [hrneG]), Finset.card_singleton]
        rw [hcard3, hcard5]; simp
      have hall_eq : ∀ y ∈ (Finset.univ : Finset V), lb y = G.degree y :=
        (Finset.sum_eq_sum_iff_of_le (fun y _ => hle y)).mp (hsum_lb.trans hsum8.symm)
      apply hnotpath
      intro x
      have hx := hall_eq x (Finset.mem_univ x)
      dsimp only [lb] at hx
      split_ifs at hx <;> omega
  obtain ⟨ec⟩ := cards c
  obtain ⟨p, hp_card, _⟩ := card_comp_equiv_of_iso ec
  let L₁ := p K₁
  let L₂ := p K₂
  have hLne : L₁ ≠ L₂ := fun h => hK₂ne.symm (p.injective h)
  let r'₁ : W := (branchRoot hH d L₁).val.val
  let r'₂ : W := (branchRoot hH d L₂).val.val
  have hadjH1 : H.Adj d r'₁ := zz07 hH d L₁
  have hadjH2 : H.Adj d r'₂ := zz07 hH d L₂
  have hL₁_eq : sideComp H hadjH1 = L₁ := (branchRoot hH d L₁).prop
  have hL₂_eq : sideComp H hadjH2 = L₂ := (branchRoot hH d L₂).prop
  have hrneH : r'₁ ≠ r'₂ := by
    intro heq
    have hsub : (branchRoot hH d L₁).val = (branchRoot hH d L₂).val := Subtype.ext heq
    exact hLne ((branchRoot hH d L₁).prop.symm.trans (hsub ▸ (branchRoot hH d L₂).prop))
  have hMB1H : Nat.card (sideComp H hadjH1).supp = M := by rw [hL₁_eq]; exact hp_card K₁
  have hMB2H : Nat.card (sideComp H hadjH2).supp = M := by
    rw [hL₂_eq]; exact (hp_card K₂).trans hK₂_card
  have hnot_both_G := sym_not_both_path hG hnotpath hadjG1 hadjG2 hrneG hdegc hMB1G hMB2G
  have hnot_both_H := sym_not_both_path hH
    (fun hall => hnotpath fun x => by rw [hdeg x]; exact hall (σ x))
    hadjH1 hadjH2 hrneH hdegd hMB1H hMB2H
  by_cases hGord :
      stemLen ((sideComp G hadjG2.symm).toSimpleGraph.induce {⟨⟨c, hadjG2.ne⟩, rfl⟩}ᶜ)
        (symRootNeighbor hadjG1 hadjG2 hrneG) ≤
      stemLen ((sideComp G hadjG1.symm).toSimpleGraph.induce {⟨⟨c, hadjG1.ne⟩, rfl⟩}ᶜ)
        (symRootNeighbor hadjG2 hadjG1 hrneG.symm)
  · have hltG : stemLen ((sideComp G hadjG2.symm).toSimpleGraph.induce {⟨⟨c, hadjG2.ne⟩, rfl⟩}ᶜ)
        (symRootNeighbor hadjG1 hadjG2 hrneG) < M := by
      rcases hnot_both_G with h | h
      · exact h
      · exact lt_of_le_of_lt hGord h
    by_cases hHord :
        stemLen ((sideComp H hadjH2.symm).toSimpleGraph.induce {⟨⟨d, hadjH2.ne⟩, rfl⟩}ᶜ)
          (symRootNeighbor hadjH1 hadjH2 hrneH) ≤
        stemLen ((sideComp H hadjH1.symm).toSimpleGraph.induce {⟨⟨d, hadjH1.ne⟩, rfl⟩}ᶜ)
          (symRootNeighbor hadjH2 hadjH1 hrneH.symm)
    · have hltH : stemLen ((sideComp H hadjH2.symm).toSimpleGraph.induce {⟨⟨d, hadjH2.ne⟩, rfl⟩}ᶜ)
          (symRootNeighbor hadjH1 hadjH2 hrneH) < M := by
        rcases hnot_both_H with h | h
        · exact h
        · exact lt_of_le_of_lt hHord h
      exact symmetric_half_ordered hG hH σ cards hdeg hadjG1 hadjG2 hrneG hadjH1 hadjH2 hrneH
        hdegc hdegd h3M hMB1G hMB2G hMB1H hMB2H hGord hltG hHord hltH
    · have hHord' := Nat.le_of_not_le hHord
      have hltH : stemLen ((sideComp H hadjH1.symm).toSimpleGraph.induce {⟨⟨d, hadjH1.ne⟩, rfl⟩}ᶜ)
          (symRootNeighbor hadjH2 hadjH1 hrneH.symm) < M := by
        rcases hnot_both_H with h | h
        · exact lt_of_le_of_lt hHord' h
        · exact h
      exact symmetric_half_ordered hG hH σ cards hdeg hadjG1 hadjG2 hrneG hadjH2 hadjH1 hrneH.symm
        hdegc hdegd h3M hMB1G hMB2G hMB2H hMB1H hGord hltG hHord' hltH
  · have hGord' := Nat.le_of_not_le hGord
    have hltG : stemLen ((sideComp G hadjG1.symm).toSimpleGraph.induce {⟨⟨c, hadjG1.ne⟩, rfl⟩}ᶜ)
        (symRootNeighbor hadjG2 hadjG1 hrneG.symm) < M := by
      rcases hnot_both_G with h | h
      · exact lt_of_le_of_lt hGord' h
      · exact h
    by_cases hHord :
        stemLen ((sideComp H hadjH2.symm).toSimpleGraph.induce {⟨⟨d, hadjH2.ne⟩, rfl⟩}ᶜ)
          (symRootNeighbor hadjH1 hadjH2 hrneH) ≤
        stemLen ((sideComp H hadjH1.symm).toSimpleGraph.induce {⟨⟨d, hadjH1.ne⟩, rfl⟩}ᶜ)
          (symRootNeighbor hadjH2 hadjH1 hrneH.symm)
    · have hltH : stemLen ((sideComp H hadjH2.symm).toSimpleGraph.induce {⟨⟨d, hadjH2.ne⟩, rfl⟩}ᶜ)
          (symRootNeighbor hadjH1 hadjH2 hrneH) < M := by
        rcases hnot_both_H with h | h
        · exact h
        · exact lt_of_le_of_lt hHord h
      exact symmetric_half_ordered hG hH σ cards hdeg hadjG2 hadjG1 hrneG.symm hadjH1 hadjH2 hrneH
        hdegc hdegd h3M hMB2G hMB1G hMB1H hMB2H hGord' hltG hHord hltH
    · have hHord' := Nat.le_of_not_le hHord
      have hltH : stemLen ((sideComp H hadjH1.symm).toSimpleGraph.induce {⟨⟨d, hadjH1.ne⟩, rfl⟩}ᶜ)
          (symRootNeighbor hadjH2 hadjH1 hrneH.symm) < M := by
        rcases hnot_both_H with h | h
        · exact lt_of_le_of_lt hHord' h
        · exact h
      exact symmetric_half_ordered hG hH σ cards hdeg hadjG2 hadjG1 hrneG.symm hadjH2 hadjH1 hrneH.symm
        hdegc hdegd h3M hMB2G hMB1G hMB2H hMB1H hGord' hltG hHord' hltH

end KellyTree

theorem OMA.solution :
    type_of% @ReconstructionConjecture.reconstruction_conjecture.variants.tree := by
  intro V W _ _ hV G H hc ha h
  classical
  have hG : G.IsTree := ⟨hc, ha⟩
  have hH : H.IsTree := KellyTree.isTree_of_deck hV hG h
  by_cases hpath : ∀ x : V, G.degree x ≤ 2
  · exact KellyTree.path_of_deck hV hG h hpath
  · obtain ⟨σ, cards⟩ := h
    obtain ⟨c, hc_cent⟩ := KellyTree.exists_centroid hG
    have hcent : KellyTree.IsCentroid G c := fun K => by
      have := hc_cent K
      rw [Nat.card_eq_fintype_card (α := V)]
      exact this
    by_cases hbi : ∃ K : (G.induce {c}ᶜ).ConnectedComponent,
        2 * Nat.card K.supp = Fintype.card V
    · obtain ⟨K₀, hK₀⟩ := hbi
      exact KellyTree.bicentroidal_reconstruct hV hG hH hpath σ cards c hcent K₀ hK₀
    · by_cases hhalf : ∃ K : (G.induce {c}ᶜ).ConnectedComponent,
          2 * Nat.card K.supp = Fintype.card V - 1
      · obtain ⟨K₁, hK₁⟩ := hhalf
        by_cases hdeg3 : 3 ≤ G.degree c
        · exact KellyTree.asymmetric_half_reconstruct hV hG hH σ cards c hdeg3 K₁ hK₁
        · have hdeg2 : G.degree c = 2 := by
            have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
            have hpos := hG.connected.preconnected.degree_pos_of_nontrivial c
            by_contra hne2
            have hc1 : G.degree c = 1 := by omega
            have hcard1 : Fintype.card (G.induce {c}ᶜ).ConnectedComponent = 1 :=
              (KellyTree.zz0x hG c).trans hc1
            have : Subsingleton (G.induce {c}ᶜ).ConnectedComponent :=
              Fintype.card_le_one_iff_subsingleton.mp hcard1.le
            have hsum := KellyTree.sum_branch_cards G c
            rw [Finset.sum_eq_single K₁ (fun K _ hne => (hne (Subsingleton.elim K K₁)).elim)
              (fun h => (h (Finset.mem_univ K₁)).elim)] at hsum
            omega
          exact KellyTree.symmetric_half_reconstruct hV hG hH hpath σ cards c hdeg2 K₁ hK₁
      · have hstrict : ∀ K : (G.induce {c}ᶜ).ConnectedComponent,
            2 * Nat.card K.supp < Fintype.card V - 1 := by
          intro K
          have hle := hc_cent K
          have hne1 : 2 * Nat.card K.supp ≠ Fintype.card V := fun heq => hbi ⟨K, heq⟩
          have hne2 : 2 * Nat.card K.supp ≠ Fintype.card V - 1 := fun heq => hhalf ⟨K, heq⟩
          omega
        exact KellyTree.strict_unicentroidal_reconstruct hV hG hH σ cards c hstrict
