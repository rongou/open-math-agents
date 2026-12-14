import OMAReductions.R_opg_high_connectivity_no_k_n_R2

-- Proof of step opg-high-connectivity-no-k-n.R2.H1
-- Credit: @bigdegenenergy

namespace OMA.P_opg_high_connectivity_no_k_n_R2_H1

open OMA.S_opg_high_connectivity_no_k_n
open SimpleGraph

/-- Lifting a minor from an induced subgraph `G.induce S` to `G`. -/
lemma minor_of_minor_induce {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    (S : Set V) (hm : IsMinor H (G.induce S)) : IsMinor H G := by
  rcases hm with ⟨B, hne, hdisj, hconn, hadj⟩
  refine ⟨fun w => Subtype.val '' B w, fun w => (hne w).image _, fun w w' hw => ?_,
    fun w => ?_, fun w w' hw => ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact Set.disjoint_left.mp (hdisj w w' hw) ha (Subtype.ext hab ▸ hb)
  · rw [SimpleGraph.connected_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
      obtain ⟨p⟩ := (hconn w).preconnected ⟨a, ha⟩ ⟨b, hb⟩
      let f : (G.induce S).induce (B w) →g G.induce (Subtype.val '' B w) :=
        ⟨fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩, fun h => h⟩
      exact ⟨p.map f⟩
    · obtain ⟨⟨a, ha⟩⟩ := (hconn w).nonempty
      exact ⟨⟨a.1, ⟨a, ha, rfl⟩⟩⟩
  · obtain ⟨a, ha, b, hb, h⟩ := hadj w w' hw
    exact ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, h⟩

/-- Extending a `K_{n-1}` minor in `G[N(u)]` with `{u}` to a `K_n` minor in `G`. -/
lemma minor_succ_of_minor_neighbor {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) {n : ℕ} (hn : 1 ≤ n)
    (hm : IsMinor (⊤ : SimpleGraph (Fin (n - 1))) (G.induce (G.neighborFinset u : Set V))) :
    IsMinor (⊤ : SimpleGraph (Fin n)) G := by
  classical
  rcases hm with ⟨B', hne, hdisj, hconn, hadj⟩
  let B : Fin n → Set V := fun i =>
    if h : i.val < n - 1 then Subtype.val '' B' ⟨i.val, h⟩ else {u}
  refine ⟨B, fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : i.val < n - 1
    · rw [show B i = Subtype.val '' B' ⟨i.val, hi⟩ from dif_pos hi]
      exact (hne ⟨i.val, hi⟩).image _
    · rw [show B i = {u} from dif_neg hi]
      exact ⟨u, rfl⟩
  · by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · rw [show B i = Subtype.val '' B' ⟨i.val, hi⟩ from dif_pos hi,
          show B j = Subtype.val '' B' ⟨j.val, hj⟩ from dif_pos hj, Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have hne' : (⟨i.val, hi⟩ : Fin (n - 1)) ≠ ⟨j.val, hj⟩ := by
        intro heq
        apply hij
        exact Fin.ext (congrArg (fun x : Fin (n - 1) => x.val) heq)
      exact Set.disjoint_left.mp (hdisj _ _ hne') ha (Subtype.ext hab ▸ hb)
    · rw [show B i = Subtype.val '' B' ⟨i.val, hi⟩ from dif_pos hi,
          show B j = {u} from dif_neg hj, Set.disjoint_left]
      rintro _ ⟨a, _, ha⟩ hu
      rw [Set.mem_singleton_iff] at hu
      have hmem : a.1 ∈ G.neighborFinset u := a.2
      exact G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u a.1).mp hmem) (ha.trans hu).symm
    · rw [show B i = {u} from dif_neg hi,
          show B j = Subtype.val '' B' ⟨j.val, hj⟩ from dif_pos hj, Set.disjoint_left]
      rintro _ hu ⟨b, _, hb⟩
      rw [Set.mem_singleton_iff] at hu
      have hmem : b.1 ∈ G.neighborFinset u := b.2
      exact G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u b.1).mp hmem) (hb.trans hu).symm
    · exfalso
      apply hij
      apply Fin.ext
      omega
  · by_cases hi : i.val < n - 1
    · rw [show B i = Subtype.val '' B' ⟨i.val, hi⟩ from dif_pos hi, SimpleGraph.connected_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
        obtain ⟨p⟩ := (hconn ⟨i.val, hi⟩).preconnected ⟨a, ha⟩ ⟨b, hb⟩
        let f : (G.induce (G.neighborFinset u : Set V)).induce (B' ⟨i.val, hi⟩) →g
            G.induce (Subtype.val '' B' ⟨i.val, hi⟩) :=
          ⟨fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩, fun h => h⟩
        exact ⟨p.map f⟩
      · obtain ⟨⟨a, ha⟩⟩ := (hconn ⟨i.val, hi⟩).nonempty
        exact ⟨⟨a.1, ⟨a, ha, rfl⟩⟩⟩
    · rw [show B i = {u} from dif_neg hi]
      exact OMA.R_opg_high_connectivity_no_k_n_R2.induce_singleton_connected G u
  · have hij' : i ≠ j := (SimpleGraph.top_adj i j).mp hij
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · rw [show B i = Subtype.val '' B' ⟨i.val, hi⟩ from dif_pos hi,
          show B j = Subtype.val '' B' ⟨j.val, hj⟩ from dif_pos hj]
      have hne' : (⟨i.val, hi⟩ : Fin (n - 1)) ≠ ⟨j.val, hj⟩ := by
        intro heq
        exact hij' (Fin.ext (congrArg (fun x : Fin (n - 1) => x.val) heq))
      obtain ⟨a, ha, b, hb, h⟩ := hadj ⟨i.val, hi⟩ ⟨j.val, hj⟩ ((SimpleGraph.top_adj _ _).mpr hne')
      exact ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, h⟩
    · rw [show B i = Subtype.val '' B' ⟨i.val, hi⟩ from dif_pos hi,
          show B j = {u} from dif_neg hj]
      obtain ⟨a, ha⟩ := hne ⟨i.val, hi⟩
      have hmem : a.1 ∈ G.neighborFinset u := a.2
      exact ⟨a.1, ⟨a, ha, rfl⟩, u, rfl, ((SimpleGraph.mem_neighborFinset G u a.1).mp hmem).symm⟩
    · rw [show B i = {u} from dif_neg hi,
          show B j = Subtype.val '' B' ⟨j.val, hj⟩ from dif_pos hj]
      obtain ⟨b, hb⟩ := hne ⟨j.val, hj⟩
      have hmem : b.1 ∈ G.neighborFinset u := b.2
      exact ⟨u, rfl, b.1, ⟨b, hb, rfl⟩, (SimpleGraph.mem_neighborFinset G u b.1).mp hmem⟩
    · exfalso
      apply hij'
      apply Fin.ext
      omega

/-- A nonempty list forming an adjacency chain induces a connected subgraph. -/
lemma connected_induce_of_isChain {V : Type} (G : SimpleGraph V) :
    ∀ l : List V, l ≠ [] → l.IsChain G.Adj → (G.induce {x | x ∈ l}).Connected
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => by
    have hs : ({x | x ∈ [a]} : Set V) = {a} := by ext x; simp
    rw [hs]
    exact OMA.R_opg_high_connectivity_no_k_n_R2.induce_singleton_connected G a
  | a :: b :: t, _, hchain => by
    have hcons := List.isChain_cons.mp hchain
    have hab : G.Adj a b := hcons.1 b (by simp)
    have htail : (b :: t).IsChain G.Adj := hcons.2
    have hconn_tail := connected_induce_of_isChain G (b :: t) (List.cons_ne_nil b t) htail
    rw [SimpleGraph.connected_iff]
    let S : Set V := {x | x ∈ a :: b :: t}
    have hbS : b ∈ S := by simp [S]
    have hreach_b : ∀ z : ↥S, (G.induce S).Reachable z ⟨b, hbS⟩ := by
      rintro ⟨z, hz⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact (SimpleGraph.Walk.cons (show (G.induce S).Adj ⟨z, hz⟩ ⟨b, hbS⟩ from hab) .nil).reachable
      · obtain ⟨p⟩ := hconn_tail.preconnected ⟨z, hz'⟩ ⟨b, by simp⟩
        exact ⟨p.map (⟨fun w => ⟨w.1, List.mem_cons_of_mem a w.2⟩, fun h => h⟩ :
          G.induce {x | x ∈ b :: t} →g G.induce S)⟩
    refine ⟨fun x y => (hreach_b x).trans (hreach_b y).symm, ⟨⟨b, hbS⟩⟩⟩

/-- Existence of a longest `Nodup` adjacency chain in a nonempty finite graph. -/
lemma exists_max_nodup_chain {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : 0 < Fintype.card V) :
    ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj ∧
      ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ l.length := by
  classical
  have hnonempty : ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨[v], List.cons_ne_nil v [], List.nodup_singleton v, List.isChain_singleton v⟩
  let P : ℕ → Prop := fun k => ∃ l : List V, l.length = k ∧ l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj
  have hbound : ∀ k, P k → k ≤ Fintype.card V := by
    rintro k ⟨l, rfl, _, hnd, _⟩
    exact hnd.length_le_card
  have hex : ∃ k, P k := by
    obtain ⟨l, h1, h2, h3⟩ := hnonempty
    exact ⟨l.length, l, rfl, h1, h2, h3⟩
  let S := Finset.filter P (Finset.range (Fintype.card V + 1))
  have hS_ne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound k hk)), hk⟩⟩
  obtain ⟨kmax, hkmax_mem, hkmax_max⟩ := S.exists_max_image id hS_ne
  obtain ⟨_, l, rfl, hne, hnd, hch⟩ := Finset.mem_filter.mp hkmax_mem
  refine ⟨l, hne, hnd, hch, fun l' hnd' hch' => ?_⟩
  rcases eq_or_ne l' [] with rfl | hne'
  · simp
  · have hmem : l'.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnd'.length_le_card), l', rfl, hne', hnd', hch'⟩
    exact hkmax_max l'.length hmem

/-- Every nonempty graph with minimum degree at least `2` contains `K_3` as a minor. -/
lemma minor_k3_of_two_le_degree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : 0 < Fintype.card V) (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    IsMinor (⊤ : SimpleGraph (Fin 3)) G := by
  classical
  obtain ⟨l, hne, hnd, hch, hmax⟩ := exists_max_nodup_chain G hpos
  rcases l with _ | ⟨u, t⟩
  · exact absurd rfl hne
  rcases t with _ | ⟨v, rest⟩
  · have h2 : 0 < (G.neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg u
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp h2
    have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw
    have hwu : w ≠ u := (G.ne_of_adj huw).symm
    have hlen := hmax [w, u] (by simp [hwu]) (List.isChain_cons.mpr ⟨fun _ hy => by
      simp at hy; subst hy; exact huw.symm, List.isChain_singleton u⟩)
    simp at hlen
  · have hch_cons := List.isChain_cons.mp hch
    have huv : G.Adj u v := hch_cons.1 v (by simp)
    have hch_tail : (v :: rest).IsChain G.Adj := hch_cons.2
    have hcard_erase : 0 < ((G.neighborFinset u).erase v).card := by
      have hdeg_u := hdeg u
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg_u
      have hv_mem : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr huv
      rw [Finset.card_erase_of_mem hv_mem]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_erase
    have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hw).1
    have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_erase.mp hw).2
    have hw_mem : w ∈ u :: v :: rest := by
      by_contra hnot
      have hnd' : (w :: u :: v :: rest).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
      have hch' : (w :: u :: v :: rest).IsChain G.Adj :=
        List.isChain_cons.mpr ⟨fun _ hy => by simp at hy; subst hy; exact huw.symm, hch⟩
      have hlen := hmax (w :: u :: v :: rest) hnd' hch'
      simp at hlen
    have hw_rest : w ∈ rest := by
      rcases List.mem_cons.mp hw_mem with rfl | hmem'
      · exact absurd rfl (G.ne_of_adj huw)
      · rcases List.mem_cons.mp hmem' with rfl | hmem''
        · exact absurd rfl hw_ne_v
        · exact hmem''
    obtain ⟨r1, r2, hr⟩ := List.append_of_mem hw_rest
    let seg : List V := r1 ++ [w]
    have hseg_ne : seg ≠ [] := List.append_ne_nil_of_right_ne_nil r1 (List.cons_ne_nil w [])
    have hv_seg_ch : (v :: seg).IsChain G.Adj := by
      have heq : v :: rest = (v :: seg) ++ r2 := by
        simp [seg, hr, List.append_assoc]
      rw [heq] at hch_tail
      exact hch_tail.left_of_append
    have hseg_ch : seg.IsChain G.Adj := (List.isChain_cons.mp hv_seg_ch).2
    have hseg_conn := connected_induce_of_isChain G seg hseg_ne hseg_ch
    have hnd_seg : (u :: v :: seg).Nodup := by
      have heq : u :: v :: rest = (u :: v :: seg) ++ r2 := by
        simp [seg, hr, List.append_assoc]
      rw [heq] at hnd
      exact hnd.of_append_left
    let B : Fin 3 → Set V := ![{u}, {v}, {x | x ∈ seg}]
    refine ⟨B, fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact ⟨u, rfl⟩
      · exact ⟨v, rfl⟩
      · exact ⟨w, by change w ∈ seg; simp [seg]⟩
    · have hu_ne_v : u ≠ v := G.ne_of_adj huv
      have hu_not_seg : u ∉ seg := by
        intro hmem
        exact (List.nodup_cons.mp hnd_seg).1 (List.mem_cons_of_mem v hmem)
      have hv_not_seg : v ∉ seg := by
        intro hmem
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnd_seg).2).1 hmem
      fin_cases i <;> fin_cases j <;> simp [B]
      · exact absurd rfl hij
      · exact hu_ne_v
      · exact hu_not_seg
      · exact hu_ne_v.symm
      · exact absurd rfl hij
      · exact hv_not_seg
      · exact hu_not_seg
      · exact hv_not_seg
      · exact absurd rfl hij
    · fin_cases i
      · exact OMA.R_opg_high_connectivity_no_k_n_R2.induce_singleton_connected G u
      · exact OMA.R_opg_high_connectivity_no_k_n_R2.induce_singleton_connected G v
      · exact hseg_conn
    · have hij' : i ≠ j := (SimpleGraph.top_adj i j).mp hij
      let s0 := seg.head hseg_ne
      have hs0_mem : s0 ∈ seg := List.head_mem hseg_ne
      have hvs0 : G.Adj v s0 := (List.isChain_cons.mp hv_seg_ch).1 s0 (List.head?_eq_some_head hseg_ne ▸ rfl)
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij'
      · exact ⟨u, rfl, v, rfl, huv⟩
      · exact ⟨u, rfl, w, by change w ∈ seg; simp [seg], huw⟩
      · exact ⟨v, rfl, u, rfl, huv.symm⟩
      · exact absurd rfl hij'
      · exact ⟨v, rfl, s0, hs0_mem, hvs0⟩
      · exact ⟨w, by change w ∈ seg; simp [seg], u, rfl, huw.symm⟩
      · exact ⟨s0, hs0_mem, v, rfl, hvs0.symm⟩
      · exact absurd rfl hij'

/-- Mader base case `n = 3`: every nonempty graph with `|E| ≥ |V|` contains `K_3` as a minor. -/
lemma mader_three :
    ∀ m : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = m → 0 < m → m ≤ G.edgeFinset.card →
        IsMinor (⊤ : SimpleGraph (Fin 3)) G := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ G _ hcard hpos hedge
    classical
    by_cases hdeg : ∀ v : V, 2 ≤ G.degree v
    · exact minor_k3_of_two_le_degree G (hcard ▸ hpos) hdeg
    · push Not at hdeg
      obtain ⟨v, hv⟩ := hdeg
      have hv_le : G.degree v ≤ 1 := Nat.lt_succ_iff.mp hv
      have hm2 : 2 ≤ m := by
        by_contra hm_lt
        have hm1 : m = 1 := by omega
        have hV1 : Fintype.card V = 1 := hcard.trans hm1
        have he0 : G.edgeFinset.card = 0 := by
          have h2 : 2 * G.edgeFinset.card = ∑ x : V, G.degree x :=
            (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
          have hlt : ∀ x : V, G.degree x < 1 := fun x => by
            have := G.degree_lt_card_verts x
            omega
          have hzero : ∑ x : V, G.degree x = 0 :=
            Finset.sum_eq_zero (fun x _ => Nat.lt_one_iff.mp (hlt x))
          omega
        omega
      let S : Set V := ({v} : Set V)ᶜ
      have hcardS : Fintype.card S = m - 1 := by
        have hv1 : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
        rw [Fintype.card_compl_set, hv1, hcard]
      have hposS : 0 < m - 1 := by omega
      have hedgeS : m - 1 ≤ (G.induce S).edgeFinset.card := by
        have h1 : (G.induce S).edgeFinset.card = (G.deleteIncidenceSet v).edgeFinset.card :=
          SimpleGraph.card_edgeFinset_induce_compl_singleton G v
        have h2 : (G.deleteIncidenceSet v).edgeFinset.card = G.edgeFinset.card - G.degree v :=
          SimpleGraph.card_edgeFinset_deleteIncidenceSet G v
        omega
      have hm_lt : m - 1 < m := by omega
      exact minor_of_minor_induce S (ih (m - 1) hm_lt S (G.induce S) hcardS hposS hedgeS)

/-- Contracting edge `u v` by removing `v` and redirecting its incidences to `u`. -/
def contractGraph {V : Type} (G : SimpleGraph V) (u v : V) : SimpleGraph {x : V // x ≠ v} where
  Adj x y := x ≠ y ∧ (G.Adj x.1 y.1 ∨ (x.1 = u ∧ G.Adj v y.1) ∨ (y.1 = u ∧ G.Adj x.1 v))
  symm := ⟨by
    rintro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma contractGraph_adj {V : Type} (G : SimpleGraph V) (u v : V) (x y : {x : V // x ≠ v}) :
    (contractGraph G u v).Adj x y ↔
      x ≠ y ∧ (G.Adj x.1 y.1 ∨ (x.1 = u ∧ G.Adj v y.1) ∨ (y.1 = u ∧ G.Adj x.1 v)) :=
  Iff.rfl

instance {V : Type} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    DecidableRel (contractGraph G u v).Adj := by
  intro x y
  dsimp [contractGraph]
  infer_instance

/-- Lifting a minor of `contractGraph G u v` back to `G` when `G.Adj u v`. -/
lemma minor_of_minor_contract {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) (hm : IsMinor H (contractGraph G u v)) :
    IsMinor H G := by
  classical
  rcases hm with ⟨B', hne, hdisj, hconn, hadj⟩
  let u' : {x : V // x ≠ v} := ⟨u, huv.ne⟩
  let B : W → Set V := fun w =>
    if u' ∈ B' w then insert v (Subtype.val '' B' w) else Subtype.val '' B' w
  refine ⟨B, fun w => ?_, fun w w' hw => ?_, fun w => ?_, fun w w' hw => ?_⟩
  · by_cases huw : u' ∈ B' w
    · rw [show B w = insert v (Subtype.val '' B' w) from if_pos huw]
      exact ⟨v, Set.mem_insert v _⟩
    · rw [show B w = Subtype.val '' B' w from if_neg huw]
      exact (hne w).image _
  · have hdisj_img : Disjoint (Subtype.val '' B' w) (Subtype.val '' B' w') := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact Set.disjoint_left.mp (hdisj w w' hw) ha (Subtype.ext hab ▸ hb)
    have hv_not : ∀ S : Set {x : V // x ≠ v}, v ∉ Subtype.val '' S := by
      rintro S ⟨a, _, ha⟩
      exact a.2 ha
    by_cases h1 : u' ∈ B' w <;> by_cases h2 : u' ∈ B' w'
    · exfalso
      exact Set.disjoint_left.mp (hdisj w w' hw) h1 h2
    · rw [show B w = insert v (Subtype.val '' B' w) from if_pos h1,
          show B w' = Subtype.val '' B' w' from if_neg h2, Set.disjoint_insert_left]
      exact ⟨hv_not (B' w'), hdisj_img⟩
    · rw [show B w = Subtype.val '' B' w from if_neg h1,
          show B w' = insert v (Subtype.val '' B' w') from if_pos h2, Set.disjoint_insert_right]
      exact ⟨hv_not (B' w), hdisj_img⟩
    · rw [show B w = Subtype.val '' B' w from if_neg h1,
          show B w' = Subtype.val '' B' w' from if_neg h2]
      exact hdisj_img
  · by_cases huw : u' ∈ B' w
    · rw [show B w = insert v (Subtype.val '' B' w) from if_pos huw]
      let S := insert v (Subtype.val '' B' w)
      rw [SimpleGraph.connected_iff]
      have huS : u ∈ S := Set.mem_insert_of_mem v ⟨u', huw, rfl⟩
      have hvS : v ∈ S := Set.mem_insert v _
      have lift_reach : ∀ {a b : ↥(B' w)},
          ((contractGraph G u v).induce (B' w)).Walk a b →
          (G.induce S).Reachable ⟨a.1.1, Set.mem_insert_of_mem v ⟨a.1, a.2, rfl⟩⟩
            ⟨b.1.1, Set.mem_insert_of_mem v ⟨b.1, b.2, rfl⟩⟩ := by
        intro a b p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          have hab' := (contractGraph_adj G u v a.1 b.1).mp hab
          have haS : a.1.1 ∈ S := Set.mem_insert_of_mem v ⟨a.1, a.2, rfl⟩
          have hbS : b.1.1 ∈ S := Set.mem_insert_of_mem v ⟨b.1, b.2, rfl⟩
          rcases hab'.2 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨a.1.1, haS⟩ ⟨b.1.1, hbS⟩ from h1)).trans ih
          · have hav : G.Adj a.1.1 v := h1.symm ▸ huv
            have hvb : G.Adj v b.1.1 := h2
            exact ((SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨a.1.1, haS⟩ ⟨v, hvS⟩ from hav)).trans
              (SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨v, hvS⟩ ⟨b.1.1, hbS⟩ from hvb))).trans ih
          · have hav : G.Adj a.1.1 v := h2
            have hvb : G.Adj v b.1.1 := h1.symm ▸ huv.symm
            exact ((SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨a.1.1, haS⟩ ⟨v, hvS⟩ from hav)).trans
              (SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨v, hvS⟩ ⟨b.1.1, hbS⟩ from hvb))).trans ih
      have hreach_u : ∀ z : ↥S, (G.induce S).Reachable z ⟨u, huS⟩ := by
        rintro ⟨z, hz⟩
        rcases Set.mem_insert_iff.mp hz with rfl | ⟨a, ha, rfl⟩
        · exact SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨z, hz⟩ ⟨u, huS⟩ from huv.symm)
        · obtain ⟨p⟩ := (hconn w).preconnected ⟨a, ha⟩ ⟨u', huw⟩
          exact lift_reach p
      exact ⟨fun x y => (hreach_u x).trans (hreach_u y).symm, ⟨⟨u, huS⟩⟩⟩
    · rw [show B w = Subtype.val '' B' w from if_neg huw, SimpleGraph.connected_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
        obtain ⟨p⟩ := (hconn w).preconnected ⟨a, ha⟩ ⟨b, hb⟩
        let f : (contractGraph G u v).induce (B' w) →g G.induce (Subtype.val '' B' w) :=
          ⟨fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩, fun {x y} hxy => by
            have hxy' := (contractGraph_adj G u v x.1 y.1).mp hxy
            rcases hxy'.2 with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1
            · exact absurd ((Subtype.ext h1 : x.1 = u') ▸ x.2) huw
            · exact absurd ((Subtype.ext h1 : y.1 = u') ▸ y.2) huw⟩
        exact ⟨p.map f⟩
      · obtain ⟨⟨a, ha⟩⟩ := (hconn w).nonempty
        exact ⟨⟨a.1, ⟨a, ha, rfl⟩⟩⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := hadj w w' hw
    have hab' := (contractGraph_adj G u v a b).mp hab
    have hmem : ∀ {z : {x : V // x ≠ v}} {y : W}, z ∈ B' y → z.1 ∈ B y := by
      intro z y hz
      by_cases hy : u' ∈ B' y
      · rw [show B y = insert v (Subtype.val '' B' y) from if_pos hy]
        exact Set.mem_insert_of_mem v ⟨z, hz, rfl⟩
      · rw [show B y = Subtype.val '' B' y from if_neg hy]
        exact ⟨z, hz, rfl⟩
    rcases hab'.2 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a.1, hmem ha, b.1, hmem hb, h1⟩
    · have hau : a = u' := Subtype.ext h1
      refine ⟨v, ?_, b.1, hmem hb, h2⟩
      rw [show B w = insert v (Subtype.val '' B' w) from if_pos (hau ▸ ha)]
      exact Set.mem_insert v _
    · have hbu : b = u' := Subtype.ext h1
      refine ⟨a.1, hmem ha, v, ?_, h2⟩
      rw [show B w' = insert v (Subtype.val '' B' w') from if_pos (hbu ▸ hb)]
      exact Set.mem_insert v _

/-- Edge count bound for `contractGraph G u v`: at most `1 + |N(u) ∩ N(v)|` edges are lost. -/
lemma card_edgeFinset_le_contract {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    G.edgeFinset.card ≤ (contractGraph G u v).edgeFinset.card + 1 +
      (G.neighborFinset u ∩ G.neighborFinset v).card := by
  let V' := {x : V // x ≠ v}
  let u' : V' := ⟨u, huv.ne⟩
  let f : V → V' := fun x => if hx : x = v then u' else ⟨x, hx⟩
  let common := G.neighborFinset u ∩ G.neighborFinset v
  let E1 : Finset (Sym2 V) := {s(u, v)}
  let E2 : Finset (Sym2 V) := common.image (fun w => s(v, w))
  let E3 : Finset (Sym2 V) := G.edgeFinset \ (E1 ∪ E2)
  have hsub : G.edgeFinset ⊆ E1 ∪ E2 ∪ E3 := by
    intro e he
    by_cases h12 : e ∈ E1 ∪ E2
    · exact Finset.mem_union_left E3 h12
    · exact Finset.mem_union_right (E1 ∪ E2) (Finset.mem_sdiff.mpr ⟨he, h12⟩)
  have hcard_union : G.edgeFinset.card ≤ E1.card + E2.card + E3.card :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hE1 : E1.card = 1 := Finset.card_singleton _
  have hE2 : E2.card ≤ common.card := Finset.card_image_le
  have hf_eq : ∀ {a b : V}, f a = f b → a = b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a b hab
    by_cases ha : a = v <;> by_cases hb : b = v
    · exact Or.inl (ha.trans hb.symm)
    · simp only [f, dif_pos ha, dif_neg hb] at hab
      exact Or.inr (Or.inr ⟨ha, congrArg Subtype.val hab.symm⟩)
    · simp only [f, dif_neg ha, dif_pos hb] at hab
      exact Or.inr (Or.inl ⟨congrArg Subtype.val hab, hb⟩)
    · simp only [f, dif_neg ha, dif_neg hb] at hab
      exact Or.inl (congrArg Subtype.val hab)
  have hf_map : ∀ e ∈ E3, Sym2.map f e ∈ (contractGraph G u v).edgeFinset := by
    intro e he
    have he_mem := (Finset.mem_sdiff.mp he).1
    have he_not := (Finset.mem_sdiff.mp he).2
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he_mem
      have hne_uv : s(a, b) ≠ s(u, v) :=
        fun h => he_not (Finset.mem_union_left E2 (Finset.mem_singleton.mpr h))
      have hfne : f a ≠ f b := by
        intro hfab
        rcases hf_eq hfab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact G.loopless.irrefl _ hab
        · exact hne_uv rfl
        · exact hne_uv Sym2.eq_swap
      rw [SimpleGraph.mem_edgeFinset]
      refine (contractGraph_adj G u v (f a) (f b)).mpr ⟨hfne, ?_⟩
      by_cases ha : a = v <;> by_cases hb : b = v
      · exact absurd (ha.trans hb.symm) (G.ne_of_adj hab)
      · simp only [f, dif_pos ha, dif_neg hb]
        exact Or.inr (Or.inl ⟨rfl, ha ▸ hab⟩)
      · simp only [f, dif_neg ha, dif_pos hb]
        exact Or.inr (Or.inr ⟨rfl, hb ▸ hab⟩)
      · simp only [f, dif_neg ha, dif_neg hb]
        exact Or.inl hab
  have haux : ∀ {a b c d : V}, G.Adj a b → G.Adj c d →
      s(a, b) ∉ E1 ∪ E2 → s(c, d) ∉ E1 ∪ E2 → f a = f c → f b = f d → s(a, b) = s(c, d) := by
    intro a b c d hab hcd h1 h2 hac hbd
    have hcomm : ∀ {w : V}, G.Adj u w → G.Adj v w → s(v, w) ∈ E1 ∪ E2 := by
      intro w huw hvw
      apply Finset.mem_union_right E1
      exact Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G u w).mpr huw,
         (SimpleGraph.mem_neighborFinset G v w).mpr hvw⟩, rfl⟩
    rcases hf_eq hac with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hf_eq hbd with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (by rw [Sym2.eq_swap]; exact hcomm hab.symm hcd.symm) h2
    · exact absurd (by rw [Sym2.eq_swap]; exact hcomm hcd.symm hab.symm) h1
    · exact absurd (hcomm hab hcd) h2
    · exact absurd hab (G.loopless.irrefl _)
    · exact absurd (Finset.mem_union_left E2 (Finset.mem_singleton.mpr rfl)) h1
    · exact absurd (hcomm hcd hab) h1
    · exact absurd (Finset.mem_union_left E2 (Finset.mem_singleton.mpr Sym2.eq_swap)) h1
    · exact absurd hab (G.loopless.irrefl _)
  have hf_inj : Set.InjOn (Sym2.map f) (E3 : Set (Sym2 V)) := by
    intro e1 he1 e2 he2 hmap
    have he1_mem := (Finset.mem_sdiff.mp he1).1
    have he1_not := (Finset.mem_sdiff.mp he1).2
    have he2_mem := (Finset.mem_sdiff.mp he2).1
    have he2_not := (Finset.mem_sdiff.mp he2).2
    induction e1 using Sym2.ind with
    | _ a b =>
      induction e2 using Sym2.ind with
      | _ c d =>
        have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he1_mem
        have hcd : G.Adj c d := SimpleGraph.mem_edgeFinset.mp he2_mem
        rw [Sym2.map_mk, Sym2.map_mk] at hmap
        have hpair := (@Sym2.mk_eq_mk_iff _ (f a, f b) (f c, f d)).mp hmap
        rcases hpair with heq | heq
        · exact haux hab hcd he1_not he2_not
            (congrArg Prod.fst heq) (congrArg Prod.snd heq)
        · have he2_not' : s(d, c) ∉ E1 ∪ E2 := by
            rw [Sym2.eq_swap]; exact he2_not
          exact (haux hab hcd.symm he1_not he2_not'
            (congrArg Prod.fst heq) (congrArg Prod.snd heq)).trans Sym2.eq_swap
  have hE3 : E3.card ≤ (contractGraph G u v).edgeFinset.card :=
    Finset.card_le_card_of_injOn (Sym2.map f) (fun e he => hf_map e he) hf_inj
  dsimp only [common] at hE2
  omega

/-- Mader's theorem for all `n ≥ 3`. -/
lemma mader_ge_three :
    ∀ n : ℕ, 3 ≤ n →
      ∀ m : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = m → 0 < m → 2 ^ (n - 3) * m ≤ G.edgeFinset.card →
          IsMinor (⊤ : SimpleGraph (Fin n)) G := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih_n =>
    intro hn
    rcases eq_or_lt_of_le hn with h3 | hgt3
    · have hn2 : n = 2 := by omega
      subst hn2
      intro m V _ G _ hcard hpos hedge
      rw [show (2 + 1) - 3 = 0 from rfl, pow_zero, one_mul] at hedge
      exact mader_three m V G hcard hpos hedge
    · have hn3 : 3 ≤ n := by omega
      have ih_prev := ih_n hn3
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih_m =>
        intro V _ G _ hcard hpos hedge
        classical
        have hedge_pos : 0 < G.edgeFinset.card := by
          have hpow : 1 ≤ 2 ^ (n + 1 - 3) := Nat.one_le_pow _ 2 (by omega)
          nlinarith
        by_cases hcase : ∃ u v : V, G.Adj u v ∧
            (G.neighborFinset u ∩ G.neighborFinset v).card < 2 ^ (n + 1 - 3)
        · obtain ⟨u, v, huv, hcomm⟩ := hcase
          let V' := {x : V // x ≠ v}
          let G' := contractGraph G u v
          have hm2 : 2 ≤ m := by
            have h1lt : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv.ne⟩
            omega
          have hcard' : Fintype.card V' = m - 1 := by
            have hne_set : Fintype.card {x : V // x ≠ v} = Fintype.card V - Fintype.card {x : V // x = v} :=
              Fintype.card_subtype_compl (fun x => x = v)
            have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
            rw [h1] at hne_set
            exact hne_set.trans (by omega)
          have hpos' : 0 < m - 1 := by omega
          have hlt' : m - 1 < m := by omega
          have hmul : 2 ^ (n + 1 - 3) * (m - 1) + 2 ^ (n + 1 - 3) = 2 ^ (n + 1 - 3) * m := by
            cases m with
            | zero => omega
            | succ m' => simp [Nat.mul_succ]
          have hedge_contract := card_edgeFinset_le_contract G huv
          have hedge' : 2 ^ (n + 1 - 3) * (m - 1) ≤ G'.edgeFinset.card := by
            dsimp only [G']
            omega
          exact minor_of_minor_contract huv (ih_m (m - 1) hlt' V' G' hcard' hpos' hedge')
        · push Not at hcase
          obtain ⟨e, he⟩ := Finset.card_pos.mp hedge_pos
          induction e using Sym2.ind with
          | _ u0 v0 =>
            have huv0 : G.Adj u0 v0 := SimpleGraph.mem_edgeFinset.mp he
            let S : Set V := (G.neighborFinset u0 : Set V)
            let H := G.induce S
            have hposW : 0 < Fintype.card S :=
              Fintype.card_pos_iff.mpr ⟨⟨v0, (SimpleGraph.mem_neighborFinset G u0 v0).mpr huv0⟩⟩
            have hdegW : ∀ w : S, 2 ^ (n + 1 - 3) ≤ H.degree w := by
              intro w
              have huw : G.Adj u0 w.1 := (SimpleGraph.mem_neighborFinset G u0 w.1).mp w.2
              have hcommon := hcase u0 w.1 huw
              have hsub : G.neighborFinset u0 ∩ G.neighborFinset w.1 ⊆
                  (H.neighborFinset w).image Subtype.val := by
                intro z hz
                have hz1 : z ∈ G.neighborFinset u0 := (Finset.mem_inter.mp hz).1
                have hz2 : z ∈ G.neighborFinset w.1 := (Finset.mem_inter.mp hz).2
                have hwz : G.Adj w.1 z := (SimpleGraph.mem_neighborFinset G w.1 z).mp hz2
                refine Finset.mem_image.mpr ⟨⟨z, hz1⟩, ?_, rfl⟩
                exact (SimpleGraph.mem_neighborFinset H w ⟨z, hz1⟩).mpr hwz
              have hle : (G.neighborFinset u0 ∩ G.neighborFinset w.1).card ≤ H.degree w := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact (Finset.card_le_card hsub).trans Finset.card_image_le
              exact hcommon.trans hle
            have hsum : 2 ^ (n + 1 - 3) * Fintype.card S ≤ 2 * H.edgeFinset.card := by
              have hs : ∑ _ : S, 2 ^ (n + 1 - 3) ≤ ∑ w : S, H.degree w :=
                Finset.sum_le_sum (fun w _ => hdegW w)
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
                SimpleGraph.sum_degrees_eq_twice_card_edges H] at hs
              exact hs
            have hpow : 2 ^ (n + 1 - 3) = 2 * 2 ^ (n - 3) := by
              rw [show n + 1 - 3 = (n - 3) + 1 by omega, pow_succ, mul_comm]
            have hedgeW : 2 ^ (n - 3) * Fintype.card S ≤ H.edgeFinset.card := by
              rw [hpow, mul_assoc] at hsum
              omega
            have hminorH : IsMinor (⊤ : SimpleGraph (Fin n)) H :=
              ih_prev (Fintype.card S) S H rfl hposW hedgeW
            exact minor_succ_of_minor_neighbor G u0 (by omega) hminorH

end OMA.P_opg_high_connectivity_no_k_n_R2_H1

theorem OMA.solution : OMA.R_opg_high_connectivity_no_k_n_R2.H1 := by
  intro n hn V _ G _ hpos hedge
  exact OMA.P_opg_high_connectivity_no_k_n_R2_H1.mader_ge_three n hn (Fintype.card V) V G rfl hpos hedge
