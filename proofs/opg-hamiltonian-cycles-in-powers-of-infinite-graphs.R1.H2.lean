import OMAReductions.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1

-- Credit: @longvvy

namespace OMA.P_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1_H2

open OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs
open SimpleGraph

private lemma exists_min_connected {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.Connected ∧
      ∀ u v : V, T.Adj u v → ¬ (T.deleteEdges {s(u, v)}).Connected := by
  classical
  let P : ℕ → Prop := fun k => ∃ T : SimpleGraph V, T ≤ G ∧ T.Connected ∧ T.edgeFinset.card = k
  have hP : ∃ k, P k := ⟨G.edgeFinset.card, G, le_rfl, hG, rfl⟩
  obtain ⟨T, hTG, hTc, hTcard⟩ := Nat.find_spec hP
  refine ⟨T, hTG, hTc, fun u v huv hconn => ?_⟩
  let T' := T.deleteEdges {s(u, v)}
  have hT'T : T' ≤ T := deleteEdges_le _
  have hT'G : T' ≤ G := hT'T.trans hTG
  have hmem : s(u, v) ∈ T.edgeFinset := mem_edgeFinset.mpr huv
  have hnmem : s(u, v) ∉ T'.edgeFinset := by
    simp [T', mem_edgeFinset]
  have hsub : T'.edgeFinset ⊂ T.edgeFinset := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨s(u, v), hmem, hnmem⟩
    · intro e he
      rw [mem_edgeFinset] at he ⊢
      exact Sym2.inductionOn e (fun a b hab => hT'T hab) he
  have hlt : T'.edgeFinset.card < Nat.find hP := by
    rw [← hTcard]
    exact Finset.card_lt_card hsub
  exact Nat.find_min hP hlt ⟨T', hT'G, hconn, by convert rfl⟩

private lemma reach_split_aux {V : Type} {T : SimpleGraph V} {u v w u0 : V}
    (hu0 : u0 = u) (q : T.Walk w u0) :
    (T.deleteEdges {s(u, v)}).Reachable u w ∨ (T.deleteEdges {s(u, v)}).Reachable v w := by
  induction q with
  | nil => subst hu0; exact Or.inl (Reachable.refl _)
  | @cons x y z hxy _ ih =>
    have ih' := ih hu0
    by_cases heq : s(x, y) = s(u, v)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Reachable.refl _)
      · exact Or.inr (Reachable.refl _)
    · have hyx : (T.deleteEdges {s(u, v)}).Adj y x := by
        simp [deleteEdges_adj, hxy.symm, Sym2.eq_swap, heq]
      rcases ih' with hu | hv
      · exact Or.inl (hu.trans hyx.reachable)
      · exact Or.inr (hv.trans hyx.reachable)

private lemma deleteEdges_reach_split {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hTc : T.Connected)
    (hmin : ∀ a b : V, T.Adj a b → ¬ (T.deleteEdges {s(a, b)}).Connected)
    {u v : V} (huv : T.Adj u v) :
    let T' := T.deleteEdges {s(u, v)}
    (∀ w : V, T'.Reachable u w ∨ T'.Reachable v w) ∧ ¬ T'.Reachable u v := by
  intro T'
  have hnot : ¬ T'.Reachable u v := by
    intro hreach
    apply hmin u v huv
    rw [connected_iff]
    refine ⟨fun a b => ?_, hTc.nonempty⟩
    obtain ⟨wab⟩ := hTc a b
    induction wab with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      have hxy' : T'.Reachable x y := by
        by_cases heq : s(x, y) = s(u, v)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach
          · exact hreach.symm
        · exact Adj.reachable (by simp [T', deleteEdges_adj, hxy, heq])
      exact hxy'.trans ih
  refine ⟨fun w => ?_, hnot⟩
  obtain ⟨q⟩ := hTc w u
  exact reach_split_aux rfl q

private lemma induce_reachable_connected {V : Type} (T T' : SimpleGraph V)
    (hT' : T' ≤ T) (r : V) :
    (T.induce {w | T'.Reachable r w}).Connected := by
  rw [connected_iff]
  refine ⟨fun a b => ?_, ⟨⟨r, Reachable.refl r⟩⟩⟩
  obtain ⟨w⟩ := a.2.symm.trans b.2
  have lift : ∀ {x z : V} (wxz : T'.Walk x z) (hx : T'.Reachable r x),
      (T.induce {w | T'.Reachable r w}).Walk ⟨x, hx⟩ ⟨z, hx.trans wxz.reachable⟩ := by
    intro x z wxz hx
    induction wxz with
    | nil => exact Walk.nil
    | @cons p q s hpq rest ih =>
      have hq : T'.Reachable r q := hx.trans hpq.reachable
      exact Walk.cons (show (T.induce {w | T'.Reachable r w}).Adj ⟨p, hx⟩ ⟨q, hq⟩ from hT' hpq) (ih hq)
  exact ⟨lift w a.2⟩

private lemma adj_edist_le {V : Type} {T : SimpleGraph V} {x y : V} (h : T.Adj x y) :
    T.edist x y ≤ 1 := by
  simpa using (Walk.cons h Walk.nil).edist_le

private lemma hom_edist_le {V W : Type} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (x y : V) : G.edist (f x) (f y) ≤ H.edist x y := by
  by_cases htop : H.edist x y = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
    rw [← hw, ← Walk.length_map f]
    exact (w.map f).edist_le

private lemma edist_le_of_le {V : Type} {T G : SimpleGraph V} (h : T ≤ G) (x y : V) :
    G.edist x y ≤ T.edist x y :=
  hom_edist_le ⟨id, fun hxy => h hxy⟩ x y

private lemma edist_induce_le {V : Type} (T : SimpleGraph V) (S : Set V) (x y : S) :
    T.edist x.1 y.1 ≤ (T.induce S).edist x y :=
  hom_edist_le ⟨Subtype.val, fun hxy => hxy⟩ x y

private lemma exists_adj_of_two_le {V : Type} [Fintype V] (T : SimpleGraph V)
    (hTc : T.Connected) (hcard : 2 ≤ Fintype.card V) (u : V) :
    ∃ u' : V, T.Adj u u' := by
  have hne : ∃ v : V, v ≠ u := by
    by_contra! h
    have : Subsingleton V := ⟨fun a b => by rw [h a, h b]⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr ‹_›
    omega
  obtain ⟨v, hvu⟩ := hne
  obtain ⟨w⟩ := hTc u v
  cases w with
  | nil => exact absurd rfl hvu
  | @cons _ y _ huy _ => exact ⟨y, huy⟩

private lemma card_subtype_lt_of_not_mem {V : Type} [Fintype V] [DecidableEq V]
    (S : Set V) [Fintype S] {v : V} (hv : v ∉ S) :
    Fintype.card S < Fintype.card V := by
  classical
  have heq : Fintype.card S = (Finset.univ.filter (· ∈ S)).card := by
    rw [← Fintype.card_coe (Finset.univ.filter (· ∈ S))]
    refine Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
      fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  rw [heq, ← Finset.card_univ (α := V)]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq' => ?_⟩)
  have hv' : v ∈ Finset.univ.filter (· ∈ S) := by
    rw [heq']
    exact Finset.mem_univ v
  simp [hv] at hv'

private lemma sekanina_path :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (T : SimpleGraph V), T.Connected →
      (∀ a b : V, T.Adj a b → ¬ (T.deleteEdges {s(a, b)}).Connected) →
      ∀ u v : V, T.Adj u v →
      ∃ L : List V, L.Nodup ∧ (∀ x : V, x ∈ L) ∧
        L.head? = some u ∧ L.getLast? = some v ∧
        ∀ i : ℕ, (hi : i + 1 < L.length) → T.edist L[i] L[i + 1] ≤ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ hcard T hTc hmin u v huv
    classical
    let T' := T.deleteEdges {s(u, v)}
    obtain ⟨hsplit, hnot⟩ := deleteEdges_reach_split T hTc hmin huv
    let S1 : Set V := {w | T'.Reachable u w}
    let S2 : Set V := {w | T'.Reachable v w}
    have hdisj : Disjoint S1 S2 := by
      rw [Set.disjoint_left]
      intro w hw1 hw2
      exact hnot (hw1.trans hw2.symm)
    have hS1c : (T.induce S1).Connected := induce_reachable_connected T T' (deleteEdges_le _) u
    have hS2c : (T.induce S2).Connected := induce_reachable_connected T T' (deleteEdges_le _) v
    have hcard1 : Fintype.card S1 < n := by
      rw [← hcard]
      exact card_subtype_lt_of_not_mem S1 hnot
    have hcard2 : Fintype.card S2 < n := by
      rw [← hcard]
      exact card_subtype_lt_of_not_mem S2 (fun h => hnot h.symm)
    let u1 : S1 := ⟨u, Reachable.refl u⟩
    let v2 : S2 := ⟨v, Reachable.refl v⟩
    have build1 : ∃ L1 : List S1, L1.Nodup ∧ (∀ x : S1, x ∈ L1) ∧
        L1.head? = some u1 ∧
        (∃ u1' : S1, L1.getLast? = some u1' ∧ T.edist u1'.1 u ≤ 1) ∧
        (∀ i : ℕ, (hi : i + 1 < L1.length) → T.edist L1[i].1 L1[i + 1].1 ≤ 3) := by
      by_cases hc1 : Fintype.card S1 ≤ 1
      · refine ⟨[u1], List.nodup_singleton u1, fun x => ?_, rfl, ⟨u1, rfl, by simp [u1]⟩, fun i hi => by simp at hi⟩
        have : Subsingleton S1 := Fintype.card_le_one_iff_subsingleton.mp hc1
        rw [Subsingleton.elim x u1]
        simp
      · obtain ⟨T1, hT1le, hT1c, hT1min⟩ := exists_min_connected (T.induce S1) hS1c
        obtain ⟨u1', hu1'⟩ := exists_adj_of_two_le T1 hT1c (by omega) u1
        obtain ⟨L1, hnd1, hmem1, hhead1, hlast1, hadj1⟩ :=
          ih (Fintype.card S1) hcard1 S1 rfl T1 hT1c hT1min u1 u1' hu1'
        refine ⟨L1, hnd1, hmem1, hhead1, ⟨u1', hlast1, ?_⟩, fun i hi => ?_⟩
        · exact adj_edist_le (SimpleGraph.Adj.symm (hT1le hu1'))
        · exact (edist_induce_le T S1 _ _).trans ((edist_le_of_le hT1le _ _).trans (hadj1 i hi))
    have build2 : ∃ L2 : List S2, L2.Nodup ∧ (∀ x : S2, x ∈ L2) ∧
        (∃ v2' : S2, L2.head? = some v2' ∧ T.edist v v2'.1 ≤ 1) ∧
        L2.getLast? = some v2 ∧
        (∀ i : ℕ, (hi : i + 1 < L2.length) → T.edist L2[i].1 L2[i + 1].1 ≤ 3) := by
      by_cases hc2 : Fintype.card S2 ≤ 1
      · refine ⟨[v2], List.nodup_singleton v2, fun x => ?_, ⟨v2, rfl, by simp [v2]⟩, rfl, fun i hi => by simp at hi⟩
        have : Subsingleton S2 := Fintype.card_le_one_iff_subsingleton.mp hc2
        rw [Subsingleton.elim x v2]
        simp
      · obtain ⟨T2, hT2le, hT2c, hT2min⟩ := exists_min_connected (T.induce S2) hS2c
        obtain ⟨v2', hv2'⟩ := exists_adj_of_two_le T2 hT2c (by omega) v2
        obtain ⟨L2, hnd2, hmem2, hhead2, hlast2, hadj2⟩ :=
          ih (Fintype.card S2) hcard2 S2 rfl T2 hT2c hT2min v2' v2 (SimpleGraph.Adj.symm hv2')
        refine ⟨L2, hnd2, hmem2, ⟨v2', hhead2, ?_⟩, hlast2, fun i hi => ?_⟩
        · exact adj_edist_le (hT2le hv2')
        · exact (edist_induce_le T S2 _ _).trans ((edist_le_of_le hT2le _ _).trans (hadj2 i hi))
    obtain ⟨L1, hnd1, hmem1, hhead1, ⟨u1', hlast1, hu1'd⟩, hadj1⟩ := build1
    obtain ⟨L2, hnd2, hmem2, ⟨v2', hhead2, hv2'd⟩, hlast2, hadj2⟩ := build2
    let A1 := L1.map Subtype.val
    let A2 := L2.map Subtype.val
    have hA1nd : A1.Nodup := hnd1.map Subtype.val_injective
    have hA2nd : A2.Nodup := hnd2.map Subtype.val_injective
    have hA12disj : A1.Disjoint A2 := by
      intro w hw1 hw2
      rw [List.mem_map] at hw1 hw2
      obtain ⟨x1, _, rfl⟩ := hw1
      obtain ⟨x2, _, hx2⟩ := hw2
      exact Set.disjoint_left.mp hdisj x1.2 (hx2 ▸ x2.2)
    refine ⟨A1 ++ A2, hA1nd.append hA2nd hA12disj, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [List.mem_append]
      rcases hsplit x with hx | hx
      · exact Or.inl (List.mem_map.mpr ⟨⟨x, hx⟩, hmem1 _, rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨⟨x, hx⟩, hmem2 _, rfl⟩)
    · have hA1ne : A1 ≠ [] := by
        intro h
        have : L1 = [] := List.map_eq_nil_iff.mp h
        simp [this] at hhead1
      rw [List.head?_append_of_ne_nil _ hA1ne]
      dsimp [A1]
      rw [List.head?_map, hhead1]
      rfl
    · have hA2ne : A2 ≠ [] := by
        intro h
        have : L2 = [] := List.map_eq_nil_iff.mp h
        simp [this] at hlast2
      rw [List.getLast?_append_of_ne_nil _ hA2ne]
      dsimp [A2]
      rw [List.getLast?_map, hlast2]
      rfl
    · intro i hi
      rw [List.length_append] at hi
      by_cases hi1 : i + 1 < A1.length
      · have hi1' : i + 1 < L1.length := by simpa [A1] using hi1
        rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
        simpa [A1] using hadj1 i hi1'
      · by_cases hi_eq : i + 1 = A1.length
        · have hiL1 : i < L1.length := by simp [A1] at hi_eq; omega
          have h0L2 : 0 < L2.length := by
            by_contra! h0
            have : L2 = [] := List.length_eq_zero_iff.mp (by omega)
            simp [this] at hhead2
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hlast_eq : L1[i] = u1' := by
            have := List.getLast?_eq_getElem? (l := L1)
            rw [hlast1] at this
            have hlen : L1.length - 1 = i := by simp [A1] at hi_eq; omega
            rw [hlen, List.getElem?_eq_getElem hiL1] at this
            exact Option.some.inj this.symm
          have hhead_eq : L2[0] = v2' := by
            have := List.head?_eq_getElem? (l := L2)
            rw [hhead2, List.getElem?_eq_getElem h0L2] at this
            exact Option.some.inj this.symm
          have hidx0 : i + 1 - A1.length = 0 := by omega
          simp only [A1, A2, List.getElem_map, hlast_eq, hidx0, hhead_eq]
          calc T.edist u1'.1 v2'.1
              ≤ T.edist u1'.1 u + T.edist u v2'.1 := SimpleGraph.edist_triangle
            _ ≤ T.edist u1'.1 u + (T.edist u v + T.edist v v2'.1) :=
                add_le_add le_rfl SimpleGraph.edist_triangle
            _ ≤ 1 + (1 + 1) := add_le_add hu1'd (add_le_add (adj_edist_le huv) hv2'd)
            _ = 3 := by norm_num
        · have hi2 : A1.length ≤ i := by omega
          have hj : i - A1.length + 1 < L2.length := by
            simp only [A1, A2, List.length_map] at hi hi2 ⊢
            omega
          rw [List.getElem_append_right hi2, List.getElem_append_right (by omega)]
          have hidx : i + 1 - A1.length = i - A1.length + 1 := by omega
          simp only [A2, List.getElem_map, hidx]
          exact hadj2 (i - A1.length) hj

theorem proof : OMA.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1.H2 := by
  intro V _ _ G hcard hGc
  classical
  obtain ⟨T, hTG, hTc, hTmin⟩ := exists_min_connected G hGc
  have h2 : 2 ≤ Fintype.card V := by omega
  obtain ⟨u⟩ := hTc.nonempty
  obtain ⟨v, huv⟩ := exists_adj_of_two_le T hTc h2 u
  obtain ⟨L, hnd, hmem, hhead, hlast, hadj⟩ :=
    sekanina_path (Fintype.card V) V rfl T hTc hTmin u v huv
  have hlen : L.length = Fintype.card V := by
    have hto : L.toFinset = Finset.univ := by
      ext x
      simp [hmem x]
    rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_univ]
  let n := Fintype.card V
  have hn3 : 3 ≤ n := hcard
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  let f : ZMod n → V := fun i => L[i.val]'(by rw [hlen]; exact ZMod.val_lt i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi : i.val < L.length := by rw [hlen]; exact ZMod.val_lt i
    have hj : j.val < L.length := by rw [hlen]; exact ZMod.val_lt j
    have hval := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) hij
    simp only [Fin.mk.injEq] at hval
    exact ZMod.val_injective n hval
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [n]⟩
  let e : ZMod n ≃ V := Equiv.ofBijective f hf_bij
  refine ⟨n, hn3, e, fun i => ?_⟩
  have hne : e i ≠ e (i + 1) := by
    intro h
    have hi1 : i = i + 1 := e.injective h
    simp at hi1
  have hed : G.edist (e i) (e (i + 1)) ≤ 3 := by
    refine (edist_le_of_le hTG _ _).trans ?_
    change T.edist (f i) (f (i + 1)) ≤ 3
    by_cases hwrap : i.val + 1 < n
    · have hval1 : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hwrap]
      have hiL : i.val + 1 < L.length := by rw [hlen]; exact hwrap
      simpa [f, hval1] using hadj i.val hiL
    · have hi_last : i.val = n - 1 := by
        have := ZMod.val_lt i
        omega
      have hval1 : (i + 1).val = 0 := by
        rw [ZMod.val_add, ZMod.val_one, hi_last, show n - 1 + 1 = n by omega, Nat.mod_self]
      have h0L : 0 < L.length := by omega
      have hnL : n - 1 < L.length := by omega
      have hL0 : L[0] = u := by
        have := List.head?_eq_getElem? (l := L)
        rw [hhead, List.getElem?_eq_getElem h0L] at this
        exact Option.some.inj this.symm
      have hLn : L[n - 1] = v := by
        have := List.getLast?_eq_getElem? (l := L)
        rw [hlast, show L.length - 1 = n - 1 by rw [hlen], List.getElem?_eq_getElem hnL] at this
        exact Option.some.inj this.symm
      simp only [f, hi_last, hval1, hLn, hL0]
      exact (adj_edist_le (SimpleGraph.Adj.symm huv)).trans (by norm_num)
  exact ⟨hne, Or.inl hed⟩

end OMA.P_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1_H2

theorem OMA.solution : OMA.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1.H2 :=
  OMA.P_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1_H2.proof
