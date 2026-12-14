import OMAStatements.S_arxiv_2404_06445

-- The 16-vertex graph is the smallest member of the published counterexample family.
-- Source: https://itsdavis.com/solved-conjectures/results/mallik-diwan-kothari-degree-count/
-- Original Left to Solve formalization and matching certificates: Genbox (PR 6168).

open SimpleGraph OMA.S_arxiv_2404_06445

private def sd (a : Fin 16) : Bool := a.1 < 8

private def ab (a b : Fin 16) : Bool :=
  let (x, y) := if a.1 < b.1 then (a.1, b.1) else (b.1, a.1)
  (x < 3 && 11 ≤ y) || (3 ≤ x && x < 8 && (8 ≤ y && y < 11 || y == x + 8)) || (x == 0 && y == 8)

private def G : SimpleGraph (Fin 16) :=
  ⟨fun a b => ab a b = true, ⟨fun a b => (by decide : ∀ a b : Fin 16, ab a b = true → ab b a = true) a b⟩,
   ⟨fun a h => Bool.false_ne_true ((by decide : ∀ a : Fin 16, ab a a = false) a ▸ h)⟩⟩

private instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (ab a b = true))

private def cov (L : List (Fin 16 × Fin 16)) (v : Fin 16) : Bool := L.any fun p => p.1 == v || p.2 == v

private def gd (adj : Fin 16 → Fin 16 → Bool) (L : List (Fin 16 × Fin 16)) : Bool :=
  L.all fun p => adj p.1 p.2 && L.all fun q => !(p.1 == q.1 || p.1 == q.2 || p.2 == q.1 || p.2 == q.2) || p == q

private def srch : List (Fin 16) → List (Fin 16) → Option (List (Fin 16 × Fin 16))
  | [], _ => some []
  | a :: as, bs => (bs.filter (ab a)).findSome? fun b => (srch as (bs.erase b)).map ((a, b) :: ·)

private def chkM (mem : Fin 16 → Bool) : Bool :=
  match srch ((List.finRange 16).filter fun a => sd a && !mem a) ((List.finRange 16).filter fun a => !sd a && !mem a) with
  | some L => gd ab L && (List.finRange 16).all fun v => cov L v == !mem v
  | none => false

private def AL : List (Fin 16) := [0, 1, 2, 3, 4, 5, 6, 7]
private def BL : List (Fin 16) := [8, 9, 10, 11, 12, 13, 14, 15]

private def ad (a b x y : Fin 16) : Bool := ab x y && !((x == a && y == b) || (x == b && y == a))

private def dw (a b : Fin 16) : List (Fin 16 × Fin 16) × List (Fin 16) × List (Fin 16) :=
  let (x, y) := if sd a then (a, b) else (b, a)
  if x = 0 ∧ y = 8 then ([(3, 11), (4, 12), (5, 13)], [0, 1, 2], [14, 15])
  else if x = 0 then ([(1, if y = 11 then 12 else 11), (2, if y.1 ≤ 12 then 13 else 12), (y - 8, 8)], [y], [])
  else if x.1 < 3 then ([(0, 8), (3 - x, if y = 11 then 12 else 11), (y - 8, 9)], [y], [])
  else if y = 8 then ([(9, if x = 3 then 4 else 3), (10, if x.1 ≤ 4 then 5 else 4), (x + 8, 0)], [x], [])
  else if y.1 < 11 then ([(8, 0), (19 - y, if x = 3 then 4 else 3), (x + 8, 1)], [x], [])
  else ([(8, 0), (9, if x = 3 then 4 else 3), (10, if x.1 ≤ 4 then 5 else 4)], [x], [])

private def dOK (a b : Fin 16) : Bool :=
  let (L, S, T) := dw a b
  gd (ad a b) L && L.length == 3 && decide L.Nodup && S.all (!cov L ·) &&
    S.all (fun s => (List.finRange 16).all fun w => !ad a b s w || cov L w || T.contains w) &&
    decide (T.toFinset.card < S.toFinset.card)

private lemma hExt : (AL.sublistsLen 3).all (fun la => (BL.sublistsLen 3).all fun lb => chkM (la ++ lb).contains) = true := by decide +kernel
private lemma hDel : ∀ a b : Fin 16, ab a b = true → dOK a b = true := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2404_06445.main) := by
  classical
  intro H
  let D (L : List (Fin 16 × Fin 16)) := ∀ p ∈ L, ∀ q ∈ L, (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) → p = q
  let ls (K : SimpleGraph (Fin 16)) (L : List (Fin 16 × Fin 16)) (h : ∀ p ∈ L, K.Adj p.1 p.2) : K.Subgraph :=
    ⟨{v | ∃ p ∈ L, p.1 = v ∨ p.2 = v}, fun v w => ∃ p ∈ L, (p.1 = v ∧ p.2 = w) ∨ (p.1 = w ∧ p.2 = v),
     by rintro v w ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exact h p hp; exact (h p hp).symm,
     by rintro v w ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exact ⟨p, hp, Or.inl rfl⟩; exact ⟨p, hp, Or.inr rfl⟩,
     ⟨by rintro v w ⟨p, hp, e⟩; exact ⟨p, hp, e.symm⟩⟩⟩
  have lsm (K : SimpleGraph (Fin 16)) (L) (h : ∀ p ∈ L, K.Adj p.1 p.2) (hd : D L) : (ls K L h).IsMatching := by
    rintro v ⟨p, hp, rfl | rfl⟩
    all_goals
      first
      | refine ⟨p.2, ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      | refine ⟨p.1, ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨q, hq, he⟩
      have disjoint := hd p hp q hq
      have distinct := K.ne_of_adj (h p hp)
      grind
  have lsc (K : SimpleGraph (Fin 16)) (L) (h : ∀ p ∈ L, K.Adj p.1 p.2) (hd : D L) (hn : L.Nodup) :
      (ls K L h).edgeSet.ncard = L.length := by
    have he : (ls K L h).edgeSet = ↑(L.map fun p => s(p.1, p.2)).toFinset := by
      ext e; induction e using Sym2.ind with | h v w => simp [ls, Sym2.eq_iff]
    rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup, List.length_map]
    refine hn.map_on fun p hp q hq e => ?_
    rcases Sym2.eq_iff.1 e with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hd p hp q hq (Or.inl h1)
    · exact hd p hp q hq (Or.inr (Or.inl h1))
  have gds (adj L) (h : gd adj L = true) : (∀ p ∈ L, adj p.1 p.2 = true) ∧ D L := by
    simp only [gd, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    refine ⟨fun p hp => (h p hp).1, fun p hp q hq hs => ?_⟩
    rcases (h p hp).2 q hq with h1 | h1
    · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h1; tauto
    · exact h1
  have ciff (L v) : cov L v = true ↔ ∃ p ∈ L, p.1 = v ∨ p.2 = v := by simp [cov]
  have adiff (a b x y) : ad a b x y = true ↔ (G.deleteEdges {s(a, b)}).Adj x y := by
    rw [deleteEdges_adj]; simp only [ad, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Set.mem_singleton_iff, Sym2.eq_iff]
    change _ ↔ ab x y = true ∧ _; tauto
  have hsd : ∀ a b : Fin 16, G.Adj a b → sd a ≠ sd b := by decide
  have cs (c : Fin 16 → Bool) (hc : ∀ a b, G.Adj a b → c a ≠ c b) (M : G.Subgraph) (hM : M.IsMatching) :
      {v | v ∈ M.verts ∧ c v = true}.ncard = M.edgeSet.ncard := by
    refine Set.ncard_congr (fun v hv => s(v, (hM hv.1).choose)) (fun v hv => (hM hv.1).choose_spec.1)
      (fun a b ha hb e => (Sym2.eq_iff.1 e).elim (·.1) fun ⟨h1, _⟩ =>
        absurd (hb.2.trans ha.2.symm) (h1 ▸ hc _ _ (M.adj_sub (hM hb.1).choose_spec.1))) fun e he => ?_
    induction e using Sym2.ind with
    | h x y =>
      have hxy : M.Adj x y := he; have hcxy := hc _ _ (M.adj_sub hxy)
      cases hcx : c x
      · have hcy : c y = true := by cases hcy : c y <;> simp_all
        exact ⟨y, ⟨M.edge_vert hxy.symm, hcy⟩, by rw [← (hM (M.edge_vert hxy.symm)).choose_spec.2 x hxy.symm]; exact Sym2.eq_swap⟩
      · exact ⟨x, ⟨M.edge_vert hxy, hcx⟩, by rw [← (hM (M.edge_vert hxy)).choose_spec.2 y hxy]⟩
  have hbip : G.IsBipartite := ⟨Coloring.mk (fun v => if sd v then (0 : Fin 2) else 1) fun {v w} h =>
    (by decide : ∀ v w : Fin 16, ab v w = true → (if sd v then (0 : Fin 2) else 1) ≠ (if sd w then 0 else 1)) v w h⟩
  have hcon : G.Connected := (connected_iff_exists_forall_reachable G).2 ⟨0, by
    have r (a b : Fin 16) (h : ab a b = true := by decide) : G.Reachable a b := Adj.reachable h
    intro v; fin_cases v <;> dsimp <;> first | exact .refl _ | exact r 0 _ | exact (r 0 8).trans (r 8 _) | exact ((r 0 8).trans (r 8 3)).trans (r 3 _) | exact (r 0 11).trans (r 11 _)⟩
  have hm3 : ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = 3 := by
    have h : ∀ p ∈ ([(3, 11), (4, 12), (5, 13)] : List (Fin 16 × Fin 16)), G.Adj p.1 p.2 := by decide +kernel
    have hd : D [(3, 11), (4, 12), (5, 13)] := by dsimp [D]; decide +kernel
    exact ⟨ls G _ h, lsm G _ h hd, by rw [lsc G _ h hd (by decide +kernel)]; rfl⟩
  have hext (M : G.Subgraph) (hM : M.IsMatching) (h3 : M.edgeSet.ncard = 3) : ∃ P : G.Subgraph, P.IsPerfectMatching ∧ M ≤ P := by
    have hAm : ∀ v : Fin 16, v ∈ AL ↔ sd v = true := by decide
    have hBm : ∀ v : Fin 16, v ∈ BL ↔ sd v = false := by decide
    let la := AL.filter (fun v => decide (v ∈ M.verts)); let lb := BL.filter (fun v => decide (v ∈ M.verts))
    have hla : la ∈ AL.sublistsLen 3 := List.mem_sublistsLen.2 ⟨List.filter_sublist, by
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (by decide)), ← Set.ncard_coe_finset, ← h3, ← cs sd hsd M hM]
      congr 1; ext v; simp [la, hAm, and_comm]⟩
    have hlb : lb ∈ BL.sublistsLen 3 := List.mem_sublistsLen.2 ⟨List.filter_sublist, by
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (by decide)), ← Set.ncard_coe_finset, ← h3,
        ← cs (!sd ·) (fun a b h e => hsd a b h (by simpa using e)) M hM]
      congr 1; ext v; simp [lb, hBm, and_comm]⟩
    have hc := List.all_eq_true.1 (List.all_eq_true.1 hExt la hla) lb hlb
    have hm : (la ++ lb).contains = fun v => decide (v ∈ M.verts) := by
      funext v; rw [Bool.eq_iff_iff]; simp only [List.contains_iff_mem, List.mem_append, List.mem_filter, hAm, hBm, la, lb, decide_eq_true_eq]
      cases sd v <;> simp
    rw [hm] at hc; unfold chkM at hc; split at hc
    · rename_i L _
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
      have ⟨ha, hd⟩ := gds ab L hc.1
      have hN := lsm G L ha hd
      have hNv (v) : v ∈ (ls G L ha).verts ↔ v ∉ M.verts := by
        change (∃ p ∈ L, p.1 = v ∨ p.2 = v) ↔ _; rw [← ciff, hc.2 v (List.mem_finRange v)]; simp
      exact ⟨M ⊔ ls G L ha, ⟨hM.sup hN (by rw [hM.support_eq_verts, hN.support_eq_verts]; exact Set.disjoint_left.2 fun v a b => (hNv v).1 b a),
        fun v => by rw [Subgraph.verts_sup, Set.mem_union]; by_cases hv : v ∈ M.verts <;> simp [hv, hNv]⟩, le_sup_left⟩
    · simp at hc
  have hmin : IsMinimalKExtendable G 3 := ⟨⟨hcon, by simp [Nat.card_eq_fintype_card], hm3, hext⟩, fun e he => by
    induction e using Sym2.ind with
    | h a b =>
      rintro ⟨-, -, -, hex⟩
      have hok := hDel a b he
      rcases hdw : dw a b with ⟨L, S, T⟩
      simp only [dOK, hdw, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
        Bool.not_eq_true', Bool.or_eq_true, List.contains_iff_mem] at hok
      have ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
      have ⟨ha, hd⟩ := gds _ L h1
      have ha' : ∀ p ∈ L, (G.deleteEdges {s(a, b)}).Adj p.1 p.2 := fun p hp => (adiff a b _ _).1 (ha p hp)
      have hM := lsm _ L ha' hd
      have ⟨P, hP, hle⟩ := hex (ls _ L ha') hM (by rw [lsc _ L ha' hd h3, h2])
      rw [Subgraph.isPerfectMatching_iff] at hP; choose q hq hq' using hP
      have hle' : S.toFinset.card ≤ T.toFinset.card := Finset.card_le_card_of_injOn q
        (fun s hs => by
          rcases h5 s (List.mem_toFinset.1 hs) (q s) (List.mem_finRange _) with (hw | hw) | hw
          · exact absurd ((adiff a b _ _).2 (P.adj_sub (hq s))) (by simp [hw])
          · have ⟨u, hu, _⟩ := hM ((ciff L _).1 hw)
            have e : u = s := (hq' _ _ (hle.2 hu)).trans (hq' _ _ (hq s).symm).symm
            exact absurd (by rw [← ciff, h4 s (List.mem_toFinset.1 hs)]; simp : ¬ (∃ p ∈ L, p.1 = s ∨ p.2 = s))
              (not_not.2 (e ▸ (ls _ L ha').edge_vert hu.symm))
          · exact List.mem_toFinset.2 hw)
        (fun s _ s' _ e => (hq' _ _ (hq s).symm).trans (hq' _ _ (e ▸ (hq s').symm)).symm)
      omega⟩
  have h1 := H 3 (by norm_num) (Fin 16) G hbip hmin
  have hed : G.edgeSet.ncard = 36 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    decide +kernel
  have hd4 : {v : Fin 16 | (G.neighborSet v).ncard = 3 + 1}.ncard = 10 := by
    have neighbors (v : Fin 16) : G.neighborSet v =
        ↑(Finset.univ.filter fun w => ab v w = true) := by ext w; simp [G]
    simp_rw [neighbors, Set.ncard_coe_finset]
    rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
    decide +kernel
  rw [hed, hd4] at h1; norm_num at h1
