import OMAStatements.S_mo_415193

-- Credit: @joce

open OMA.S_mo_415193 SimpleGraph Set

private theorem walk_preserves {V : Type*} {G : SimpleGraph V} {s : Set V}
    (h : ∀ ⦃v w⦄, v ∈ s → G.Adj v w → w ∈ s) {v w : V} (p : G.Walk v w)
    (hv : v ∈ s) : w ∈ s := by
  induction p with
  | nil => exact hv
  | cons e p ih => exact ih (h hv e)

private theorem cut_of_not_preconnected {V : Type*} {G : SimpleGraph V}
    (h : ¬G.Preconnected) : ∃ s : Set V, s.Nonempty ∧ sᶜ.Nonempty ∧
      ∀ v ∈ s, ∀ w ∈ sᶜ, ¬ G.Adj v w := by
  classical
  change ¬ ∀ v w, G.Reachable v w at h
  push Not at h
  obtain ⟨v, w, hvw⟩ := h
  refine ⟨{a | G.Reachable v a}, ⟨v, .rfl⟩, ⟨w, hvw⟩, ?_⟩
  exact fun a ha b hb hab => hb (ha.trans hab.reachable)

private theorem connected_iff_cut {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    G.Connected ↔ ∀ s : Set V, s.Nonempty → sᶜ.Nonempty → ∃ v ∈ s, ∃ w ∈ sᶜ, G.Adj v w := by
  constructor
  · intro h s hs ht
    by_contra! hcut
    obtain ⟨v, hv⟩ := hs
    obtain ⟨w, hw⟩ := ht
    obtain ⟨p⟩ := h v w
    exact hw (walk_preserves (fun a b ha hab => by
      by_contra hb
      exact hcut a ha b hb hab) p hv)
  · intro h
    refine ⟨?_⟩
    by_contra hnot
    obtain ⟨s, hs, ht, hcross⟩ := cut_of_not_preconnected hnot
    obtain ⟨v, hv, w, hw, hadj⟩ := h s hs ht
    exact hcross v hv w hw hadj

private theorem noBiclique_iff {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    NoSpanningBiclique G ↔ Gᶜ.Connected := by
  rw [connected_iff_cut]
  constructor
  · intro h s hs ht
    obtain ⟨v, hv, w, hw, hnot⟩ := h s hs ht
    exact ⟨v, hv, w, hw, (G.compl_adj ..).mpr ⟨fun he => hw (he ▸ hv), hnot⟩⟩
  · intro h s hs ht
    obtain ⟨v, hv, w, hw, hadj⟩ := h s hs ht
    exact ⟨v, hv, w, hw, (G.compl_adj ..).mp hadj |>.2⟩

private theorem maximal_noBiclique {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    Gᶜ.IsTree ↔ NoSpanningBiclique G ∧
      ∀ H : SimpleGraph V, G ≤ H → NoSpanningBiclique H → G = H := by
  rw [isTree_iff_minimal_connected, noBiclique_iff]
  constructor
  · intro h
    refine ⟨h.prop, fun H hGH hH => le_antisymm hGH ?_⟩
    simpa using compl_le_compl (h.le_of_le ((noBiclique_iff H).mp hH) (compl_le_compl hGH))
  · rintro ⟨hG, hmax⟩
    refine ⟨hG, fun K hK hKG => ?_⟩
    have he := hmax Kᶜ (by simpa using compl_le_compl hKG) ((noBiclique_iff Kᶜ).mpr (by simpa using hK))
    simp [he]

private theorem complement_coloring {V : Type*} (G : SimpleGraph V) (h : Gᶜ.IsTree) :
    ∃ c : V → Bool, ∀ u v, u ≠ v → c u = c v → G.Adj u v := by
  classical
  obtain ⟨c, hc⟩ := h.isBipartite
  refine ⟨fun u => decide (c u = 0), fun u v huv hcol => ?_⟩
  by_contra hnot
  have hn := hc ((G.compl_adj ..).mpr ⟨huv, hnot⟩)
  have hf : Function.Injective (fun i : Fin 2 => decide (i = 0)) := by decide
  exact hn.ne (hf hcol)

private theorem no_four_cross {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic)
    {a a' b b' : V} (haa : a ≠ a') (hbb : b ≠ b')
    (hab : G.Adj a b) (hab' : G.Adj a b') (ha'b : G.Adj a' b) (ha'b' : G.Adj a' b') : False := by
  let p : G.Walk a a' := .cons hab (.cons ha'b.symm .nil)
  let q : G.Walk a a' := .cons hab' (.cons ha'b'.symm .nil)
  have hp : p.IsPath := by simp [Walk.isPath_def, p, hab.ne, ha'b.ne.symm, haa]
  have hq : q.IsPath := by simp [Walk.isPath_def, q, hab'.ne, ha'b'.ne.symm, haa]
  have he := congrArg (fun w : G.Path a a' => w.1.getVert 1)
    ((h.subsingleton_path a a').elim ⟨p,hp⟩ ⟨q,hq⟩)
  exact hbb he

private theorem disconnected_iff_isolate {V : Type*} [Nontrivial V] (G : SimpleGraph V)
    (hG : Gᶜ.IsAcyclic) : ¬ G.Connected ↔ ∃ v, ∀ w, ¬ G.Adj v w := by
  classical
  constructor
  · intro h
    have hpre : ¬ G.Preconnected := fun H => h ⟨H⟩
    obtain ⟨s, hs, ht, hcross⟩ := cut_of_not_preconnected hpre
    have htree (v) (hv : v ∈ s) (w) (hw : w ∈ sᶜ) : Gᶜ.Adj v w :=
      (G.compl_adj ..).mpr ⟨fun he => hw (he ▸ hv), hcross v hv w hw⟩
    by_cases Hs : s.Subsingleton
    · obtain ⟨v, hv⟩ := hs
      refine ⟨v, fun w => ?_⟩
      by_cases hw : w ∈ s
      · rw [Hs hw hv]
        exact G.loopless.irrefl v
      · exact hcross v hv w hw
    · by_cases Ht : sᶜ.Subsingleton
      · obtain ⟨v, hv⟩ := ht
        refine ⟨v, fun w => ?_⟩
        by_cases hw : w ∈ sᶜ
        · rw [Ht hw hv]
          exact G.loopless.irrefl v
        · exact fun hwv => hcross w (by simpa using hw) v hv hwv.symm
      · obtain ⟨a, ha, a', ha', haa⟩ := Set.not_subsingleton_iff.mp Hs
        obtain ⟨b, hb, b', hb', hbb⟩ := Set.not_subsingleton_iff.mp Ht
        exact (no_four_cross hG haa hbb (htree a ha b hb) (htree a ha b' hb')
          (htree a' ha' b hb) (htree a' ha' b' hb')).elim
  · rintro ⟨v, hv⟩ h
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := h v w
    exact hw (walk_preserves (s := {v}) (fun a b ha hab => by
      simp only [Set.mem_singleton_iff] at ha
      exact (hv b (ha ▸ hab)).elim) p (by simp))

private def embedding_of_copy_into_forest {V W : Type*} {F : SimpleGraph V} {G : SimpleGraph W}
    (hF : F.Preconnected) (hG : G.IsAcyclic) (f : F.Copy G) : F ↪g G where
  toFun := f
  inj' := f.injective
  map_rel_iff' := by
    intro a b
    refine ⟨fun hab => ?_, fun hab => f.toHom.map_adj hab⟩
    obtain ⟨p, hp⟩ := hF.exists_isPath a b
    have he := (hG.subsingleton_path (f a) (f b)).elim ⟨p.map f.toHom, hp.map f.injective⟩
      (Path.singleton hab)
    have he' := congrArg (fun q : G.Path (f a) (f b) => q.1.length) he
    change (p.map f.toHom).length = 1 at he'
    exact Walk.adj_of_length_eq_one (by simpa using he')

private def c4_in_complement_path5 : cycleGraph 4 ↪g (pathGraph 5)ᶜ where
  toFun := ![0, 3, 1, 4]
  inj' := by decide
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [SimpleGraph.compl_adj, pathGraph_adj, cycleGraph_adj'] <;> decide

private theorem c4_of_diameter_large {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (h : 3 < G.diam) : Nonempty (cycleGraph 4 ↪g Gᶜ) := by
  classical
  have := hG.connected.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist u v
  have hlen' : (p.take 4).length = 4 := by
    rw [Walk.take_length, min_eq_left]
    omega
  let hc : (pathGraph 5).Copy G := by
    have h := (hp.take 4).pathGraphCopy
    rwa [hlen'] at h
  let e := embedding_of_copy_into_forest (pathGraph_preconnected 5) hG.isAcyclic hc
  exact ⟨(Embedding.complEquiv e).comp c4_in_complement_path5⟩

private theorem dist_ge_two_of_not_adj {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {a b : V} (hne : a ≠ b) (hab : ¬G.Adj a b) : 2 ≤ G.dist a b := by
  have h₀ := hG.dist_eq_zero_iff.ne.mpr hne
  have h₁ : G.dist a b ≠ 1 := fun H => hab (G.dist_eq_one_iff_adj.mp H)
  omega

private theorem diameter_from_four_path {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {a a' b b' : V} (haa : G.Adj a a') (hbb : G.Adj b b')
    (hab : Gᶜ.Adj a b) (hab' : Gᶜ.Adj a b') (ha'b : Gᶜ.Adj a' b) (ha'b' : Gᶜ.Adj a' b')
    (h₂ : G.dist a b = 2) : 3 < G.diam := by
  have := hG.connected.nonempty
  have hed : G.edist a b = 2 := by rw [← (hG.connected a b).coe_dist_eq_edist, h₂]; rfl
  obtain ⟨w, hw⟩ := (edist_eq_two_iff.mp hed).2.2
  obtain ⟨haw, hbw⟩ := G.mem_commonNeighbors.mp hw
  have hwa' : w ≠ a' := fun he => (G.compl_adj .. |>.mp ha'b).2 (he ▸ hbw.symm)
  have hwb' : w ≠ b' := fun he => (G.compl_adj .. |>.mp hab').2 (he ▸ haw)
  let p : G.Walk a' b' :=
    .cons haa.symm (.cons haw (.cons hbw.symm (.cons hbb .nil)))
  have hp : p.IsPath := by
    simp [Walk.isPath_def, p, haa.ne', ha'b.ne, ha'b'.ne, hab.ne,
      hab'.ne, haw.ne, hbw.ne', hwa'.symm, hwb', hbb.ne]
  obtain ⟨q, hq, hlen⟩ := hG.connected.exists_path_of_dist a' b'
  have he := (hG.isAcyclic.subsingleton_path a' b').elim ⟨p,hp⟩ ⟨q,hq⟩
  have he' := congrArg (fun x : G.Path a' b' => x.1.length) he
  change 4 = q.length at he'
  rw [hlen] at he'
  have hfin : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG.connected
  have hle : G.dist a' b' ≤ G.diam := dist_le_diam hfin
  omega

private theorem diameter_large_of_c4 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (e : cycleGraph 4 ↪g Gᶜ) : 3 < G.diam := by
  classical
  have := hG.connected.nonempty
  let a := e 0
  let a' := e 2
  let b := e 1
  let b' := e 3
  have haa : G.Adj a a' := by
    have h := e.map_adj_iff.not.mpr (show ¬(cycleGraph 4).Adj 0 2 by decide)
    rw [SimpleGraph.compl_adj] at h
    exact not_not.mp (fun h' => h ⟨e.injective.ne (by decide), h'⟩)
  have hbb : G.Adj b b' := by
    have h := e.map_adj_iff.not.mpr (show ¬(cycleGraph 4).Adj 1 3 by decide)
    rw [SimpleGraph.compl_adj] at h
    exact not_not.mp (fun h' => h ⟨e.injective.ne (by decide), h'⟩)
  have hab : Gᶜ.Adj a b := e.map_adj_iff.mpr (by decide)
  have hab' : Gᶜ.Adj a b' := e.map_adj_iff.mpr (by decide)
  have ha'b : Gᶜ.Adj a' b := e.map_adj_iff.mpr (by decide)
  have ha'b' : Gᶜ.Adj a' b' := e.map_adj_iff.mpr (by decide)
  have hd (u v : V) (huv : Gᶜ.Adj u v) : 2 ≤ G.dist u v :=
    dist_ge_two_of_not_adj hG.connected huv.ne (G.compl_adj .. |>.mp huv).2
  by_contra! H
  have hf : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG.connected
  have h₁ : G.dist a b ≤ G.diam := dist_le_diam hf
  have h₂ : G.dist a b' ≤ G.diam := dist_le_diam hf
  rcases hG.dist_eq_dist_add_one_of_adj a hbb with h | h
  · exact (not_lt_of_ge H) (diameter_from_four_path hG haa hbb.symm hab' hab ha'b' ha'b
      (by have := hd a b' hab'; omega))
  · exact (not_lt_of_ge H) (diameter_from_four_path hG haa hbb hab hab' ha'b ha'b'
      (by have := hd a b hab; omega))

private theorem no_long_hole {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (hc : ∀ u v, u ≠ v → c u = c v → G.Adj u v) {n : ℕ} (hn : 5 ≤ n)
    (e : cycleGraph n ↪g G) : False := by
  let p (i : Fin 5) : Fin n := ⟨i, by omega⟩
  have hh (i j : Fin 5) (h₁ : i.val + 2 ≤ j.val) (h₂ : j.val + 1 < n+i.val) :
      c (e (p i)) ≠ c (e (p j)) := by
    intro he
    have hp : p i ≠ p j := by
      intro h
      have hh := congrArg Fin.val h
      change i.val = j.val at hh
      omega
    have hadj := e.map_adj_iff.mp (hc _ _ (e.injective.ne hp) he)
    rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub] at hadj
    change ((n - j.val) + i.val) % n = 1 ∨ ((n - i.val) + j.val) % n = 1 at hadj
    rw [Nat.mod_eq_of_lt (by omega : n - j.val + i.val < n),
      show n - i.val + j.val = n+(j.val-i.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : j.val-i.val < n)] at hadj
    omega
  have h02 := hh 0 2 (by decide) (by change 3 < n+0; omega)
  have h03 := hh 0 3 (by decide) (by change 4 < n+0; omega)
  have h13 := hh 1 3 (by decide) (by change 4 < n+1; omega)
  have h14 := hh 1 4 (by decide) (by change 5 < n+1; omega)
  have h24 := hh 2 4 (by decide) (by change 5 < n+2; omega)
  apply h03
  calc
    c (e (p 0)) = !c (e (p 2)) := Bool.eq_not_of_ne h02
    _ = c (e (p 4)) := (Bool.eq_not_of_ne h24.symm).symm
    _ = !c (e (p 1)) := Bool.eq_not_of_ne h14.symm
    _ = c (e (p 3)) := (Bool.eq_not_of_ne h13.symm).symm

private theorem chordal_iff_diameter {V : Type*} [Finite V] (G : SimpleGraph V) (hG : Gᶜ.IsTree) :
    Chordal G ↔ Gᶜ.diam ≤ 3 := by
  constructor
  · intro hc
    by_contra! H
    exact hc 0 (by simpa using c4_of_diameter_large hG H)
  · intro hd k he
    obtain ⟨e⟩ := he
    cases k with
    | zero => exact (not_lt_of_ge hd) (diameter_large_of_c4 hG (by simpa using e))
    | succ k =>
      obtain ⟨c, hc⟩ := complement_coloring G hG
      exact no_long_hole c hc (by omega) e

private theorem three_neighbors_le_card {V : Type*} [Finite V] {G : SimpleGraph V}
    {v a b c : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ Nat.card (G.neighborSet v) := by
  let f : Fin 3 → G.neighborSet v := ![⟨a,ha⟩, ⟨b,hb⟩, ⟨c,hc⟩]
  have hf : Function.Injective f := by
    intro i j he
    have hv : (f i).val = (f j).val := congrArg Subtype.val he
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exfalso
      simp [f] at hv
      tauto
  simpa using Nat.card_le_card_of_injective f hf

private theorem pathGraph_degree_le_two {n : ℕ} (v : Fin n) :
    Nat.card ((pathGraph n).neighborSet v) ≤ 2 := by
  let side (w : (pathGraph n).neighborSet v) : Bool := decide (w.val.val = v.val + 1)
  have hside : Function.Injective side := by
    intro a b hab
    apply Subtype.ext
    apply Fin.ext
    have ha := pathGraph_adj.mp a.2
    have hb := pathGraph_adj.mp b.2
    have hiff : (a.val.val = v.val + 1) ↔ (b.val.val = v.val + 1) := by
      constructor <;> intro h
      · exact of_decide_eq_true (hab.symm.trans (decide_eq_true h))
      · exact of_decide_eq_true (hab.trans (decide_eq_true h))
    omega
  simpa using Nat.card_le_card_of_injective side hside

private theorem path_length_le_diam {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) : p.length ≤ G.diam := by
  have := hG.connected.nonempty
  obtain ⟨q, hq, hlen⟩ := hG.connected.exists_path_of_dist a b
  have he := congrArg (fun p : G.Path a b => p.1.length)
    ((hG.isAcyclic.subsingleton_path a b).elim ⟨p,hp⟩ ⟨q,hq⟩)
  change p.length = q.length at he
  rw [he, hlen]
  exact dist_le_diam (connected_iff_ediam_ne_top.mp hG.connected)

private theorem pathShape_of_degree_le_two {V : Type*} [Finite V] (G : SimpleGraph V)
    (hP : G.Preconnected) (hA : G.IsAcyclic) (hdeg : ∀ v, Nat.card (G.neighborSet v) ≤ 2) :
    PathShape G := by
  classical
  by_cases hV : Nonempty V
  · have hT : G.IsTree := ⟨⟨hP⟩, hA⟩
    obtain ⟨a, b, hdist⟩ := G.exists_dist_eq_diam
    obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist a b
    let s : Set V := {v | v ∈ p.support}
    have hs : s.Nonempty := ⟨a, p.start_mem_support⟩
    have hfull : ∀ v, v ∈ p.support := by
      intro v
      by_contra hnot
      obtain ⟨u, hu, w, hw, hadj⟩ := (connected_iff_cut G).mp hT.connected s hs ⟨v,hnot⟩
      have hw' : w ∉ p.support := hw
      by_cases hua : u = a
      · subst u
        have h := path_length_le_diam hT (hp.cons hw' (h := hadj.symm))
        simp only [Walk.length_cons] at h
        omega
      · by_cases hub : u = b
        · subst u
          have h := path_length_le_diam hT (hp.concat hw' hadj)
          simp only [Walk.length_concat] at h
          omega
        · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (show u ∈ p.support from hu)
          have hil : i ≤ p.length := by simpa [Walk.length_support] using hi
          have hget' : p.getVert i = u := (p.getVert_eq_support_getElem hil).trans hget
          have hip : 0 < i := by
            by_contra! hiz
            have hi0 : i = 0 := by omega
            rw [hi0, Walk.getVert_zero] at hget'
            exact hua hget'.symm
          have hip' : i < p.length := by
            by_contra! hn
            have he : i = p.length := by omega
            rw [he, Walk.getVert_length] at hget'
            exact hub hget'.symm
          let u₀ := p.getVert (i-1)
          let u₂ := p.getVert (i+1)
          have hu₀ : G.Adj u u₀ := by
            have h := p.adj_getVert_succ (i := i-1) (by omega)
            rw [show i-1+1 = i by omega, hget'] at h
            exact h.symm
          have hu₂ : G.Adj u u₂ := hget' ▸ p.adj_getVert_succ hip'
          have hd₀₂ : u₀ ≠ u₂ := by
            intro he
            have h := hp.getVert_injOn (show i-1 ∈ Iic p.length by simp; omega)
              (show i+1 ∈ Iic p.length by simp; omega) he
            omega
          have hd₀ : u₀ ≠ w := fun he => hw' (he ▸ p.getVert_mem_support (i-1))
          have hd₂ : u₂ ≠ w := fun he => hw' (he ▸ p.getVert_mem_support (i+1))
          have hu := hdeg u
          exact (by omega : ¬ 3 ≤ Nat.card (G.neighborSet u))
            (three_neighbors_le_card hu₀ hu₂ hadj hd₀₂ hd₀ hd₂)
    let q : pathGraph (p.length+1) →g G :=
      ⟨fun i => p.getVert i.val, fun {i j} hij => by
        rcases pathGraph_adj.mp hij with h | h
        · rw [← h]; exact p.adj_getVert_succ (by omega)
        · rw [← h]; exact (p.adj_getVert_succ (by omega)).symm⟩
    have hq : Function.Injective q := fun i j h => Fin.ext
      (hp.getVert_injOn (show i.val ∈ Iic p.length from Nat.le_of_lt_succ i.isLt)
        (show j.val ∈ Iic p.length from Nat.le_of_lt_succ j.isLt) h)
    let e := embedding_of_copy_into_forest (pathGraph_preconnected _) hA (q.toCopy hq)
    have he : Function.Surjective e := fun v => by
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (hfull v)
      have hil : i ≤ p.length := by simpa [Walk.length_support] using hi
      exact ⟨⟨i, Nat.lt_succ_of_le hil⟩, (p.getVert_eq_support_getElem hil).trans hget⟩
    exact ⟨p.length+1, ⟨⟨Equiv.ofBijective e ⟨e.injective, he⟩, fun {_ _} => e.map_adj_iff⟩⟩⟩
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact ⟨0, ⟨⟨Equiv.equivOfIsEmpty (Fin 0) V, fun {v _} => v.elim0⟩⟩⟩

private theorem pathShape_iff_degree {V : Type*} [Finite V] (G : SimpleGraph V)
    (hP : G.Preconnected) (hA : G.IsAcyclic) :
    PathShape G ↔ ∀ v, Nat.card (G.neighborSet v) ≤ 2 := by
  refine ⟨?_, pathShape_of_degree_le_two G hP hA⟩
  rintro ⟨n, ⟨e⟩⟩ v
  have hcard := Nat.card_congr (e.mapNeighborSet (e.symm v))
  rw [e.apply_symm_apply] at hcard
  rw [← hcard]
  exact pathGraph_degree_le_two _

private def pruned {V : Type*} (G : SimpleGraph V) : SimpleGraph {v // Nat.card (G.neighborSet v) ≠ 1} :=
  G.induce {v | Nat.card (G.neighborSet v) ≠ 1}

private theorem pruned_preconnected {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Preconnected) :
    (pruned G).Preconnected := by
  apply hG.induce_of_degree_eq_one
  intro v hv
  have hc : (G.neighborSet v).ncard = 1 := not_not.mp hv
  exact Set.ncard_le_one_iff_subsingleton.mp hc.le

private theorem compl_delete_eq {V : Type*} (G : SimpleGraph V) :
    (deleteCodegreeOne G)ᶜ = pruned Gᶜ := by
  ext u v
  change (u ≠ v ∧ ¬ G.Adj u.val v.val) ↔ u.val ≠ v.val ∧ ¬ G.Adj u.val v.val
  exact and_congr ⟨fun h he => h (Subtype.ext he), fun h he => h (congrArg Subtype.val he)⟩ Iff.rfl

private theorem clique_of_isolate {V : Type*} (G : SimpleGraph V) (hA : Gᶜ.IsAcyclic)
    {v : V} (hv : ∀ w, ¬ G.Adj v w) {a b : V} (ha : a ≠ v) (hb : b ≠ v) (hab : a ≠ b) :
    G.Adj a b := by
  by_contra H
  have hva : Gᶜ.Adj v a := (G.compl_adj ..).mpr ⟨ha.symm, hv a⟩
  have hvb : Gᶜ.Adj v b := (G.compl_adj ..).mpr ⟨hb.symm, hv b⟩
  have he : Gᶜ.Adj a b := (G.compl_adj ..).mpr ⟨hab, H⟩
  let p : Gᶜ.Walk a b := .cons hva.symm (.cons hvb .nil)
  have hp : p.IsPath := by simp [Walk.isPath_def, p, ha, hab, hb.symm]
  have h := congrArg (fun q : Gᶜ.Path a b => q.1.length)
    ((hA.subsingleton_path a b).elim ⟨p,hp⟩ (Path.singleton he))
  change 2 = 1 at h
  omega

private theorem spider_preconnected (k : ℕ) : (spider k).Preconnected := by
  have h (v : Option (Fin 3 × Fin k)) : (spider k).Reachable none v := by
    cases v with
    | none => exact Walk.nil.reachable
    | some p =>
      obtain ⟨i, ⟨j, hj⟩⟩ := p
      induction j with
      | zero => exact (show (spider k).Adj none (some (i,⟨0,hj⟩)) from rfl).reachable
      | succ j ih =>
        have hj' : j < k := by omega
        exact (ih hj').trans (show (spider k).Adj (some (i,⟨j,hj'⟩)) (some (i,⟨j+1,hj⟩))
          from ⟨rfl, Or.inl rfl⟩).reachable
  exact fun v w => (h v).symm.trans (h w)

private theorem no_spider_one_iff_degree {V : Type*} [Finite V] (G : SimpleGraph V) (hA : G.IsAcyclic) :
    (¬ Nonempty (spider 1 ↪g G)) ↔ ∀ v, Nat.card (G.neighborSet v) ≤ 2 := by
  classical
  constructor
  · intro h v
    by_contra! hd
    have hd' : 3 ≤ Nat.card (G.neighborSet v) := hd
    let := Fintype.ofFinite (G.neighborSet v)
    obtain ⟨e⟩ : Nonempty (Fin 3 ↪ G.neighborSet v) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [← Nat.card_eq_fintype_card, Nat.card_fin] using hd')
    let f : Option (Fin 3 × Fin 1) → V := fun p => p.elim v (fun q => (e q.1).val)
    have hf : Function.Injective f := by
      intro a b hab
      cases a <;> cases b
      · rfl
      · exact ((e _).2.ne hab).elim
      · exact ((e _).2.ne hab.symm).elim
      · have he := e.injective (Subtype.ext hab)
        exact congrArg some (Prod.ext he (Subsingleton.elim _ _))
    let g : spider 1 →g G := ⟨f, fun {a b} hab => by
      cases a with
      | none => cases b; exact hab.elim; exact (e _).2
      | some a =>
        cases b with
        | none => exact ((e _).2).symm
        | some b =>
          change _ ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val) at hab
          have ha := a.2.isLt
          have hb := b.2.isLt
          omega⟩
    exact h ⟨embedding_of_copy_into_forest (spider_preconnected 1) hA (g.toCopy hf)⟩
  · rintro hd ⟨e⟩
    let x (i : Fin 3) : Option (Fin 3 × Fin 1) := some (i,0)
    have h (i : Fin 3) : G.Adj (e none) (e (x i)) := e.map_adj_iff.mpr rfl
    have hn (i j : Fin 3) (hij : i ≠ j) : e (x i) ≠ e (x j) := by
      intro h'
      exact hij (congrArg Prod.fst (Option.some.inj (e.injective h')))
    have h₁ := three_neighbors_le_card (h 0) (h 1) (h 2)
      (hn 0 1 (by decide)) (hn 0 2 (by decide)) (hn 1 2 (by decide))
    have h₂ := hd (e none)
    omega

private def spider_incl (k : ℕ) : spider k ↪g spider (k+1) where
  toFun := Option.map fun p => (p.1,p.2.castSucc)
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp_all [Option.map, Prod.ext_iff]
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> rfl

private def tip (k : ℕ) (i : Fin 3) : Option (Fin 3 × Fin (k+1)) := some (i,Fin.last k)

private def previous (k : ℕ) (i : Fin 3) : Option (Fin 3 × Fin (k+1)) :=
  if k = 0 then none else some (i,⟨k-1,by omega⟩)

private theorem spider_tip_adj (k : ℕ) (i : Fin 3) (v : Option (Fin 3 × Fin (k+1))) :
    (spider (k+1)).Adj (tip k i) v ↔ v = previous k i := by
  cases v with
  | none =>
    change k = 0 ↔ none = previous k i
    by_cases h : k = 0 <;> simp [previous, h]
  | some v =>
    obtain ⟨j,w⟩ := v
    have hw := w.isLt
    change i = j ∧ (k+1 = w.val ∨ w.val+1 = k) ↔ some (j,w) = previous k i
    by_cases h : k = 0
    · simp [previous, h]
      omega
    · simp only [previous, if_neg h, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rintro ⟨hij, hw'⟩
        exact ⟨hij.symm, by omega⟩
      · rintro ⟨hij, hw'⟩
        exact ⟨hij.symm, Or.inr (by omega)⟩

private theorem spider_old_vertex_has_two_neighbors (k : ℕ) (v : Option (Fin 3 × Fin (k+1))) :
    ∃ a b, (spider (k+2)).Adj (spider_incl (k+1) v) a ∧
      (spider (k+2)).Adj (spider_incl (k+1) v) b ∧ a ≠ b := by
  cases v with
  | none =>
    exact ⟨some (0,0), some (1,0), rfl, rfl,
      fun H => (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst (Option.some.inj H))⟩
  | some v =>
    obtain ⟨i,w⟩ := v
    let next : Fin (k+2) := ⟨w.val+1, by have := w.isLt; omega⟩
    by_cases hw : w.val = 0
    · exact ⟨none, some (i,next), hw, ⟨rfl,Or.inl rfl⟩, by simp⟩
    · let prev : Fin (k+2) := ⟨w.val-1,by have := w.isLt; omega⟩
      refine ⟨some (i,prev), some (i,next), ⟨rfl,Or.inr ?_⟩, ⟨rfl,Or.inl rfl⟩, ?_⟩
      · change w.val-1+1 = w.val
        omega
      · intro he
        have hn := congrArg (fun p : Fin 3 × Fin (k+2) => p.2.val) (Option.some.inj he)
        change w.val-1 = w.val+1 at hn
        omega

private theorem spider_restrict {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (e : spider (k+2) ↪g G) : Nonempty (spider (k+1) ↪g pruned G) := by
  have h (v : Option (Fin 3 × Fin (k+1))) : Nat.card (G.neighborSet (e (spider_incl (k+1) v))) ≠ 1 := by
    intro he
    obtain ⟨a,b,ha,hb,hab⟩ := spider_old_vertex_has_two_neighbors k v
    exact e.injective.ne hab (Set.ncard_le_one_iff_subsingleton.mp he.le
      (e.map_adj_iff.mpr ha) (e.map_adj_iff.mpr hb))
  exact ⟨⟨⟨fun v => ⟨e (spider_incl (k+1) v), h v⟩,
    fun _ _ he => (spider_incl (k+1)).injective (e.injective (congrArg Subtype.val he))⟩,
    fun {_ _} => e.map_adj_iff.trans (spider_incl (k+1)).map_adj_iff⟩⟩

private theorem spider_grow {V : Type*} [Finite V] (G : SimpleGraph V) (hA : G.IsAcyclic) (k : ℕ)
    (e : spider (k+1) ↪g pruned G) : Nonempty (spider (k+2) ↪g G) := by
  classical
  let g : spider (k+1) ↪g G :=
    ⟨⟨fun v => (e v).val, fun _ _ he => e.injective (Subtype.ext he)⟩,
      fun {_ _} => e.map_adj_iff⟩
  have he (i : Fin 3) : (G.neighborSet (g (tip k i))).Nontrivial := by
    have hadj : G.Adj (g (tip k i)) (g (previous k i)) := g.map_adj_iff.mpr ((spider_tip_adj ..).mpr rfl)
    by_contra H
    have hs := Set.ncard_le_one_iff_subsingleton.mpr (Set.not_nontrivial_iff.mp H)
    have hn : 1 ≤ (G.neighborSet (g (tip k i))).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hadj⟩
    exact (e (tip k i)).2 (le_antisymm hs hn)
  have hex (i : Fin 3) : ∃ v, G.Adj (g (tip k i)) v ∧ v ≠ g (previous k i) := by
    obtain ⟨a,ha,b,hb,hab⟩ := he i
    by_cases H : a = g (previous k i)
    · exact ⟨b,hb,fun h => hab (H.trans h.symm)⟩
    · exact ⟨a,ha,H⟩
  choose fresh hfresh hprev using hex
  have hout (i : Fin 3) (v : Option (Fin 3 × Fin (k+1))) : fresh i ≠ g v := by
    intro h
    have hh := g.map_adj_iff.mp (h ▸ hfresh i)
    exact hprev i (h.trans (congrArg g ((spider_tip_adj ..).mp hh)))
  have hnew : Function.Injective fresh := by
    intro i j h
    by_contra! hij
    have htip : tip k i ≠ tip k j := fun he => hij (congrArg Prod.fst (Option.some.inj he))
    let a := g (tip k i)
    let b := g (tip k j)
    have hab : a ≠ b := g.injective.ne htip
    have ha : G.Adj a (fresh i) := hfresh i
    have hb : G.Adj b (fresh i) := h.symm ▸ hfresh j
    let q : G.Walk a b := .cons ha (.cons hb.symm .nil)
    have hq : q.IsPath := by simp [q, Walk.isPath_def, ha.ne, hb.ne.symm, hab]
    obtain ⟨p,hp⟩ := (spider_preconnected (k+1)).exists_isPath (tip k i) (tip k j)
    have hEq := congrArg (fun r : G.Path a b => r.1.support)
      ((hA.subsingleton_path a b).elim ⟨p.map g.toHom,hp.map g.injective⟩ ⟨q,hq⟩)
    change (p.map g.toHom).support = q.support at hEq
    have hin : fresh i ∈ q.support := by simp [q]
    rw [← hEq, Walk.support_map] at hin
    obtain ⟨v,_,hv⟩ := List.mem_map.mp hin
    exact hout i v hv.symm
  let f : Option (Fin 3 × Fin (k+2)) → V
    | none => g none
    | some (i,j) => Fin.lastCases (fresh i) (fun w => g (some (i,w))) j
  have f_old (v : Option (Fin 3 × Fin (k+1))) : f (spider_incl (k+1) v) = g v := by
    cases v with
    | none => rfl
    | some v =>
      obtain ⟨i,j⟩ := v
      change f (some (i,j.castSucc)) = g (some (i,j))
      simp [f]
  have f_new (i : Fin 3) : f (tip (k+1) i) = fresh i := by simp [f, tip]
  have parts (v : Option (Fin 3 × Fin (k+2))) :
      (∃ w, v = spider_incl (k+1) w) ∨ (∃ i, v = tip (k+1) i) := by
    cases v with
    | none => exact Or.inl ⟨none,rfl⟩
    | some v =>
      obtain ⟨i,j⟩ := v
      cases j using Fin.lastCases with
      | last => exact Or.inr ⟨i,rfl⟩
      | cast j => exact Or.inl ⟨some (i,j),rfl⟩
  have injective : Function.Injective f := by
    intro a b hab
    rcases parts a with ⟨v,rfl⟩ | ⟨i,rfl⟩ <;> rcases parts b with ⟨w,rfl⟩ | ⟨j,rfl⟩
    · simpa only [f_old, g.injective.eq_iff, (spider_incl (k+1)).injective.eq_iff] using hab
    · rw [f_old, f_new] at hab
      exact (hout j v hab.symm).elim
    · rw [f_new, f_old] at hab
      exact (hout i w hab).elim
    · rw [f_new, f_new] at hab
      exact congrArg (tip (k+1)) (hnew hab)
  have hprevious (i : Fin 3) : previous (k+1) i = spider_incl (k+1) (tip k i) := by
    change previous (k+1) i = some (i,(Fin.last k).castSucc)
    simp [previous, Fin.ext_iff]
  let hom : spider (k+2) →g G := ⟨f, fun {a b} hab => by
    rcases parts a with ⟨v,rfl⟩ | ⟨i,rfl⟩ <;> rcases parts b with ⟨w,rfl⟩ | ⟨j,rfl⟩
    · rw [f_old, f_old]
      exact g.map_adj_iff.mpr ((spider_incl (k+1)).map_adj_iff.mp hab)
    · have hv := (spider_tip_adj _ _ _).mp hab.symm
      rw [hprevious] at hv
      rw [f_old, f_new, (spider_incl (k+1)).injective hv]
      exact hfresh j
    · have hw := (spider_tip_adj _ _ _).mp hab
      rw [hprevious] at hw
      rw [f_new, f_old, (spider_incl (k+1)).injective hw]
      exact (hfresh i).symm
    · change _ ∧ (k+1+1 = k+1 ∨ k+1+1 = k+1) at hab
      omega⟩
  exact ⟨embedding_of_copy_into_forest (spider_preconnected _) hA (hom.toCopy injective)⟩

private theorem spider_succ_iff_pruned {V : Type*} [Finite V] (G : SimpleGraph V) (hA : G.IsAcyclic) (k : ℕ) :
    Nonempty (spider (k+2) ↪g G) ↔ Nonempty (spider (k+1) ↪g pruned G) :=
  ⟨fun ⟨e⟩ => spider_restrict G k e, fun ⟨e⟩ => spider_grow G hA k e⟩

private theorem pruned_acyclic {V : Type*} {G : SimpleGraph V} (hA : G.IsAcyclic) :
    (pruned G).IsAcyclic := hA.induce _

private theorem pathShape_iff_no_spider {V : Type*} [Finite V] (G : SimpleGraph V)
    (hP : G.Preconnected) (hA : G.IsAcyclic) : PathShape G ↔ ¬ Nonempty (spider 1 ↪g G) :=
  (pathShape_iff_degree G hP hA).trans (no_spider_one_iff_degree G hA).symm

private theorem no_complemented_spider {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (¬ Nonempty (spider k ↪g Gᶜ)) ↔ ¬ Nonempty ((spider k)ᶜ ↪g G) := by
  have e : (spider k ↪g Gᶜ) ≃ ((spider k)ᶜ ↪g Gᶜᶜ) := Embedding.complEquiv
  simpa only [compl_compl] using e.nonempty_congr.not

/-- Complements of trees and their path, caterpillar, and lobster cases. -/
theorem OMA.solution : type_of% @OMA.S_mo_415193.main := by
  constructor
  · intro n G hn
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact maximal_noBiclique G
  · intro n G hT
    have hP := hT.connected.preconnected
    have hA := hT.isAcyclic
    have hP₁ := pruned_preconnected hP
    have hA₁ := pruned_acyclic hA
    have hP₂ := pruned_preconnected hP₁
    have hA₂ := pruned_acyclic hA₁
    refine ⟨complement_coloring G hT, chordal_iff_diameter G hT, ?_,
      pathShape_iff_degree Gᶜ hP hA, ?_, ?_⟩
    · intro hn
      let := Fin.nontrivial_iff_two_le.mpr hn
      rw [disconnected_iff_isolate G hA]
      exact ⟨fun ⟨v, hv⟩ => ⟨v, hv, fun _ _ => clique_of_isolate G hA hv⟩,
        fun ⟨v, hv, _⟩ => ⟨v,hv⟩⟩
    · rw [compl_delete_eq]
      exact (pathShape_iff_no_spider _ hP₁ hA₁).trans
        ((spider_succ_iff_pruned Gᶜ hA 0).not.symm.trans (no_complemented_spider G 2))
    · refine (Iff.of_eq (congrArg (fun H => PathShape H) (compl_delete_eq (deleteCodegreeOne G)))).trans ?_
      refine (Iff.of_eq (congrArg (fun H => PathShape (pruned H)) (compl_delete_eq G))).trans ?_
      exact (pathShape_iff_no_spider _ hP₂ hA₂).trans
        ((spider_succ_iff_pruned _ hA₁ 0).not.symm.trans
          ((spider_succ_iff_pruned Gᶜ hA 1).not.symm.trans (no_complemented_spider G 3)))
