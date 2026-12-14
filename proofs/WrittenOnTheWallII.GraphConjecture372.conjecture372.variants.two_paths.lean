import FormalConjectures.WrittenOnTheWallII.GraphConjecture372

open SimpleGraph

namespace OMA372

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α}

private def NB2 (T : SimpleGraph α) (y : α) : Prop :=
  ∀ a b c, T.Adj y a → T.Adj y b → T.Adj y c → a = b ∨ a = c ∨ b = c

private lemma card_le_of_inj (D X : Finset α) (hD : T.IsTotalDominating (D : Set α))
    (hcov : T.IsVertexCover (X : Set α))
    (hX : ∀ x ∈ X, x ∉ D → ∃ y, y ∈ D ∧ y ∉ X ∧ T.Adj x y ∧ NB2 T y) :
    T.vertexCoverNum.toNat ≤ D.card := by
  classical
  have hvc : T.vertexCoverNum.toNat ≤ X.card := by
    have h := hcov.vertexCoverNum_le; rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact ENat.toNat_le_of_le_natCast h
  have hx (x : ↥(X \ D)) := Finset.mem_sdiff.mp x.prop
  choose f hf using fun (x : ↥(X \ D)) => hX x (hx x).1 (hx x).2
  have inj : Function.Injective f := fun x y he => by
    obtain ⟨z, hz, hza⟩ := hD (f x)
    rcases (hf x).2.2.2 x y z (hf x).2.2.1.symm (he ▸ (hf y).2.2.1).symm hza with h | h | h
    · exact Subtype.ext h
    · exact ((hx x).2 (h ▸ hz)).elim
    · exact ((hx y).2 (h ▸ hz)).elim
  have hcard := Fintype.card_le_of_injective
    (fun x => (⟨f x, Finset.mem_sdiff.mpr ⟨(hf x).1, (hf x).2.1⟩⟩ : ↥(D \ X)))
    fun _ _ h => inj (Subtype.mk.inj h)
  rw [Fintype.card_coe, Fintype.card_coe] at hcard
  have h1 := Finset.card_sdiff_add_card_inter X D
  have h2 := Finset.card_sdiff_add_card_inter D X
  rw [Finset.inter_comm D X] at h2
  omega

private def PX {a b : α} (p : T.Walk a b) (c : Prop) (v : α) : Prop :=
  ∃ i, i ≤ p.length ∧ p.getVert i = v ∧ (Even i ↔ c)

private lemma PX_getVert {a b : α} {p : T.Walk a b} (hp : p.IsPath) (c : Prop) {i : ℕ} (hi : i ≤ p.length) :
    PX p c (p.getVert i) ↔ (Even i ↔ c) :=
  ⟨fun ⟨_, hj, hjv, hjc⟩ => hp.getVert_injOn hj hi hjv ▸ hjc, fun h => ⟨i, hi, rfl, h⟩⟩

private lemma PX_edge {a b : α} {p : T.Walk a b} (hp : p.IsPath) (c : Prop) {x y : α}
    (h : s(x, y) ∈ p.edges) : PX p c x ↔ ¬PX p c y := by
  obtain ⟨i, hi, he⟩ := p.mk_mem_edges_iff_exists.mp h
  have h1 := PX_getVert hp c (i := i) (by omega)
  have h2 := PX_getVert hp c (i := i + 1) (by omega)
  have hpar : Even (i + 1) ↔ ¬Even i := Nat.even_add_one
  rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> (rw [← hx, ← hy, h1, h2, hpar]; tauto)

private lemma path_NB {a b : α} {p : T.Walk a b} (hp : p.IsPath) {y u v w : α} (hy : y ∈ p.support)
    (hu : s(y, u) ∈ p.edges) (hv : s(y, v) ∈ p.edges) (hw : s(y, w) ∈ p.edges) :
    u = v ∨ u = w ∨ v = w := by
  obtain ⟨k, hk, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have nbr {z : α} (hz : s(y, z) ∈ p.edges) : z = p.getVert (k + 1) ∨ z = p.getVert (k - 1) := by
    obtain ⟨i, hi, he⟩ := p.mk_mem_edges_iff_exists.mp hz
    rcases Sym2.eq_iff.mp he with ⟨hx, hz'⟩ | ⟨hz', hx⟩
    · exact Or.inl (hp.getVert_injOn (show i ≤ p.length by omega) hkl (hx.trans hk.symm) ▸ hz'.symm)
    · have : i + 1 = k := hp.getVert_injOn (show i + 1 ≤ p.length by omega) hkl (hx.trans hk.symm)
      exact Or.inr (by subst this; simp [hz'])
  rcases nbr hu with h1 | h1 <;> rcases nbr hv with h2 | h2 <;> rcases nbr hw with h3 | h3 <;>
    (subst h1 h2 h3; simp)

private lemma sym2_ne {x y u w : α} (hx : x ≠ u) (hx' : x ≠ w) : s(x, y) ≠ s(u, w) := fun h => by
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> [exact hx h1; exact hx' h1]

private lemma card_support {a b : α} {p : T.Walk a b} (hp : p.IsPath) :
    p.support.toFinset.card = p.length + 1 := by
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]

private lemma card_edges {a b : α} {p : T.Walk a b} (hp : p.IsPath) :
    p.edges.toFinset.card = p.length := by
  rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]

private lemma edges_sub [Fintype T.edgeSet] {a b : α} (p : T.Walk a b) : p.edges.toFinset ⊆ T.edgeFinset :=
  fun _ he => mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))

private lemma one_path (hT : T.IsTree) {a b : α} (p : T.Walk a b) (hp : p.IsPath)
    (hcov : ∀ v, v ∈ p.support) (D : Finset α) (hD : T.IsTotalDominating (D : Set α)) :
    T.vertexCoverNum.toNat ≤ D.card := by
  classical
  have hn : Fintype.card α = p.length + 1 := by
    rw [← Finset.card_univ, ← show p.support.toFinset = Finset.univ by ext v; simp [hcov v], card_support hp]
  have hE : p.edges.toFinset = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le (edges_sub p) (by have := hT.card_edgeFinset; rw [card_edges hp]; omega)
  have hall (x y : α) (h : T.Adj x y) : s(x, y) ∈ p.edges :=
    List.mem_toFinset.mp (hE ▸ mem_edgeFinset.mpr h)
  let X := Finset.univ.filter fun v => PX p True v
  refine card_le_of_inj D X hD (fun x y h => by have := PX_edge hp True (hall x y h); simp [X]; tauto)
    fun x hx _ => ?_
  obtain ⟨y, hyD, hxy⟩ := hD x
  exact ⟨y, hyD, by simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact (PX_edge hp True (hall x y hxy)).mp hx,
    hxy, fun _ _ _ ha hb hc => path_NB hp (hcov y) (hall _ _ ha) (hall _ _ hb) (hall _ _ hc)⟩

private lemma two_path (hT : T.IsTree) {a1 b1 a2 b2 : α} (p1 : T.Walk a1 b1) (p2 : T.Walk a2 b2)
    (hp1 : p1.IsPath) (hp2 : p2.IsPath) (hdisj : ∀ v, v ∈ p1.support → v ∉ p2.support)
    (hcov : ∀ v, v ∈ p1.support ∨ v ∈ p2.support) (D : Finset α) (hD : T.IsTotalDominating (D : Set α)) :
    T.vertexCoverNum.toNat ≤ D.card := by
  classical
  obtain ⟨W⟩ := hT.connected a1 a2
  obtain ⟨d, -, hu1, hw1⟩ := W.exists_boundary_dart {v | v ∈ p1.support} p1.start_mem_support
    fun h => hdisj a2 h p2.start_mem_support
  set u := d.fst; set w := d.snd
  have hw2 : w ∈ p2.support := (hcov w).resolve_left hw1
  have hu2 : u ∉ p2.support := hdisj u hu1
  have huw : T.Adj u w := d.adj
  have hsd : Disjoint p1.support.toFinset p2.support.toFinset :=
    Finset.disjoint_left.mpr fun v h1 h2 => hdisj v (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hn : Fintype.card α = (p1.length + 1) + (p2.length + 1) := by
    rw [← Finset.card_univ, ← show p1.support.toFinset ∪ p2.support.toFinset = Finset.univ by
      ext v; simp [hcov v], Finset.card_union_of_disjoint hsd, card_support hp1, card_support hp2]
  have hEd : Disjoint p1.edges.toFinset p2.edges.toFinset := Finset.disjoint_left.mpr fun e h1 h2 => by
    induction e using Sym2.ind with | h x y =>
      exact hdisj x (p1.fst_mem_support_of_mem_edges (List.mem_toFinset.mp h1))
        (p2.fst_mem_support_of_mem_edges (List.mem_toFinset.mp h2))
  have hnot : s(u, w) ∉ p1.edges.toFinset ∪ p2.edges.toFinset := fun h => by
    rcases Finset.mem_union.mp h with h | h
    · exact hw1 (p1.snd_mem_support_of_mem_edges (List.mem_toFinset.mp h))
    · exact hu2 (p2.fst_mem_support_of_mem_edges (List.mem_toFinset.mp h))
  have hE : insert s(u, w) (p1.edges.toFinset ∪ p2.edges.toFinset) = T.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le (fun e he => ?_) ?_
    · rcases Finset.mem_insert.mp he with rfl | he
      · exact mem_edgeFinset.mpr huw
      · rcases Finset.mem_union.mp he with h | h <;> [exact edges_sub p1 h; exact edges_sub p2 h]
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hEd, card_edges hp1, card_edges hp2]
      have := hT.card_edgeFinset; omega
  have hall (x y : α) (h : T.Adj x y) : s(x, y) = s(u, w) ∨ s(x, y) ∈ p1.edges ∨ s(x, y) ∈ p2.edges := by
    have : s(x, y) ∈ T.edgeFinset := mem_edgeFinset.mpr h; rw [← hE] at this; simpa using this
  have hNB (y : α) (hyu : y ≠ u) (hyw : y ≠ w) : NB2 T y := fun _ _ _ ha hb hc => by
    have hloc {z} (h : T.Adj y z) : (y ∈ p1.support → s(y, z) ∈ p1.edges) ∧ (y ∈ p2.support → s(y, z) ∈ p2.edges) := by
      rcases hall y z h with h' | h' | h'
      · exact absurd h' (sym2_ne hyu hyw)
      · exact ⟨fun _ => h', fun hy2 => absurd hy2 (hdisj y (p1.fst_mem_support_of_mem_edges h'))⟩
      · exact ⟨fun hy1 => absurd (p2.fst_mem_support_of_mem_edges h') (hdisj y hy1), fun _ => h'⟩
    rcases hcov y with hy | hy
    · exact path_NB hp1 hy ((hloc ha).1 hy) ((hloc hb).1 hy) ((hloc hc).1 hy)
    · exact path_NB hp2 hy ((hloc ha).2 hy) ((hloc hb).2 hy) ((hloc hc).2 hy)
  obtain ⟨iu, hiu, hiul⟩ := Walk.mem_support_iff_exists_getVert.mp hu1
  obtain ⟨iw, hiw, hiwl⟩ := Walk.mem_support_iff_exists_getVert.mp hw2
  let eligible (x z : α) := x ∈ D ∨ ∃ y ∈ D, T.Adj x y ∧ y ≠ z
  let c := Even iu ↔ eligible u w
  let c' := Even iw ↔ eligible w u
  let X := Finset.univ.filter fun v => PX p1 c v ∨ PX p2 c' v
  have memX1 (v : α) (hv : v ∈ p1.support) : v ∈ X ↔ PX p1 c v := by
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.resolve_right fun ⟨i, _, hi, _⟩ => hdisj v hv (hi ▸ p2.getVert_mem_support i), Or.inl⟩
  have memX2 (v : α) (hv : v ∈ p2.support) : v ∈ X ↔ PX p2 c' v := by
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.resolve_left fun ⟨i, _, hi, _⟩ => hdisj v (hi ▸ p1.getVert_mem_support i) hv, Or.inr⟩
  have edgeX (x y : α) (h : s(x, y) ∈ p1.edges ∨ s(x, y) ∈ p2.edges) : x ∈ X ↔ y ∉ X := by
    rcases h with h | h
    · rw [memX1 x (p1.fst_mem_support_of_mem_edges h), memX1 y (p1.snd_mem_support_of_mem_edges h)]
      exact PX_edge hp1 c h
    · rw [memX2 x (p2.fst_mem_support_of_mem_edges h), memX2 y (p2.snd_mem_support_of_mem_edges h)]
      exact PX_edge hp2 c' h
  have uX : u ∈ X ↔ (Even iu ↔ c) := by rw [memX1 u hu1, ← hiu, PX_getVert hp1 c hiul]
  have wX : w ∈ X ↔ (Even iw ↔ c') := by rw [memX2 w hw2, ← hiw, PX_getVert hp2 c' hiwl]
  have hu : u ∈ X ↔ eligible u w := by by_cases e : Even iu <;> simp [uX, c, e]
  have hw : w ∈ X ↔ eligible w u := by by_cases e : Even iw <;> simp [wX, c', e]
  have h1 : u ∈ X ∨ w ∈ X := by
    by_cases h : eligible u w
    · exact Or.inl (hu.mpr h)
    · obtain ⟨y, hyD, hy⟩ := hD u
      exact Or.inr (hw.mpr (Or.inl ((by_contra fun hn => h (Or.inr ⟨y, hyD, hy, hn⟩) : y = w) ▸ hyD)))
  refine card_le_of_inj D X hD (fun x y h => ?_) fun x hx hxD => ?_
  · simp only [Finset.mem_coe]
    rcases hall x y h with h' | h'
    · rcases Sym2.eq_iff.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h1; exact h1.symm]
    · by_cases hx : x ∈ X
      · exact Or.inl hx
      · exact Or.inr (by_contra fun hy => hx ((edgeX x y h').2 hy))
  · have h3 : ∃ y ∈ D, T.Adj x y ∧ s(x, y) ≠ s(u, w) := by
      by_cases hxu : x = u
      · subst x; obtain ⟨y, hyD, hy, hyw⟩ := (hu.mp hx).resolve_left hxD
        exact ⟨y, hyD, hy, fun h => hyw (Sym2.congr_right.mp h)⟩
      by_cases hxw : x = w
      · subst x; obtain ⟨y, hyD, hy, hyu⟩ := (hw.mp hx).resolve_left hxD
        exact ⟨y, hyD, hy, fun h => hyu (Sym2.congr_right.mp (Sym2.eq_swap (a := u) ▸ h))⟩
      obtain ⟨y, hyD, hy⟩ := hD x; exact ⟨y, hyD, hy, sym2_ne hxu hxw⟩
    obtain ⟨y, hyD, hxy, hne⟩ := h3
    have hyX : y ∉ X := (edgeX x y ((hall x y hxy).resolve_left hne)).mp hx
    exact ⟨y, hyD, hyX, hxy, hNB y (fun e => hyX (e ▸ hu.mpr (Or.inl (e ▸ hyD))))
      (fun e => hyX (e ▸ hw.mpr (Or.inl (e ▸ hyD))))⟩

end OMA372

theorem OMA.solution :
    type_of% @WrittenOnTheWallII.GraphConjecture372.conjecture372.variants.two_paths := by
  classical
  intro α _ _ T hT hn hp
  have hne : {k | ∃ P : Finset (Finset α), P.card = k ∧ T.IsPathCover P}.Nonempty := by
    refine ⟨_, Finset.univ.image ({·}), rfl, ?_, ?_, ?_⟩
    · intro s1 h1 s2 h2 hne
      obtain ⟨v1, -, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨v2, -, rfl⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_singleton.mpr fun h => hne (h ▸ rfl)
    · intro v _; exact Finset.mem_biUnion.mpr ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v), Finset.mem_singleton_self v⟩
    · intro s hs; obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hs; exact ⟨v, v, Walk.nil, .nil, by simp⟩
  obtain ⟨P, hPc, hP⟩ := Nat.sInf_mem hne
  have huniv : T.IsTotalDominating ((Finset.univ : Finset α) : Set α) := fun v => by
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    obtain ⟨W⟩ := hT.connected v w
    cases W with
    | nil => exact absurd rfl hw
    | cons h _ => exact ⟨_, by simp, h⟩
  obtain ⟨D, hD⟩ := Nat.sInf_mem (show {n | ∃ D : Finset α, T.IsTotalNDominatingSet n D}.Nonempty from ⟨_, Finset.univ, huniv, rfl⟩)
  have hDc : D.card = T.totalDominationNumber := hD.card_eq
  have hPc' : P.card ≤ 2 := hPc.trans_le hp
  rw [← hDc]
  have hmem (v : α) : ∃ s ∈ P, v ∈ s := by simpa using Finset.mem_biUnion.mp (hP.2.1 (Finset.mem_univ v))
  obtain ⟨v0⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hPpos : 0 < P.card := let ⟨s, hs, _⟩ := hmem v0; Finset.card_pos.mpr ⟨s, hs⟩
  rcases (show P.card = 1 ∨ P.card = 2 by omega) with h1 | h2
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨a, b, p, hpp, hs⟩ := hP.2.2 s (Finset.mem_singleton_self s)
    exact OMA372.one_path hT p hpp (fun v => let ⟨s', hs', hv⟩ := hmem v
      List.mem_toFinset.mp (hs ▸ Finset.mem_singleton.mp hs' ▸ hv)) D hD.isTotalDominating
  · obtain ⟨s1, s2, hne12, rfl⟩ := Finset.card_eq_two.mp h2
    obtain ⟨a1, b1, p1, hp1, hs1⟩ := hP.2.2 s1 (by simp)
    obtain ⟨a2, b2, p2, hp2, hs2⟩ := hP.2.2 s2 (by simp)
    have hdj := hP.1 s1 (by simp) s2 (by simp) hne12
    refine OMA372.two_path hT p1 p2 hp1 hp2 (fun v h1 h2 => ?_) (fun v => ?_) D hD.isTotalDominating
    · rw [hs1, hs2] at hdj
      exact Finset.disjoint_left.mp hdj (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)
    · obtain ⟨s', hs', hv⟩ := hmem v
      rcases Finset.mem_insert.mp hs' with rfl | hs'
      · exact Or.inl (List.mem_toFinset.mp (hs1 ▸ hv))
      · exact Or.inr (List.mem_toFinset.mp (hs2 ▸ Finset.mem_singleton.mp hs' ▸ hv))
