import OMAReductions.R_Erdos628_erdos_628_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos757.erdos_757.variants.lowerBound.R1.H1.R1.H3.R1.H1.lean (author @AlexZander-666)
-- (Tutte-Berge formula, adapted there from Juan Pablo Traverso Gianini, jtraverso/berge-matching, Apache-2.0)
open SimpleGraph

namespace BergeMatching

variable {V : Type*}

/-- The number of connected components of odd order of `G − U` (as in Mathlib's
`SimpleGraph.IsTutteViolator`). -/
noncomputable def oddCount (G : SimpleGraph V) (U : Set V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard
private lemma ncard_oddComponents_congr {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') : H.oddComponents.ncard = H'.oddComponents.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (e.connectedComponentEquiv.subtypeEquiv fun c => ?_)
  simp only [Set.mem_ofPred_eq]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (ConnectedComponent.isoEquivSupp e c)]

open Finset in
private lemma ncard_verts_eq_two_mul [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have h := M.spanningCoe.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, M.spanningCoe.degree v = if v ∈ M.verts then 1 else 0 := by
    intro v
    rw [Subgraph.degree_spanningCoe]
    split_ifs with hv
    · exact (Subgraph.isMatching_iff_forall_degree.1 hM) v hv
    · exact Subgraph.degree_of_notMem_verts hv
  simp only [hdeg, Finset.sum_boole, Nat.cast_id] at h
  have e1 : M.verts.ncard = #{x | x ∈ M.verts} := by
    rw [← Set.ncard_coe_finset]; congr; ext; simp
  have e2 : M.edgeSet.ncard = #M.spanningCoe.edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, Subgraph.edgeSet_spanningCoe]
  rw [e1, e2, h]

/-- The graph `G` with `d` extra universal vertices. -/
private def aug (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj x y := x ≠ y ∧ ∀ a b, x = .inl a → y = .inl b → G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun a b hx hy => (h.2 b a hy hx).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] private lemma aug_adj_inl_inl {G : SimpleGraph V} {d : ℕ} {a b : V} :
    (aug G d).Adj (.inl a) (.inl b) ↔ G.Adj a b := by
  change _ ∧ _ ↔ _
  refine ⟨fun h => h.2 a b rfl rfl, fun h => ⟨fun h' => h.ne (Sum.inl_injective h'), ?_⟩⟩
  rintro a' b' ha hb
  cases ha; cases hb; exact h

@[simp] private lemma aug_adj_inl_inr {G : SimpleGraph V} {d : ℕ} {a : V} {i : Fin d} :
    (aug G d).Adj (.inl a) (.inr i) :=
  show _ ∧ _ from ⟨Sum.inl_ne_inr, fun _ _ _ h => by cases h⟩

@[simp] private lemma aug_adj_inr_inl {G : SimpleGraph V} {d : ℕ} {a : V} {i : Fin d} :
    (aug G d).Adj (.inr i) (.inl a) :=
  aug_adj_inl_inr.symm

/-- The set of vertices of `aug G d` corresponding to `U` together with all new vertices. -/
private def augSet (U : Set V) (d : ℕ) : Set (V ⊕ Fin d) := Sum.inl '' U ∪ Set.range Sum.inr

@[simp] private lemma inl_mem_augSet {U : Set V} {d : ℕ} {a : V} :
    (Sum.inl a : V ⊕ Fin d) ∈ augSet U d ↔ a ∈ U := by
  simp [augSet]

@[simp] private lemma inr_mem_augSet {U : Set V} {d : ℕ} {i : Fin d} :
    (Sum.inr i : V ⊕ Fin d) ∈ augSet U d := by
  simp [augSet]

private lemma ncard_augSet [Finite V] (U : Set V) (d : ℕ) : (augSet U d).ncard = U.ncard + d := by
  rw [augSet, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Set.disjoint_left]
  rintro _ ⟨a, _, rfl⟩ ⟨i, hi⟩
  cases hi

private lemma oddCount_aug_augSet [Finite V] (G : SimpleGraph V) (U : Set V) (d : ℕ) :
    oddCount (aug G d) (augSet U d) = oddCount G U := by
  let f : ((⊤ : G.Subgraph).deleteVerts U).verts →
      ((⊤ : (aug G d).Subgraph).deleteVerts (augSet U d)).verts :=
    fun a => ⟨Sum.inl a.1, by
      have := a.2
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and, augSet, Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
        Set.mem_range, reduceCtorEq, exists_false, or_false] at this ⊢
      exact this⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x, hx⟩
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
      true_and, augSet, Set.mem_union, Set.mem_image, Set.mem_range, not_or] at hx
    rcases x with a | i
    · refine ⟨⟨a, ?_⟩, rfl⟩
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and]
      exact fun ha => hx.1 ⟨a, ha, rfl⟩
    · exact absurd ⟨i, rfl⟩ hx.2
  let e : ((⊤ : G.Subgraph).deleteVerts U).coe ≃g
      ((⊤ : (aug G d).Subgraph).deleteVerts (augSet U d)).coe :=
    { Equiv.ofBijective f hf with
      map_rel_iff' := by
        intro a b
        simp [f, inl_mem_augSet] }
  exact (ncard_oddComponents_congr e).symm

/-- The copy of a subgraph `M` of `G` inside `aug G d`. -/
private def liftSub {G : SimpleGraph V} (M : G.Subgraph) (d : ℕ) : (aug G d).Subgraph where
  verts := Sum.inl '' M.verts
  Adj x y := ∃ a b, x = .inl a ∧ y = .inl b ∧ M.Adj a b
  adj_sub := by
    rintro _ _ ⟨a, b, rfl, rfl, h⟩
    exact aug_adj_inl_inl.2 (M.adj_sub h)
  edge_vert := by
    rintro _ _ ⟨a, b, rfl, rfl, h⟩
    exact ⟨a, M.edge_vert h, rfl⟩
  symm := ⟨by
    rintro _ _ ⟨a, b, rfl, rfl, h⟩
    exact ⟨b, a, rfl, rfl, h.symm⟩⟩

private lemma liftSub_isMatching {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) (d : ℕ) :
    (liftSub M d).IsMatching := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, hu⟩ := hM ha
  refine ⟨.inl b, ⟨a, b, rfl, rfl, hb⟩, ?_⟩
  rintro _ ⟨a', b', h1, rfl, h⟩
  cases h1
  rw [hu b' h]

lemma card_deleteVerts_add [Finite V] (G : SimpleGraph V) (U : Set V) :
    Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Nat.card V := by
  have : ((⊤ : G.Subgraph).deleteVerts U).verts = Uᶜ := by ext; simp
  rw [this, Nat.card_coe_set_eq, add_comm, Set.ncard_add_ncard_compl]

private lemma aug_no_tutteViolator [Finite V] (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ U : Set V, oddCount G U ≤ U.ncard + d) (hpar : Even (Nat.card V + d))
    (W : Set (V ⊕ Fin d)) : ¬ (aug G d).IsTutteViolator W := by
  intro hW
  rw [IsTutteViolator] at hW
  by_cases h : ∀ i, Sum.inr i ∈ W
  · have hWeq : W = augSet (Sum.inl ⁻¹' W) d := by
      ext x
      rcases x with a | i
      · simp
      · simp [h i]
    have h1 : oddCount (aug G d) W ≤ W.ncard := by
      rw [hWeq, oddCount_aug_augSet, ncard_augSet]
      exact hd _
    exact absurd hW (not_lt.2 h1)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    set H := ((⊤ : (aug G d).Subgraph).deleteVerts W).coe
    have hj : (Sum.inr i : V ⊕ Fin d) ∈ ((⊤ : (aug G d).Subgraph).deleteVerts W).verts := by
      simpa using hi
    have hconn : ∀ x : ((⊤ : (aug G d).Subgraph).deleteVerts W).verts,
        H.connectedComponentMk x = H.connectedComponentMk ⟨_, hj⟩ := by
      rintro ⟨x, hx⟩
      by_cases hxi : x = Sum.inr i
      · subst hxi; rfl
      · apply ConnectedComponent.connectedComponentMk_eq_of_adj
        have hx' : x ∉ W := by simpa using hx
        simp only [H, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.verts_top,
          Set.mem_univ, true_and, Subgraph.top_adj]
        refine ⟨hx', hi, ?_⟩
        rcases x with a | i'
        · exact aug_adj_inl_inr
        · refine ⟨hxi, fun _ _ h _ => by cases h⟩
    have hle : H.oddComponents.ncard ≤ 1 := by
      refine (Set.ncard_le_one (Set.toFinite _)).2 fun c _ c' _ => ?_
      induction c using ConnectedComponent.ind
      induction c' using ConnectedComponent.ind
      exact (hconn _).trans (hconn _).symm
    have hW0 : W.ncard = 0 := by
      change W.ncard < H.oddComponents.ncard at hW
      omega
    have hodd : Odd H.oddComponents.ncard := by
      change W.ncard < H.oddComponents.ncard at hW
      have : H.oddComponents.ncard = 1 := by omega
      rw [this]; exact odd_one
    rw [odd_ncard_oddComponents] at hodd
    have := card_deleteVerts_add (aug G d) W
    rw [hW0, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin] at this
    rw [Nat.add_zero] at this
    change Odd (Nat.card ((⊤ : (aug G d).Subgraph).deleteVerts W).verts) at hodd
    rw [this] at hodd
    exact (Nat.not_even_iff_odd.2 hodd) hpar
theorem two_mul_card_add_le [Finite V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    (U : Set V) : 2 * M.edgeSet.ncard + oddCount G U ≤ Nat.card V + U.ncard := by
  classical
  set d := (M.vertsᶜ).ncard with hd
  let s : Set (V ⊕ Fin d) := Sum.inl '' M.vertsᶜ
  let t : Set (V ⊕ Fin d) := Set.range Sum.inr
  have hst : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨i, hi⟩
    cases hi
  have hcard : Nat.card s = Nat.card t := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨f⟩ := Finite.card_eq.1 hcard
  have hadj : ∀ v : s, (aug G d).Adj v (f v) := by
    rintro ⟨_, a, _, rfl⟩
    generalize f _ = y
    obtain ⟨_, i, rfl⟩ := y
    exact aug_adj_inl_inr
  obtain ⟨M2, hM2v, hM2⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hst f hadj
  have hM1 := liftSub_isMatching hM d
  have hdisj : Disjoint (liftSub M d).support M2.support := by
    rw [hM1.support_eq_verts, hM2.support_eq_verts, hM2v, Set.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      cases hab
      exact hb ha
    · rw [Set.disjoint_left]
      rintro _ ⟨a, _, rfl⟩ ⟨i, hi⟩
      cases hi
  have hperf : (liftSub M d ⊔ M2).IsPerfectMatching := by
    refine ⟨hM1.sup hM2 hdisj, fun x => ?_⟩
    rw [Subgraph.verts_sup, hM2v]
    rcases x with a | i
    · by_cases ha : a ∈ M.verts
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  have h1 := not_isTutteViolator_of_isPerfectMatching hperf (augSet U d)
  rw [IsTutteViolator, not_lt] at h1
  have h2 : oddCount (aug G d) (augSet U d) ≤ U.ncard + d := by
    rw [← ncard_augSet]; exact h1
  rw [oddCount_aug_augSet] at h2
  have h3 := Set.ncard_add_ncard_compl M.verts
  rw [ncard_verts_eq_two_mul hM] at h3
  omega

/-- **The Tutte–Berge formula.** A finite graph has a matching `M` and a vertex set `U` with
`2 |M| + odd(G − U) = |V| + |U|`. -/
theorem exists_tutte_berge [Finite V] (G : SimpleGraph V) :
    ∃ (M : G.Subgraph) (U : Set V), M.IsMatching ∧
      2 * M.edgeSet.ncard + oddCount G U = Nat.card V + U.ncard := by
  classical
  obtain ⟨U0, hU0⟩ := Finite.exists_max (fun U : Set V => (oddCount G U : ℤ) - U.ncard)
  have hge : U0.ncard ≤ oddCount G U0 := by
    have := hU0 ∅
    simp only [Set.ncard_empty, Nat.cast_zero, sub_zero] at this
    omega
  set d := oddCount G U0 - U0.ncard with hd
  have hdU : ∀ U : Set V, oddCount G U ≤ U.ncard + d := by
    intro U
    have := hU0 U
    omega
  have hpar : Even (Nat.card V + d) := by
    have h1 := (odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts U0).coe))
    have h2 := card_deleteVerts_add G U0
    change Odd (oddCount G U0) ↔ _ at h1
    rw [← h2]
    rcases Nat.even_or_odd (oddCount G U0) with he | ho
    · have : Even (Nat.card ((⊤ : G.Subgraph).deleteVerts U0).verts) := by
        rw [← Nat.not_odd_iff_even, ← h1, Nat.not_odd_iff_even]; exact he
      have : Nat.card ((⊤ : G.Subgraph).deleteVerts U0).verts + U0.ncard + d =
          Nat.card ((⊤ : G.Subgraph).deleteVerts U0).verts + oddCount G U0 := by omega
      rw [this]; exact Even.add (by assumption) he
    · have h3 := h1.1 ho
      have : Nat.card ((⊤ : G.Subgraph).deleteVerts U0).verts + U0.ncard + d =
          Nat.card ((⊤ : G.Subgraph).deleteVerts U0).verts + oddCount G U0 := by omega
      rw [this]; exact Odd.add_odd h3 ho
  obtain ⟨M', hM'⟩ := tutte.2 (aug_no_tutteViolator G d hdU hpar)
  let M : G.Subgraph :=
    { verts := {a | ∃ b, M'.Adj (.inl a) (.inl b)}
      Adj a b := M'.Adj (.inl a) (.inl b)
      adj_sub := fun h => aug_adj_inl_inl.1 (M'.adj_sub h)
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => h.symm⟩ }
  have hM : M.IsMatching := by
    rintro a ⟨b, hb⟩
    exact ⟨b, hb, fun c hc => Sum.inl_injective (hM'.1.eq_of_adj_left hc hb)⟩
  have hp : ∀ a : V, ∃ y, M'.Adj (.inl a) y := fun a => (hM'.1 (hM'.2 (.inl a))).exists
  choose p hp using hp
  have hcompl : (M.vertsᶜ).ncard ≤ d := by
    have := Set.ncard_le_ncard_of_injOn (s := M.vertsᶜ)
      (t := Set.range (Sum.inr : Fin d → V ⊕ Fin d)) p ?_ ?_
    · rwa [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
        Fintype.card_fin] at this
    · intro a ha
      rcases hpa : p a with b | i
      · exact absurd ⟨b, hpa ▸ hp a⟩ ha
      · exact ⟨i, rfl⟩
    · intro a _ a' _ h
      have := hM'.1.eq_of_adj_right (hp a) (h ▸ hp a')
      exact Sum.inl_injective this
  have hweak := two_mul_card_add_le hM U0
  have h3 := Set.ncard_add_ncard_compl M.verts
  rw [ncard_verts_eq_two_mul hM] at h3
  exact ⟨M, U0, hM, by omega⟩

end BergeMatching

namespace W5Gallai

open BergeMatching

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The complement of `G` on the vertices of `W`. -/
def Hc (G : SimpleGraph V) (W : Finset V) : SimpleGraph W where
  Adj x y := x ≠ y ∧ ¬ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] lemma Hc_adj (G : SimpleGraph V) (W : Finset V) (x y : W) :
    (Hc G W).Adj x y ↔ x ≠ y ∧ ¬ G.Adj x y := Iff.rfl

/-- A matching of the complement gives a proper colouring with `|W| - |M|` colours. -/
theorem color_of_matching (G : SimpleGraph V) (W : Finset V) (M : (Hc G W).Subgraph)
    (hM : M.IsMatching) :
    ∃ c : V → ℕ, (∀ p ∈ W, ∀ q ∈ W, G.Adj p q → c p ≠ c q) ∧
      (W.image c).card + M.edgeSet.ncard ≤ W.card ∧
      (∀ x y : W, c x = c y → x = y ∨ M.Adj x y) ∧ (∀ x y : W, M.Adj x y → c x = c y) := by
  classical
  let f : W → Sym2 W := fun x =>
    if hx : x ∈ M.verts then s(x, (hM hx).exists.choose) else s(x, x)
  have hf : ∀ x y, f x = f y → x = y ∨ M.Adj x y := by
    intro x y hxy
    simp only [f] at hxy
    split_ifs at hxy with hx hy hy
    · rcases Sym2.eq_iff.1 hxy with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Or.inl h1
      · right
        have := (hM hx).exists.choose_spec
        rw [h2] at this
        exact this
    · rcases Sym2.eq_iff.1 hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Or.inl h1
    · rcases Sym2.eq_iff.1 hxy with ⟨h1, _⟩ | ⟨_, h1⟩
      · exact Or.inl h1
      · exact Or.inl h1
    · rcases Sym2.eq_iff.1 hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Or.inl h1
  let e := Fintype.equivFin (Sym2 W)
  let c : V → ℕ := fun v => if h : v ∈ W then (e (f ⟨v, h⟩) : ℕ) else 0
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hpq hc
    simp only [c, hp, hq, dite_true] at hc
    have := hf _ _ (e.injective (Fin.ext hc))
    rcases this with h | h
    · have h' := congrArg Subtype.val h
      simp only at h'
      subst h'
      exact G.irrefl hpq
    · exact ((Hc_adj G W _ _).1 (M.adj_sub h)).2 hpq
  · have himg : W.image c = (univ : Finset W).image (fun x => (e (f x) : ℕ)) := by
      ext n
      simp only [mem_image, mem_univ, true_and, c]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, by simp [hv]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, by simp [x.2]⟩
    have hsub : (univ : Finset W).image f ⊆
        M.edgeSet.toFinset ∪ ((univ : Finset W).filter (· ∉ M.verts)).image (fun x => s(x, x)) := by
      intro z hz
      obtain ⟨x, -, rfl⟩ := mem_image.1 hz
      by_cases hx : x ∈ M.verts
      · apply mem_union_left
        simp only [f, hx, dite_true, Set.mem_toFinset]
        exact (hM hx).exists.choose_spec
      · apply mem_union_right
        exact mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, by simp [f, hx]⟩
    have h1 : (W.image c).card ≤ ((univ : Finset W).image f).card := by
      rw [himg, show (fun x => (e (f x) : ℕ)) = (fun z => (e z : ℕ)) ∘ f from rfl,
        ← image_image]
      exact card_image_le
    have h2 := card_le_card hsub
    have h3 := card_union_le M.edgeSet.toFinset
      (((univ : Finset W).filter (· ∉ M.verts)).image (fun x => s(x, x)))
    have h4 := card_image_le (s := (univ : Finset W).filter (· ∉ M.verts)) (f := fun x => s(x, x))
    have h5 : M.edgeSet.toFinset.card = M.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    have h6 : M.verts.ncard = ((univ : Finset W).filter (· ∈ M.verts)).card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext x
      simp
    have h7 := card_filter_add_card_filter_not (s := (univ : Finset W)) (· ∈ M.verts)
    rw [card_univ, Fintype.card_coe] at h7
    have h8 := ncard_verts_eq_two_mul hM
    omega
  · intro x y hxy
    have hxy' : (e (f x) : ℕ) = e (f y) := by
      simpa only [c, x.2, y.2, dite_true, Subtype.coe_eta] using hxy
    exact hf _ _ (e.injective (Fin.ext hxy'))
  · intro x y hxy
    have hx : x ∈ M.verts := M.edge_vert hxy
    have hy : y ∈ M.verts := M.edge_vert hxy.symm
    have hfx : f x = s(x, y) := by
      show (if hx : x ∈ M.verts then s(x, (hM hx).exists.choose) else s(x, x)) = s(x, y)
      rw [dif_pos hx, (hM hx).unique (hM hx).exists.choose_spec hxy]
    have hfy : f y = s(y, x) := by
      show (if hy : y ∈ M.verts then s(y, (hM hy).exists.choose) else s(y, y)) = s(y, x)
      rw [dif_pos hy, (hM hy).unique (hM hy).exists.choose_spec hxy.symm]
    have hfxy : f x = f y := by rw [hfx, hfy, Sym2.eq_swap]
    simp only [c, x.2, y.2, dite_true, Subtype.coe_eta, hfxy]


/-- `c` is a proper colouring of `G` on `W`. -/
def Proper (G : SimpleGraph V) (W : Finset V) (c : V → ℕ) : Prop :=
  ∀ p ∈ W, ∀ q ∈ W, G.Adj p q → c p ≠ c q

/-- The colour class of `i` inside `W`. -/
def cls (W : Finset V) (c : V → ℕ) (i : ℕ) : Finset V := W.filter (fun v => c v = i)

/-- Number of singleton colour classes of `c` on `W`. -/
def singletons (W : Finset V) (c : V → ℕ) : ℕ :=
  ((W.image c).filter (fun i => (cls W c i).card = 1)).card

/-- Counting: every class has at least one vertex, non-singleton classes at least two. -/
theorem two_mul_card_image_le (W : Finset V) (c : V → ℕ) :
    2 * (W.image c).card ≤ W.card + singletons W c := by
  classical
  have hW : W.card = ∑ i ∈ W.image c, (cls W c i).card := by
    unfold cls
    exact card_eq_sum_card_image c W
  have hpos : ∀ i ∈ W.image c, 1 ≤ (cls W c i).card := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
    exact card_pos.2 ⟨v, mem_filter.2 ⟨hv, rfl⟩⟩
  have hge : ∀ i ∈ W.image c,
      (2 : ℕ) - (if (cls W c i).card = 1 then 1 else 0) ≤ (cls W c i).card := by
    intro i hi
    have := hpos i hi
    split_ifs with h <;> omega
  have hsum := sum_le_sum hge
  have hs : singletons W c = ∑ i ∈ W.image c, (if (cls W c i).card = 1 then 1 else 0) := by
    unfold singletons
    rw [card_filter]
  have hsplit : ∑ i ∈ W.image c, ((2 : ℕ) - (if (cls W c i).card = 1 then 1 else 0)) +
      ∑ i ∈ W.image c, (if (cls W c i).card = 1 then 1 else 0) = 2 * (W.image c).card := by
    rw [← sum_add_distrib]
    rw [show 2 * (W.image c).card = ∑ i ∈ W.image c, 2 by simp [mul_comm]]
    apply sum_congr rfl
    intro i _
    split_ifs <;> omega
  omega

/-- Counting, reverse direction, when every class has at most two vertices. -/
theorem card_add_singletons_le (W : Finset V) (c : V → ℕ) (h2 : ∀ i, (cls W c i).card ≤ 2) :
    W.card + singletons W c ≤ 2 * (W.image c).card := by
  classical
  have hW : W.card = ∑ i ∈ W.image c, (cls W c i).card := by
    unfold cls
    exact card_eq_sum_card_image c W
  have hle : ∀ i ∈ W.image c,
      (cls W c i).card ≤ (2 : ℕ) - (if (cls W c i).card = 1 then 1 else 0) := by
    intro i _
    have := h2 i
    split_ifs with h <;> omega
  have hsum := sum_le_sum hle
  have hs : singletons W c = ∑ i ∈ W.image c, (if (cls W c i).card = 1 then 1 else 0) := by
    unfold singletons
    rw [card_filter]
  have hsplit : ∑ i ∈ W.image c, ((2 : ℕ) - (if (cls W c i).card = 1 then 1 else 0)) +
      ∑ i ∈ W.image c, (if (cls W c i).card = 1 then 1 else 0) = 2 * (W.image c).card := by
    rw [← sum_add_distrib]
    rw [show 2 * (W.image c).card = ∑ i ∈ W.image c, 2 by simp [mul_comm]]
    apply sum_congr rfl
    intro i _
    split_ifs <;> omega
  omega

end W5Gallai

namespace W5Gallai

open SimpleGraph BergeMatching

variable {U : Type} [Fintype U] [DecidableEq U]

lemma oddCount_empty_le_one (H : SimpleGraph U) (hc : H.Connected) : oddCount H ∅ ≤ 1 := by
  unfold oddCount
  rw [SimpleGraph.Subgraph.deleteVerts_empty]
  rw [ncard_oddComponents_congr (SimpleGraph.Subgraph.topIso (G := H))]
  have : Subsingleton H.ConnectedComponent := hc.preconnected.subsingleton_connectedComponent
  exact (Set.ncard_le_one_iff (Set.toFinite _)).mpr (fun _ _ => Subsingleton.elim _ _)

/-- Deleting a barrier vertex that a matching misses: the Tutte-Berge bound drops by two. -/
lemma two_mul_card_add_le_of_mem {H : SimpleGraph U} {M : H.Subgraph} (hM : M.IsMatching)
    (S : Set U) (a : U) (ha : a ∈ S) (haM : a ∉ M.verts) :
    2 * M.edgeSet.ncard + oddCount H S + 2 ≤ Nat.card U + S.ncard := by
  classical
  let s : Set U := {x | x ≠ a}
  let H' := H.induce s
  let f : H' →g H := (SimpleGraph.Embedding.induce s).toHom
  have hfinj : Function.Injective f := Subtype.val_injective
  let M' : H'.Subgraph := M.comap f
  have hM' : M'.IsMatching := by
    intro u hu
    have hu' : f u ∈ M.verts := hu
    obtain ⟨w, hw, hwu⟩ := hM hu'
    have hwa : w ≠ a := fun h => haM (h ▸ M.edge_vert hw.symm)
    refine ⟨⟨w, hwa⟩, ⟨M.adj_sub hw, hw⟩, ?_⟩
    rintro ⟨y, hy⟩ ⟨_, hy2⟩
    exact Subtype.ext (hwu y hy2)
  have hverts : M'.verts.ncard = M.verts.ncard := by
    have : M'.verts = f ⁻¹' M.verts := rfl
    rw [this]
    apply Set.ncard_preimage_of_injective_subset_range hfinj
    intro x hx
    exact ⟨⟨x, fun h => haM (h ▸ hx)⟩, rfl⟩
  have hedges : M'.edgeSet.ncard = M.edgeSet.ncard := by
    have h1 := ncard_verts_eq_two_mul hM
    have h2 := ncard_verts_eq_two_mul hM'
    omega
  let S' : Set s := f ⁻¹' S
  have hS' : S'.ncard + 1 = S.ncard := by
    have : S' = f ⁻¹' (S \ {a}) := by
      ext x
      simp only [S', Set.mem_preimage, Set.mem_diff, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩
    rw [this, Set.ncard_preimage_of_injective_subset_range hfinj]
    · exact Set.ncard_sdiff_singleton_add_one ha
    · rintro x ⟨_, hx⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hcard : Nat.card s + 1 = Nat.card U := by
    rw [Nat.card_coe_set_eq]
    have : s = ({a}ᶜ : Set U) := by ext; simp [s]
    rw [this, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
    have : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  have hodd : oddCount H' S' = oddCount H S := by
    unfold oddCount
    apply ncard_oddComponents_congr
    refine
      { toFun := fun u => ⟨u.1.1, by
          have := u.2
          simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
            Set.mem_diff, Set.mem_univ, true_and] at this ⊢
          exact this⟩
        invFun := fun x => ⟨⟨x.1, by
          have := x.2
          simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
            Set.mem_diff, Set.mem_univ, true_and] at this
          exact fun h => this (h ▸ ha)⟩, by
          have := x.2
          simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
            Set.mem_diff, Set.mem_univ, true_and] at this ⊢
          exact this⟩
        left_inv := fun u => rfl
        right_inv := fun x => rfl
        map_rel_iff' := ?_ }
    intro u v
    simp [H', f] <;> exact Iff.rfl
  have := two_mul_card_add_le hM' S'
  rw [hedges, hodd] at this
  omega

/-- Gallai's lemma, in the form needed: a connected graph in which every vertex is missed by
a matching of the maximum size `t` has at most `2t+1` vertices. -/
theorem gallai_lemma (H : SimpleGraph U) (hc : H.Connected) (t : ℕ)
    (hmax : ∀ M : H.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ t)
    (hmiss : ∀ a, ∃ M : H.Subgraph, M.IsMatching ∧ a ∉ M.verts ∧ t ≤ M.edgeSet.ncard) :
    Nat.card U ≤ 2 * t + 1 := by
  obtain ⟨M, S, hM, hTB⟩ := exists_tutte_berge H
  have h1 := hmax M hM
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have := oddCount_empty_le_one H hc
    simp only [Set.ncard_empty, add_zero] at hTB
    omega
  · obtain ⟨Ma, hMa, haM, hta⟩ := hmiss a
    have := two_mul_card_add_le_of_mem hMa S a ha haM
    omega

end W5Gallai

namespace W5Gallai

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A colouring of `W.erase a` with classes of size at most two gives a matching of the
complement that misses `a`, with `|W.erase a| - #colours` edges. -/
theorem matching_of_color (G : SimpleGraph V) (W : Finset V) (a : V) (c : V → ℕ)
    (hc : ∀ p ∈ W.erase a, ∀ q ∈ W.erase a, G.Adj p q → c p ≠ c q)
    (h2 : ∀ i, ((W.erase a).filter (fun v => c v = i)).card ≤ 2) :
    ∃ M : (Hc G W).Subgraph, M.IsMatching ∧ (∀ ha : a ∈ W, (⟨a, ha⟩ : W) ∉ M.verts) ∧
      (W.erase a).card ≤ ((W.erase a).image c).card + M.edgeSet.ncard := by
  classical
  let R : W → W → Prop := fun x y => x ≠ y ∧ x.1 ≠ a ∧ y.1 ≠ a ∧ c x = c y
  let M : (Hc G W).Subgraph :=
    { verts := {x | ∃ y, R x y}
      Adj := R
      adj_sub := fun {x y} h => by
        refine (Hc_adj G W x y).2 ⟨h.1, fun hG => ?_⟩
        exact hc x (mem_erase.2 ⟨h.2.1, x.2⟩) y (mem_erase.2 ⟨h.2.2.1, y.2⟩) hG h.2.2.2
      edge_vert := fun {x y} h => ⟨y, h⟩
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩ }
  -- three distinct vertices of `W.erase a` cannot share a colour
  have three : ∀ x y z : W, x.1 ≠ a → y.1 ≠ a → z.1 ≠ a → x ≠ y → x ≠ z → y ≠ z →
      c x = c y → c x = c z → False := by
    intro x y z hx hy hz hxy hxz hyz hcy hcz
    have hsub : ({x.1, y.1, z.1} : Finset V) ⊆ (W.erase a).filter (fun v => c v = c x) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact mem_filter.2 ⟨mem_erase.2 ⟨hx, x.2⟩, rfl⟩
      · exact mem_filter.2 ⟨mem_erase.2 ⟨hy, y.2⟩, hcy.symm⟩
      · exact mem_filter.2 ⟨mem_erase.2 ⟨hz, z.2⟩, hcz.symm⟩
    have h3 : ({x.1, y.1, z.1} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_pair]
      · exact fun h => hyz (Subtype.ext h)
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hxy (Subtype.ext h), fun h => hxz (Subtype.ext h)⟩
    have := card_le_card hsub
    have := h2 (c x)
    omega
  have hM : M.IsMatching := by
    rintro x ⟨y, hy⟩
    refine ⟨y, hy, fun z hz => ?_⟩
    by_contra hzy
    exact three x y z hy.2.1 hy.2.2.1 hz.2.2.1 hy.1 hz.1 (Ne.symm hzy) hy.2.2.2 hz.2.2.2
  refine ⟨M, hM, fun ha h => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := h
    exact hy.2.1 rfl
  · -- counting: every class has one or two elements
    set S := W.erase a with hSdef
    let cls : ℕ → Finset V := fun i => S.filter (fun v => c v = i)
    have hS : S.card = ∑ i ∈ S.image c, (cls i).card := card_eq_sum_card_image c S
    let D := S.filter (fun v => (cls (c v)).card = 2)
    have hD : D.card = ∑ i ∈ S.image c, (if (cls i).card = 2 then (cls i).card else 0) := by
      rw [card_eq_sum_card_image c D]
      have hsub : D.image c ⊆ S.image c := image_subset_image (filter_subset _ _)
      rw [← sum_subset hsub]
      · apply sum_congr rfl
        intro i hi
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
        have hv2 : (cls (c v)).card = 2 := (mem_filter.1 hv).2
        rw [if_pos hv2]
        congr 1
        ext w
        simp only [D, cls, mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨⟨h1, by rw [h3]; exact hv2⟩, h3⟩
      · intro i hi hni
        have : ¬ (cls i).card = 2 := by
          intro h
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
          exact hni (mem_image.2 ⟨v, mem_filter.2 ⟨hv, h⟩, rfl⟩)
        rw [if_neg this]
    have hle : S.card + ∑ i ∈ S.image c, (if (cls i).card = 2 then 1 else 0) ≤
        (S.image c).card + D.card := by
      have key : ∀ i ∈ S.image c, (cls i).card + (if (cls i).card = 2 then 1 else 0) ≤
          1 + (if (cls i).card = 2 then (cls i).card else 0) := by
        intro i hi
        have h1 : 1 ≤ (cls i).card := by
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
          exact card_pos.2 ⟨v, mem_filter.2 ⟨hv, rfl⟩⟩
        have h2i : (cls i).card ≤ 2 := h2 i
        split_ifs <;> omega
      have := sum_le_sum key
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at this
      rw [hS, hD]
      omega
    have hpairs : D.card = 2 * ∑ i ∈ S.image c, (if (cls i).card = 2 then 1 else 0) := by
      rw [hD, mul_sum]
      apply sum_congr rfl
      intro i _
      split_ifs with h <;> omega
    have hverts : M.verts.ncard = D.card := by
      have : M.verts = (Subtype.val : W → V) ⁻¹' (D : Set V) := by
        ext x
        simp only [Set.mem_preimage, mem_coe, D, cls, S, mem_filter, mem_erase]
        constructor
        · rintro ⟨y, hy⟩
          refine ⟨⟨hy.2.1, x.2⟩, ?_⟩
          apply le_antisymm (h2 _)
          have hsub : ({x.1, y.1} : Finset V) ⊆ (W.erase a).filter (fun v => c v = c x) := by
            intro v hv
            simp only [mem_insert, mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact mem_filter.2 ⟨mem_erase.2 ⟨hy.2.1, x.2⟩, rfl⟩
            · exact mem_filter.2 ⟨mem_erase.2 ⟨hy.2.2.1, y.2⟩, hy.2.2.2.symm⟩
          have := card_le_card hsub
          rw [card_pair (fun h => hy.1 (Subtype.ext h))] at this
          exact this
        · rintro ⟨⟨hxa, -⟩, h2x⟩
          have : 1 < ((W.erase a).filter (fun v => c v = c x)).card := by omega
          obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 this
          have hu' := mem_filter.1 hu
          have hv' := mem_filter.1 hv
          by_cases hux : u = x.1
          · refine ⟨⟨v, (mem_erase.1 hv'.1).2⟩, fun h => huv (hux.trans (congrArg Subtype.val h)),
              hxa, (mem_erase.1 hv'.1).1, hv'.2.symm⟩
          · exact ⟨⟨u, (mem_erase.1 hu'.1).2⟩, fun h => hux (congrArg Subtype.val h).symm, hxa,
              (mem_erase.1 hu'.1).1, hu'.2.symm⟩
      rw [this, Set.ncard_preimage_of_injective_subset_range Subtype.val_injective,
        Set.ncard_coe_finset]
      intro v hv
      exact ⟨⟨v, (mem_erase.1 (mem_filter.1 hv).1).2⟩, rfl⟩
    have := BergeMatching.ncard_verts_eq_two_mul hM
    omega

/-- The complement of a join-indecomposable `W` is connected. -/
theorem Hc_connected (G : SimpleGraph V) (W : Finset V) (hW : W.Nonempty)
    (hjoin : ∀ B ⊆ W, B.Nonempty → (W \ B).Nonempty → ¬ (∀ p ∈ W \ B, ∀ q ∈ B, G.Adj p q)) :
    (Hc G W).Connected := by
  classical
  obtain ⟨w0, hw0⟩ := hW
  haveI : Nonempty W := ⟨⟨w0, hw0⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro x y
  by_contra hxy
  let B : Finset V := W.filter (fun v => ∃ h : v ∈ W, (Hc G W).Reachable x ⟨v, h⟩)
  apply hjoin B (filter_subset _ _) ⟨x.1, mem_filter.2 ⟨x.2, x.2, SimpleGraph.Reachable.refl _⟩⟩
    ⟨y.1, mem_sdiff.2 ⟨y.2, fun h => hxy (by
      obtain ⟨_, h', hr⟩ := mem_filter.1 h
      exact hr)⟩⟩
  intro p hp q hq
  by_contra hpq
  obtain ⟨hpW, hpB⟩ := mem_sdiff.1 hp
  obtain ⟨hqW, hq', hr⟩ := mem_filter.1 hq
  apply hpB
  refine mem_filter.2 ⟨hpW, hpW, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
  refine (Hc_adj G W _ _).2 ⟨fun h => ?_, fun h => hpq h.symm⟩
  have := congrArg Subtype.val h
  simp only at this
  subst this
  exact hpB hq

/-- Combining a colouring of `X` with a colouring of `W \ X` (disjoint palettes). -/
theorem combine_le (G : SimpleGraph V) (W X : Finset V) (c d : V → ℕ)
    (hc : ∀ p ∈ X, ∀ q ∈ X, G.Adj p q → c p ≠ c q)
    (hd : ∀ p ∈ W \ X, ∀ q ∈ W \ X, G.Adj p q → d p ≠ d q) :
    (G.induce (W : Set V)).chromaticNumber.toNat ≤
      (X.image c).card + ((W \ X).image d).card := by
  let e : V → ℕ := fun v => if v ∈ X then 2 * c v + 1 else 2 * d v
  have he : ∀ p ∈ W, ∀ q ∈ W, G.Adj p q → e p ≠ e q := by
    intro p hp q hq hpq
    dsimp only [e]
    by_cases hpX : p ∈ X <;> by_cases hqX : q ∈ X
    · rw [if_pos hpX, if_pos hqX]
      have := hc p hpX q hqX hpq
      omega
    · rw [if_pos hpX, if_neg hqX]
      omega
    · rw [if_neg hpX, if_pos hqX]
      omega
    · rw [if_neg hpX, if_neg hqX]
      have := hd p (Finset.mem_sdiff.2 ⟨hp, hpX⟩) q (Finset.mem_sdiff.2 ⟨hq, hqX⟩) hpq
      omega
  have hle := (OMA.R_Erdos628_erdos_628_R2.color_minimum G W).2 ⟨e, he, rfl⟩
  have hsub : W.image e ⊆ (X.image c).image (fun i => 2 * i + 1) ∪
      ((W \ X).image d).image (fun i => 2 * i) := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
    by_cases hvX : v ∈ X
    · apply Finset.mem_union_left
      show (if v ∈ X then 2 * c v + 1 else 2 * d v) ∈ _
      rw [if_pos hvX]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hvX)
    · apply Finset.mem_union_right
      show (if v ∈ X then 2 * c v + 1 else 2 * d v) ∈ _
      rw [if_neg hvX]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hv, hvX⟩))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((X.image c).image (fun i => 2 * i + 1))
    (((W \ X).image d).image (fun i => 2 * i))
  have h3 := Finset.card_image_le (s := X.image c) (f := fun i => 2 * i + 1)
  have h4 := Finset.card_image_le (s := (W \ X).image d) (f := fun i => 2 * i)
  omega

/-- Step (1) of NOTES.md: a complement matching on `W \ X` plus the classes of `c` on `X`. -/
theorem matching_add_le (G : SimpleGraph V) (W X : Finset V) (c : V → ℕ)
    (hc : ∀ p ∈ X, ∀ q ∈ X, G.Adj p q → c p ≠ c q) (M : (Hc G (W \ X)).Subgraph)
    (hM : M.IsMatching) :
    (G.induce (W : Set V)).chromaticNumber.toNat + M.edgeSet.ncard ≤
      (X.image c).card + (W \ X).card := by
  obtain ⟨d, hd, hcard, -, -⟩ := color_of_matching G (W \ X) M hM
  have := combine_le G W X c d hc hd
  omega

/-- Step (2) of NOTES.md: the classes of `c` on `X` plus a complement matching on `W \ X`.
Classes meeting `X` are the `c`-classes in `X`; exposed vertices are singleton classes. -/
theorem color_of_big_and_matching (G : SimpleGraph V) (W X : Finset V) (c : V → ℕ)
    (hc : ∀ p ∈ X, ∀ q ∈ X, G.Adj p q → c p ≠ c q) (M : (Hc G (W \ X)).Subgraph)
    (hM : M.IsMatching) :
    ∃ e : V → ℕ, (∀ p ∈ W, ∀ q ∈ W, G.Adj p q → e p ≠ e q) ∧
      (W.image e).card + M.edgeSet.ncard ≤ (X.image c).card + (W \ X).card ∧
      (∀ p ∈ X, ∀ q ∈ W, e q = e p ↔ q ∈ X ∧ c q = c p) ∧
      (∀ x : (W \ X : Finset V), x ∉ M.verts → ∀ q ∈ W, e q = e x → q = x) ∧
      (∀ x y : (W \ X : Finset V), M.Adj x y → e x = e y) := by
  obtain ⟨d, hd, hcard, hcls, hmat⟩ := color_of_matching G (W \ X) M hM
  let e : V → ℕ := fun v => if v ∈ X then 2 * c v + 1 else 2 * d v
  have heX : ∀ v ∈ X, e v = 2 * c v + 1 := fun v hv => if_pos hv
  have heN : ∀ v, v ∉ X → e v = 2 * d v := fun v hv => if_neg hv
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    by_cases hpX : p ∈ X <;> by_cases hqX : q ∈ X
    · rw [heX p hpX, heX q hqX]
      have := hc p hpX q hqX hpq
      omega
    · rw [heX p hpX, heN q hqX]
      omega
    · rw [heN p hpX, heX q hqX]
      omega
    · rw [heN p hpX, heN q hqX]
      have := hd p (Finset.mem_sdiff.2 ⟨hp, hpX⟩) q (Finset.mem_sdiff.2 ⟨hq, hqX⟩) hpq
      omega
  · have hsub : W.image e ⊆ (X.image c).image (fun i => 2 * i + 1) ∪
        ((W \ X).image d).image (fun i => 2 * i) := by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      by_cases hvX : v ∈ X
      · apply Finset.mem_union_left
        rw [heX v hvX]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hvX)
      · apply Finset.mem_union_right
        rw [heN v hvX]
        exact Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hv, hvX⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((X.image c).image (fun i => 2 * i + 1))
      (((W \ X).image d).image (fun i => 2 * i))
    have h3 := Finset.card_image_le (s := X.image c) (f := fun i => 2 * i + 1)
    have h4 := Finset.card_image_le (s := (W \ X).image d) (f := fun i => 2 * i)
    omega
  · intro p hp q hq
    rw [heX p hp]
    by_cases hqX : q ∈ X
    · rw [heX q hqX]
      constructor
      · intro h
        exact ⟨hqX, by omega⟩
      · rintro ⟨-, h⟩
        rw [h]
    · rw [heN q hqX]
      constructor
      · intro h
        omega
      · rintro ⟨h, -⟩
        exact absurd h hqX
  · intro x hx q hq hqx
    have hxX : (x : V) ∉ X := (Finset.mem_sdiff.1 x.2).2
    rw [heN x hxX] at hqx
    by_cases hqX : q ∈ X
    · rw [heX q hqX] at hqx
      omega
    · rw [heN q hqX] at hqx
      have hq' : q ∈ W \ X := Finset.mem_sdiff.2 ⟨hq, hqX⟩
      rcases hcls ⟨q, hq'⟩ x (by simpa using hqx) with h | h
      · exact congrArg Subtype.val h
      · exact absurd (M.edge_vert h.symm) hx
  · intro x y hxy
    have hxX : (x : V) ∉ X := (Finset.mem_sdiff.1 x.2).2
    have hyX : (y : V) ∉ X := (Finset.mem_sdiff.1 y.2).2
    rw [heN x hxX, heN y hyX, hmat x y hxy]

/-- Singleton classes of the step-(2) colouring are exactly the exposed vertices. -/
theorem singletons_add_two_mul (G : SimpleGraph V) (W X : Finset V) (e : V → ℕ)
    (M : (Hc G (W \ X)).Subgraph) (hM : M.IsMatching)
    (hX2 : ∀ p ∈ X, 2 ≤ (cls W e (e p)).card)
    (hexp : ∀ x : (W \ X : Finset V), x ∉ M.verts → ∀ q ∈ W, e q = e x → q = x)
    (hmat : ∀ x y : (W \ X : Finset V), M.Adj x y → e x = e y) :
    singletons W e + 2 * M.edgeSet.ncard = (W \ X).card := by
  classical
  obtain ⟨Exp, hExp⟩ : ∃ E : Finset (W \ X : Finset V),
      E = (univ : Finset (W \ X : Finset V)).filter (· ∉ M.verts) := ⟨_, rfl⟩
  have hmemE : ∀ x, x ∈ Exp ↔ x ∉ M.verts := by
    intro x
    rw [hExp, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hcls1 : ∀ x ∈ Exp, cls W e (e x) = {(x : V)} := by
    intro x hx
    have hx' : x ∉ M.verts := (hmemE x).1 hx
    ext q
    simp only [cls, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hq, hqe⟩
      exact hexp x hx' q hq hqe
    · rintro rfl
      exact ⟨(mem_sdiff.1 x.2).1, rfl⟩
  have himg : (W.image e).filter (fun i => (cls W e i).card = 1) =
      Exp.image (fun x : (W \ X : Finset V) => e x) := by
    ext i
    rw [mem_filter, mem_image, mem_image]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, h1⟩
      have hvX : v ∉ X := fun hvX => by
        have := hX2 v hvX
        omega
      have hv' : v ∈ W \ X := mem_sdiff.2 ⟨hv, hvX⟩
      refine ⟨⟨v, hv'⟩, (hmemE _).2 (fun hvM => ?_), rfl⟩
      obtain ⟨w, hw, -⟩ := hM hvM
      have hew := hmat _ _ hw
      have hne' := ((Hc_adj G _ _ _).1 (M.adj_sub hw)).1
      have hne : (w : V) ≠ v := fun h => hne' (Subtype.ext h.symm)
      have hsub : ({v, (w : V)} : Finset V) ⊆ cls W e (e v) := by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_filter.2 ⟨hv, rfl⟩
        · exact mem_filter.2 ⟨(mem_sdiff.1 w.2).1, hew.symm⟩
      have := card_le_card hsub
      rw [card_pair hne.symm] at this
      omega
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, (mem_sdiff.1 x.2).1, rfl⟩, ?_⟩
      rw [hcls1 x hx, card_singleton]
  have hinj : Set.InjOn (fun x : (W \ X : Finset V) => e x) Exp := by
    intro x hx y hy hxy
    have hx' : x ∉ M.verts := (hmemE x).1 (Finset.mem_coe.1 hx)
    exact Subtype.ext (hexp x hx' y (mem_sdiff.1 y.2).1 hxy.symm).symm
  have hs : singletons W e = ((univ : Finset (W \ X : Finset V)).filter (· ∉ M.verts)).card := by
    unfold singletons
    rw [himg, card_image_of_injOn hinj, hExp]
  have h6 : M.verts.ncard = ((univ : Finset (W \ X : Finset V)).filter (· ∈ M.verts)).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp
  have h7 := card_filter_add_card_filter_not (s := (univ : Finset (W \ X : Finset V)))
    (· ∈ M.verts)
  rw [card_univ, Fintype.card_coe] at h7
  have h8 := BergeMatching.ncard_verts_eq_two_mul hM
  omega

/-- Monotonicity of the chromatic number of induced finite sets. -/
theorem chi_mono (G : SimpleGraph V) {S T : Finset V} (h : S ⊆ T) :
    (G.induce (S : Set V)).chromaticNumber.toNat ≤
      (G.induce (T : Set V)).chromaticNumber.toNat := by
  obtain ⟨c, hc, hcard⟩ := (OMA.R_Erdos628_erdos_628_R2.color_minimum G T).1
  have h1 := (OMA.R_Erdos628_erdos_628_R2.color_minimum G S).2
    ⟨c, fun p hp q hq hpq => hc p (h hp) q (h hq) hpq, rfl⟩
  have h2 : (S.image c).card ≤ (T.image c).card :=
    Finset.card_le_card (Finset.image_subset_image h)
  omega

/-- Join lemma: completely joined sets need disjoint palettes. -/
theorem join_lb (G : SimpleGraph V) (X Y : Finset V)
    (hXY : ∀ p ∈ X, ∀ q ∈ Y, G.Adj p q) :
    (G.induce (X : Set V)).chromaticNumber.toNat + (G.induce (Y : Set V)).chromaticNumber.toNat ≤
      (G.induce ((X ∪ Y : Finset V) : Set V)).chromaticNumber.toNat := by
  obtain ⟨c, hc, hcard⟩ := (OMA.R_Erdos628_erdos_628_R2.color_minimum G (X ∪ Y)).1
  have hX := (OMA.R_Erdos628_erdos_628_R2.color_minimum G X).2
    ⟨c, fun p hp q hq hpq =>
      hc p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq) hpq, rfl⟩
  have hY := (OMA.R_Erdos628_erdos_628_R2.color_minimum G Y).2
    ⟨c, fun p hp q hq hpq =>
      hc p (Finset.mem_union_right _ hp) q (Finset.mem_union_right _ hq) hpq, rfl⟩
  have hdisj : Disjoint (X.image c) (Y.image c) := by
    rw [Finset.disjoint_left]
    intro i hiX hiY
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hiX
    obtain ⟨q, hq, hpq⟩ := Finset.mem_image.1 hiY
    exact hc p (Finset.mem_union_left _ hp) q (Finset.mem_union_right _ hq)
      (hXY p hp q hq) hpq.symm
  rw [Finset.image_union, Finset.card_union_of_disjoint hdisj] at hcard
  omega

/-- Replacement lemma: a union of classes of an optimal colouring is coloured optimally. -/
theorem replace_lb (G : SimpleGraph V) (W X : Finset V) (hXW : X ⊆ W) (c : V → ℕ)
    (hc : ∀ p ∈ W, ∀ q ∈ W, G.Adj p q → c p ≠ c q)
    (hopt : (W.image c).card = (G.induce (W : Set V)).chromaticNumber.toNat)
    (hcl : ∀ v ∈ X, ∀ u ∈ W, c u = c v → u ∈ X) :
    (X.image c).card ≤ (G.induce (X : Set V)).chromaticNumber.toNat := by
  obtain ⟨d, hd, hdcard⟩ := (OMA.R_Erdos628_erdos_628_R2.color_minimum G X).1
  let e : V → ℕ := fun v => if v ∈ X then 2 * d v + 1 else 2 * c v
  have he : ∀ p ∈ W, ∀ q ∈ W, G.Adj p q → e p ≠ e q := by
    intro p hp q hq hpq
    dsimp only [e]
    by_cases hpX : p ∈ X <;> by_cases hqX : q ∈ X
    · rw [if_pos hpX, if_pos hqX]
      have := hd p hpX q hqX hpq
      omega
    · rw [if_pos hpX, if_neg hqX]
      omega
    · rw [if_neg hpX, if_pos hqX]
      omega
    · rw [if_neg hpX, if_neg hqX]
      have := hc p hp q hq hpq
      omega
  have hle := (OMA.R_Erdos628_erdos_628_R2.color_minimum G W).2 ⟨e, he, rfl⟩
  have hsub : W.image e ⊆ (X.image d).image (fun i => 2 * i + 1) ∪
      ((W \ X).image c).image (fun i => 2 * i) := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
    by_cases hvX : v ∈ X
    · apply Finset.mem_union_left
      show (if v ∈ X then 2 * d v + 1 else 2 * c v) ∈ _
      rw [if_pos hvX]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hvX)
    · apply Finset.mem_union_right
      show (if v ∈ X then 2 * d v + 1 else 2 * c v) ∈ _
      rw [if_neg hvX]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hv, hvX⟩))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((X.image d).image (fun i => 2 * i + 1))
    (((W \ X).image c).image (fun i => 2 * i))
  have h3 := Finset.card_image_le (s := X.image d) (f := fun i => 2 * i + 1)
  have h4 := Finset.card_image_le (s := (W \ X).image c) (f := fun i => 2 * i)
  have hdisj : Disjoint (X.image c) ((W \ X).image c) := by
    rw [Finset.disjoint_left]
    intro i hiX hiY
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hiX
    obtain ⟨q, hq, hpq⟩ := Finset.mem_image.1 hiY
    obtain ⟨hqW, hqX⟩ := Finset.mem_sdiff.1 hq
    exact hqX (hcl p hp q hqW hpq)
  have h5 : (W.image c).card = (X.image c).card + ((W \ X).image c).card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.image_union,
      Finset.union_sdiff_of_subset hXW]
  omega

end W5Gallai

-- proverW6: Gallai-Edmonds-lite for the complement, in partner-function form (below).
-- The rest of this file (BergeMatching, W5Gallai, OMA.solution) is proverW5's work.
namespace W6GE

/-- Two involutions `p`, `q` of a finite type and a `q`-fixed point `a`: some set `R ∋ a` closed under
`p` and `q` has at most two fixed points of `p` and `q` together (the `⟨p,q⟩`-orbit of `a` is a path or a
cycle; `R` = the cycle of `σ = p ∘ q` through `a`). -/
theorem orbit_ends {V : Type} [Fintype V] [DecidableEq V] (p q : V → V)
    (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) (a : V) (ha : q a = a) :
    ∃ R : Finset V, a ∈ R ∧ (∀ z ∈ R, p z ∈ R) ∧ (∀ z ∈ R, q z ∈ R) ∧
      (R.filter (fun z => p z = z)).card + (R.filter (fun z => q z = z)).card ≤ 2 := by
  set σ : V → V := fun x => p (q x) with hσ
  set τ : V → V := fun x => q (p x) with hτ
  have hτσ : Function.LeftInverse τ σ := fun x => by
    show q (p (p (q x))) = x
    rw [hp, hq]
  have hστ : Function.LeftInverse σ τ := fun x => by
    show p (q (q (p x))) = x
    rw [hq, hp]
  have hσinj : Function.Injective σ := hτσ.injective
  have I1 : ∀ i y, τ^[i] (σ^[i] y) = y := fun i => hτσ.iterate i
  have I1' : ∀ i y, σ^[i] (τ^[i] y) = y := fun i => hστ.iterate i
  -- `a` is a periodic point of `σ`
  have hper : ∃ n, 0 < n ∧ σ^[n] a = a := by
    obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => σ^[k] a)
    rcases Nat.lt_or_gt_of_ne hmn with h1 | h1
    · refine ⟨n - m, by omega, ?_⟩
      have : σ^[m] (σ^[n - m] a) = σ^[m] a := by
        rw [← Function.iterate_add_apply, show m + (n - m) = n by omega]
        exact h.symm
      exact (hσinj.iterate m) this
    · refine ⟨m - n, by omega, ?_⟩
      have : σ^[n] (σ^[m - n] a) = σ^[n] a := by
        rw [← Function.iterate_add_apply, show n + (m - n) = m by omega]
        exact h
      exact (hσinj.iterate n) this
  obtain ⟨n0, hn0, hfix⟩ := hper
  set L := Function.minimalPeriod σ a with hLdef
  have hL : 0 < L := Function.IsPeriodicPt.minimalPeriod_pos hn0 hfix
  have I2 : ∀ i, q (σ^[i] a) = τ^[i] a := by
    intro i
    induction i with
    | zero => simpa using ha
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have I4 : ∀ i, τ^[i] a = σ^[L * i - i] a := by
    intro i
    have h1 : σ^[L * i] a = a := (Function.isPeriodicPt_minimalPeriod σ a).mul_const i
    have h2 : L * i = i + (L * i - i) := by
      have : i ≤ L * i := Nat.le_mul_of_pos_left i hL
      omega
    calc τ^[i] a = τ^[i] (σ^[i] (σ^[L * i - i] a)) := by
          rw [← Function.iterate_add_apply, ← h2, h1]
      _ = σ^[L * i - i] a := I1 i _
  obtain ⟨R, hRdef⟩ : ∃ R : Finset V, R = (Finset.range L).image (fun i => σ^[i] a) := ⟨_, rfl⟩
  have hmemR : ∀ n, σ^[n] a ∈ R := fun n => by
    rw [hRdef]
    exact Finset.mem_image.2 ⟨n % L, Finset.mem_range.2 (Nat.mod_lt _ hL),
      Function.iterate_mod_minimalPeriod_eq⟩
  have hR : ∀ z ∈ R, ∃ i < L, σ^[i] a = z := by
    intro z hz
    rw [hRdef] at hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨i, Finset.mem_range.1 hi, rfl⟩
  have hqR : ∀ i, q (σ^[i] a) = σ^[L * i - i] a := fun i => (I2 i).trans (I4 i)
  have hpR : ∀ i, p (σ^[i] a) = σ^[L * i - i + 1] a := by
    intro i
    rw [Function.iterate_succ_apply', ← hqR]
    show p (σ^[i] a) = p (q (q (σ^[i] a)))
    rw [hq]
  have fixq : ∀ i, q (σ^[i] a) = σ^[i] a → L ∣ 2 * i := by
    intro i h
    rw [I2] at h
    have h3 : σ^[2 * i] a = a := by
      rw [two_mul, Function.iterate_add_apply, ← h, I1']
    exact Function.IsPeriodicPt.minimalPeriod_dvd h3
  have fixp : ∀ i, p (σ^[i] a) = σ^[i] a → (1 ≤ i ∧ L ∣ 2 * i - 1) ∨ (i = 0 ∧ L = 1) := by
    intro i h
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · right
      refine ⟨rfl, ?_⟩
      have : σ a = a := by
        show p (q a) = a
        rw [ha]
        simpa using h
      exact Function.minimalPeriod_eq_one_iff_isFixedPt.2 this
    · left
      refine ⟨hi, ?_⟩
      have h1 : σ (τ^[i] a) = σ^[i] a := by
        rw [← I2]
        show p (q (q (σ^[i] a))) = σ^[i] a
        rw [hq]
        exact h
      have h2 : σ^[i] a = σ (σ^[i - 1] a) := by
        rw [← Function.iterate_succ_apply' σ]
        congr 1
        omega
      rw [h2] at h1
      have h3 : τ^[i] a = σ^[i - 1] a := hσinj h1
      have h4 : σ^[2 * i - 1] a = a := by
        rw [show 2 * i - 1 = i + (i - 1) by omega, Function.iterate_add_apply, ← h3, I1']
      exact Function.IsPeriodicPt.minimalPeriod_dvd h4
  obtain ⟨Iq, hIq⟩ : ∃ I : Finset ℕ, I = (Finset.range L).filter (fun i => L ∣ 2 * i) := ⟨_, rfl⟩
  obtain ⟨Ip, hIp⟩ : ∃ I : Finset ℕ, I = (Finset.range L).filter
      (fun i => (1 ≤ i ∧ L ∣ 2 * i - 1) ∨ (i = 0 ∧ L = 1)) := ⟨_, rfl⟩
  have hFq : R.filter (fun z => q z = z) ⊆ Iq.image (fun i => σ^[i] a) := by
    intro z hz
    obtain ⟨hzR, hzq⟩ := Finset.mem_filter.1 hz
    obtain ⟨i, hi, rfl⟩ := hR z hzR
    rw [hIq]
    exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, fixq i hzq⟩, rfl⟩
  have hFp : R.filter (fun z => p z = z) ⊆ Ip.image (fun i => σ^[i] a) := by
    intro z hz
    obtain ⟨hzR, hzp⟩ := Finset.mem_filter.1 hz
    obtain ⟨i, hi, rfl⟩ := hR z hzR
    rw [hIp]
    exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, fixp i hzp⟩, rfl⟩
  have dvd_lt : ∀ m, L ∣ m → m < 2 * L → m = 0 ∨ m = L := by
    rintro m ⟨c, hc⟩ hm
    rcases c with _ | _ | c
    · left; simpa using hc
    · right; simpa using hc
    · exfalso
      rw [hc] at hm
      nlinarith
  have hcount : Iq.card + Ip.card ≤ 2 := by
    rcases Nat.lt_or_ge L 2 with hL2 | hL2
    · have hL1 : L = 1 := by omega
      have h1 : Iq.card ≤ 1 := by
        rw [hIq]
        exact (Finset.card_filter_le _ _).trans (by simp [hL1])
      have h2 : Ip.card ≤ 1 := by
        rw [hIp]
        exact (Finset.card_filter_le _ _).trans (by simp [hL1])
      omega
    · have hsub : Iq ∪ Ip ⊆ {0, (L + 1) / 2} := by
        intro i hi
        rcases Finset.mem_union.1 hi with hi | hi
        · rw [hIq] at hi
          obtain ⟨hir, hd⟩ := Finset.mem_filter.1 hi
          have hir := Finset.mem_range.1 hir
          rcases dvd_lt _ hd (by omega) with h | h
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
        · rw [hIp] at hi
          obtain ⟨hir, hd⟩ := Finset.mem_filter.1 hi
          have hir := Finset.mem_range.1 hir
          rcases hd with ⟨h1, hd⟩ | ⟨_, h⟩
          · rcases dvd_lt _ hd (by omega) with h | h
            · omega
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              omega
          · omega
      have hdisj : Disjoint Iq Ip := by
        rw [Finset.disjoint_left]
        intro i hiq hip
        rw [hIq] at hiq
        rw [hIp] at hip
        obtain ⟨hir, hd⟩ := Finset.mem_filter.1 hiq
        obtain ⟨-, hd'⟩ := Finset.mem_filter.1 hip
        have hir := Finset.mem_range.1 hir
        rcases hd' with ⟨h1, hd'⟩ | ⟨_, h⟩
        · rcases dvd_lt _ hd (by omega) with h | h <;>
            rcases dvd_lt _ hd' (by omega) with h' | h' <;> omega
        · omega
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · simpa using hmemR 0
  · intro z hz
    obtain ⟨i, -, rfl⟩ := hR z hz
    rw [hpR]
    exact hmemR _
  · intro z hz
    obtain ⟨i, -, rfl⟩ := hR z hz
    rw [hqR]
    exact hmemR _
  · have h1 := (Finset.card_le_card hFp).trans Finset.card_image_le
    have h2 := (Finset.card_le_card hFq).trans Finset.card_image_le
    omega


variable {V : Type} [Fintype V] [DecidableEq V]

/-- Complement adjacency. -/
def CA (G : SimpleGraph V) (x y : V) : Prop := x ≠ y ∧ ¬ G.Adj x y

lemma CA.symm {G : SimpleGraph V} {x y : V} (h : CA G x y) : CA G y x :=
  ⟨h.1.symm, fun h' => h.2 h'.symm⟩

/-- A matching of the complement of `G` on `S`, as an involutive partner function. -/
def PM (G : SimpleGraph V) (S : Finset V) (p : V → V) : Prop :=
  (∀ x, p (p x) = x) ∧ (∀ x, x ∉ S → p x = x) ∧ (∀ x, p x ≠ x → ¬ G.Adj x (p x))

/-- The exposed vertices of `p` in `S`. -/
def ex (S : Finset V) (p : V → V) : Finset V := S.filter (fun x => p x = x)

/-- A maximum matching: fewest exposed vertices. -/
def IsMax (G : SimpleGraph V) (S : Finset V) (p : V → V) : Prop :=
  PM G S p ∧ ∀ q, PM G S q → (ex S p).card ≤ (ex S q).card

/-- `v` is exposed by some maximum matching (the Gallai-Edmonds set `D`). -/
def InD (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  v ∈ S ∧ ∃ p, IsMax G S p ∧ p v = v

lemma mem_ex {S : Finset V} {p : V → V} {x : V} : x ∈ ex S p ↔ x ∈ S ∧ p x = x := by
  simp [ex]

lemma PM.mem {G : SimpleGraph V} {S : Finset V} {p : V → V} (h : PM G S p) {x : V} (hx : x ∈ S) :
    p x ∈ S := by
  by_contra hn
  have h1 := h.2.1 _ hn
  rw [h.1 x] at h1
  rw [← h1] at hn
  exact hn hx

lemma PM.ca {G : SimpleGraph V} {S : Finset V} {p : V → V} (h : PM G S p) {x : V} (hx : p x ≠ x) :
    CA G x (p x) := ⟨fun e => hx e.symm, h.2.2 x hx⟩

lemma pm_id (G : SimpleGraph V) (S : Finset V) : PM G S id :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ h => absurd rfl h⟩

lemma exists_max (G : SimpleGraph V) (S : Finset V) : ∃ p, IsMax G S p := by
  classical
  have hex : ∃ n, ∃ p, PM G S p ∧ (ex S p).card = n := ⟨_, id, pm_id G S, rfl⟩
  obtain ⟨p, hp, hn⟩ := Nat.find_spec hex
  exact ⟨p, hp, fun q hq => hn ▸ Nat.find_min' hex ⟨q, hq, rfl⟩⟩

lemma IsMax.card_eq {G : SimpleGraph V} {S : Finset V} {p q : V → V} (hp : IsMax G S p)
    (hq : IsMax G S q) : (ex S p).card = (ex S q).card :=
  le_antisymm (hp.2 q hq.1) (hq.2 p hp.1)

lemma isMax_of_le {G : SimpleGraph V} {S : Finset V} {p q : V → V} (hp : IsMax G S p)
    (hq : PM G S q) (hle : (ex S q).card ≤ (ex S p).card) : IsMax G S q :=
  ⟨hq, fun r hr => hle.trans (hp.2 r hr)⟩

lemma even_card_invol (p : V → V) (hp : ∀ x, p (p x) = x) :
    ∀ N : Finset V, (∀ x ∈ N, p x ∈ N ∧ p x ≠ x) → Even N.card := by
  intro N
  induction N using Finset.strongInduction with
  | H N ih =>
    intro hN
    rcases N.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hpx := hN x hx
      have hpxN : p x ∈ N.erase x := Finset.mem_erase.2 ⟨hpx.2, hpx.1⟩
      have h2 : 2 ≤ N.card := by
        have hs : ({x, p x} : Finset V) ⊆ N := by
          intro y hy
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact hx
          · rw [Finset.mem_singleton.1 hy]; exact hpx.1
        have := Finset.card_le_card hs
        rwa [Finset.card_pair hpx.2.symm] at this
      have hcard : ((N.erase x).erase (p x)).card + 2 = N.card := by
        rw [Finset.card_erase_of_mem hpxN, Finset.card_erase_of_mem hx]
        omega
      have hsub : (N.erase x).erase (p x) ⊂ N :=
        (Finset.erase_ssubset hpxN).trans (Finset.erase_ssubset hx)
      have := ih _ hsub (fun y hy => by
        obtain ⟨hy1, hy2⟩ := Finset.mem_erase.1 hy
        obtain ⟨hy3, hyN⟩ := Finset.mem_erase.1 hy2
        obtain ⟨h1, h2⟩ := hN y hyN
        refine ⟨Finset.mem_erase.2 ⟨fun e => hy3 ?_, Finset.mem_erase.2 ⟨fun e => hy1 ?_, h1⟩⟩, h2⟩
        · rw [← hp y, e, hp x]
        · rw [← hp y, e])
      rw [← hcard]
      exact this.add even_two

lemma PM.card_ex_mod {G : SimpleGraph V} {S : Finset V} {p : V → V} (h : PM G S p) :
    (ex S p).card % 2 = S.card % 2 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun x => p x = x)
  have h2 := even_card_invol p h.1 (S.filter (fun x => ¬ p x = x)) (fun x hx => by
    obtain ⟨hxS, hx⟩ := Finset.mem_filter.1 hx
    refine ⟨Finset.mem_filter.2 ⟨h.mem hxS, fun e => hx ?_⟩, hx⟩
    rw [h.1 x] at e
    exact e.symm)
  obtain ⟨k, hk⟩ := h2
  change (ex S p).card + _ = _ at h1
  omega

/-- Adding a complement edge between two exposed vertices. -/
lemma add_edge {G : SimpleGraph V} {S : Finset V} {p : V → V} (h : PM G S p) {x y : V}
    (hx : x ∈ ex S p) (hy : y ∈ ex S p) (hxy : CA G x y) :
    ∃ p', PM G S p' ∧ (ex S p').card + 2 = (ex S p).card ∧ ∀ z, z ≠ x → z ≠ y → p' z = p z := by
  obtain ⟨hxS, hpx⟩ := mem_ex.1 hx
  obtain ⟨hyS, hpy⟩ := mem_ex.1 hy
  have hne := hxy.1
  let p' : V → V := fun z => if z = x then y else if z = y then x else p z
  have hpz : ∀ z, z ≠ x → z ≠ y → p z ≠ x ∧ p z ≠ y := by
    intro z hzx hzy
    refine ⟨fun e => hzx ?_, fun e => hzy ?_⟩
    · rw [← h.1 z, e, hpx]
    · rw [← h.1 z, e, hpy]
  refine ⟨p', ⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩, ?_, fun z hzx hzy => ?_⟩
  · by_cases hzx : z = x
    · simp [p', hzx, hne.symm]
    · by_cases hzy : z = y
      · simp [p', hzy, hne]
      · obtain ⟨h1, h2⟩ := hpz z hzx hzy
        simp [p', hzx, hzy, h1, h2, h.1 z]
  · have hzx : z ≠ x := fun e => hz (e ▸ hxS)
    have hzy : z ≠ y := fun e => hz (e ▸ hyS)
    simp [p', hzx, hzy, h.2.1 z hz]
  · by_cases hzx : z = x
    · subst hzx; simpa [p'] using hxy.2
    · by_cases hzy : z = y
      · subst hzy; simpa [p', hne.symm] using hxy.symm.2
      · simp only [p', hzx, hzy, if_false] at hz ⊢
        exact h.2.2 z hz
  · have hset : ex S p' = ((ex S p).erase x).erase y := by
      ext z
      simp only [mem_ex, Finset.mem_erase, p']
      by_cases hzx : z = x
      · subst hzx; simp [hne, hne.symm]
      · by_cases hzy : z = y
        · subst hzy; simp [hne, hne.symm]
        · simp [hzx, hzy]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, hy⟩),
      Finset.card_erase_of_mem hx]
    have : 2 ≤ (ex S p).card := by
      have hs : ({x, y} : Finset V) ⊆ ex S p := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hx
        · rw [Finset.mem_singleton.1 hz]; exact hy
      have := Finset.card_le_card hs
      rwa [Finset.card_pair hne] at this
    omega
  · simp [p', hzx, hzy]

/-- Two exposed vertices of a maximum matching are `G`-adjacent. -/
lemma IsMax.adj {G : SimpleGraph V} {S : Finset V} {p : V → V} (h : IsMax G S p) {x y : V}
    (hx : x ∈ ex S p) (hy : y ∈ ex S p) (hxy : x ≠ y) : G.Adj x y := by
  by_contra hn
  obtain ⟨p', hp', hc, -⟩ := add_edge h.1 hx hy ⟨hxy, hn⟩
  have := h.2 p' hp'
  omega

/-- Swapping on a set closed under both partner functions. -/
lemma piece {G : SimpleGraph V} {S : Finset V} {p q : V → V} (hp : PM G S p) (hq : PM G S q)
    (R : Finset V) (hRp : ∀ z ∈ R, p z ∈ R) (hRq : ∀ z ∈ R, q z ∈ R) :
    PM G S (fun z => if z ∈ R then p z else q z) := by
  refine ⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · by_cases hz : z ∈ R
    · simp [hz, hRp z hz, hp.1 z]
    · have : q z ∉ R := fun h => hz (by rw [← hq.1 z]; exact hRq _ h)
      simp [hz, this, hq.1 z]
  · by_cases hzR : z ∈ R
    · simp [hzR, hp.2.1 z hz]
    · simp [hzR, hq.2.1 z hz]
  · by_cases hzR : z ∈ R
    · simp only [hzR, if_true] at hz ⊢
      exact hp.2.2 z hz
    · simp only [hzR, if_false] at hz ⊢
      exact hq.2.2 z hz

lemma piece_card {S : Finset V} (p q : V → V) (R : Finset V) :
    (ex S (fun z => if z ∈ R then p z else q z)).card +
      (ex S (fun z => if z ∈ R then q z else p z)).card = (ex S p).card + (ex S q).card := by
  have split : ∀ f : V → V, (ex S f).card =
      ((ex S f).filter (· ∈ R)).card + ((ex S f).filter (fun z => ¬ z ∈ R)).card :=
    fun f => (Finset.card_filter_add_card_filter_not _).symm
  rw [split (fun z => if z ∈ R then p z else q z), split (fun z => if z ∈ R then q z else p z),
    split p, split q]
  have e1 : (ex S (fun z => if z ∈ R then p z else q z)).filter (· ∈ R) = (ex S p).filter (· ∈ R) := by
    ext z; simp only [ex, Finset.mem_filter]; constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> simp_all
  have e2 : (ex S (fun z => if z ∈ R then p z else q z)).filter (fun z => ¬ z ∈ R) =
      (ex S q).filter (fun z => ¬ z ∈ R) := by
    ext z; simp only [ex, Finset.mem_filter]; constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> simp_all
  have e3 : (ex S (fun z => if z ∈ R then q z else p z)).filter (· ∈ R) = (ex S q).filter (· ∈ R) := by
    ext z; simp only [ex, Finset.mem_filter]; constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> simp_all
  have e4 : (ex S (fun z => if z ∈ R then q z else p z)).filter (fun z => ¬ z ∈ R) =
      (ex S p).filter (fun z => ¬ z ∈ R) := by
    ext z; simp only [ex, Finset.mem_filter]; constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> simp_all
  rw [e1, e2, e3, e4]
  omega

lemma pm_erase_iff {G : SimpleGraph V} {S : Finset V} {p : V → V} {a : V} :
    PM G (S.erase a) p ↔ PM G S p ∧ p a = a := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun x hx => h2 x (fun h => hx (Finset.mem_of_mem_erase h)), h3⟩, h2 a (by simp)⟩
  · rintro ⟨⟨h1, h2, h3⟩, ha⟩
    refine ⟨h1, fun x hx => ?_, h3⟩
    by_cases hxa : x = a
    · rw [hxa, ha]
    · exact h2 x (fun h => hx (Finset.mem_erase.2 ⟨hxa, h⟩))

lemma ex_erase {S : Finset V} {p : V → V} {a : V} (ha : a ∈ S) (hpa : p a = a) :
    (ex (S.erase a) p).card + 1 = (ex S p).card := by
  have : ex (S.erase a) p = (ex S p).erase a := by
    ext z; simp [ex, Finset.mem_erase, and_assoc]
  rw [this, Finset.card_erase_of_mem (mem_ex.2 ⟨ha, hpa⟩)]
  have := Finset.card_pos.2 ⟨a, mem_ex.2 ⟨ha, hpa⟩⟩
  omega

/-- Unmatch `a` and its partner. -/
lemma unmatch {G : SimpleGraph V} {S : Finset V} {p : V → V} (h : PM G S p) {a : V} (ha : a ∈ S)
    (hpa : p a ≠ a) :
    ∃ p', PM G S p' ∧ p' a = a ∧ (ex S p').card = (ex S p).card + 2 := by
  let p' : V → V := fun z => if z = a ∨ z = p a then z else p z
  have hpaS := h.mem ha
  refine ⟨p', ⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩, by simp [p'], ?_⟩
  · by_cases hz : z = a ∨ z = p a
    · simp [p', hz]
    · push_neg at hz
      have h1 : p z ≠ a := fun e => hz.2 (by rw [← e, h.1 z])
      have h2 : p z ≠ p a := fun e => hz.1 (by rw [← h.1 z, e, h.1 a])
      simp [p', hz.1, hz.2, h1, h2, h.1 z]
  · have h1 : z ≠ a := fun e => hz (e ▸ ha)
    have h2 : z ≠ p a := fun e => hz (e ▸ hpaS)
    simp [p', h1, h2, h.2.1 z hz]
  · by_cases hz' : z = a ∨ z = p a
    · simp [p', hz'] at hz
    · simp only [p', hz', if_false] at hz ⊢
      exact h.2.2 z hz
  · have hset : ex S p' = insert a (insert (p a) (ex S p)) := by
      ext z
      simp only [mem_ex, Finset.mem_insert, p']
      by_cases hza : z = a
      · subst hza; simp [ha]
      · by_cases hzb : z = p a
        · subst hzb; simp [hpaS]
        · simp [hza, hzb]
    have hn1 : p a ∉ ex S p := fun hm => by
      have := (mem_ex.1 hm).2
      rw [h.1 a] at this
      exact hpa this.symm
    have hn2 : a ∉ insert (p a) (ex S p) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => hpa e.symm, fun hm => hpa (mem_ex.1 hm).2⟩
    rw [hset, Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn1]

/-- Stability, counting part: deleting a vertex not in `D` raises the deficiency by one. -/
lemma stab_card {G : SimpleGraph V} {S : Finset V} {a : V} (ha : a ∈ S) (haD : ¬ InD G S a)
    {p q : V → V} (hp : IsMax G S p) (hq : IsMax G (S.erase a) q) :
    (ex (S.erase a) q).card = (ex S p).card + 1 := by
  have hpa : p a ≠ a := fun e => haD ⟨ha, p, hp, e⟩
  obtain ⟨p', hp', hp'a, hc⟩ := unmatch hp.1 ha hpa
  have h1 := hq.2 p' (pm_erase_iff.2 ⟨hp', hp'a⟩)
  have h2 := ex_erase ha hp'a
  obtain ⟨hqS, hqa⟩ := pm_erase_iff.1 hq.1
  have h3 := ex_erase ha hqa
  have h4 : (ex S p).card < (ex S q).card := by
    by_contra hle
    exact haD ⟨ha, q, isMax_of_le hp hqS (not_lt.1 hle), hqa⟩
  have h5 := hp.1.card_ex_mod
  have h6 := hqS.card_ex_mod
  omega

/-- Stability (Gallai-Edmonds): deleting `a ∉ D`, complement-adjacent to `D`, does not enlarge `D`. -/
lemma stab_mem {G : SimpleGraph V} {S : Finset V} {a u v : V} (ha : a ∈ S) (haD : ¬ InD G S a)
    (hu : InD G S u) (hau : CA G a u) (hv : InD G (S.erase a) v) : InD G S v := by
  obtain ⟨huS, M, hM, hMu⟩ := hu
  obtain ⟨hvS', N, hN, hNv⟩ := hv
  have hvS := Finset.mem_of_mem_erase hvS'
  have hva : v ≠ a := Finset.ne_of_mem_erase hvS'
  obtain ⟨hNS, hNa⟩ := pm_erase_iff.1 hN.1
  obtain ⟨R0, haR0, hR0M, hR0N, hcnt0⟩ := orbit_ends M N hM.1.1 hNS.1 a hNa
  let R := R0.filter (· ∈ S)
  have haR : a ∈ R := Finset.mem_filter.2 ⟨haR0, ha⟩
  have hRM : ∀ z ∈ R, M z ∈ R := fun z hz => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨hR0M z h1, hM.1.mem h2⟩
  have hRN : ∀ z ∈ R, N z ∈ R := fun z hz => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨hR0N z h1, hNS.mem h2⟩
  have hcnt : (R.filter (fun z => M z = z)).card + (R.filter (fun z => N z = z)).card ≤ 2 := by
    have e1 : R.filter (fun z => M z = z) ⊆ R0.filter (fun z => M z = z) := by
      intro z hz
      simp only [R, Finset.mem_filter] at hz ⊢
      exact ⟨hz.1.1, hz.2⟩
    have e2 : R.filter (fun z => N z = z) ⊆ R0.filter (fun z => N z = z) := by
      intro z hz
      simp only [R, Finset.mem_filter] at hz ⊢
      exact ⟨hz.1.1, hz.2⟩
    have := Finset.card_le_card e1
    have := Finset.card_le_card e2
    omega
  have hL1pm := piece hNS hM.1 R hRN hRM
  have hL2pm := piece hM.1 hNS R hRM hRN
  have hsum := piece_card (S := S) N M R
  have hNc := ex_erase ha hNa
  have hst := stab_card ha haD hM hN
  have hL1a : (fun z => if z ∈ R then N z else M z) a = a := by simp [haR, hNa]
  have hL1big : (ex S M).card + 2 ≤ (ex S (fun z => if z ∈ R then N z else M z)).card := by
    have h1 : (ex S M).card < (ex S (fun z => if z ∈ R then N z else M z)).card := by
      by_contra hle
      exact haD ⟨ha, _, isMax_of_le hM hL1pm (not_lt.1 hle), hL1a⟩
    have := hM.1.card_ex_mod
    have := hL1pm.card_ex_mod
    omega
  have hL2le := hM.2 _ hL2pm
  by_cases hvR : v ∈ R
  · have hN2 : 2 ≤ (R.filter (fun z => N z = z)).card := by
      have hs : ({a, v} : Finset V) ⊆ R.filter (fun z => N z = z) := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact Finset.mem_filter.2 ⟨haR, hNa⟩
        · rw [Finset.mem_singleton.1 hz]; exact Finset.mem_filter.2 ⟨hvR, hNv⟩
      have := Finset.card_le_card hs
      rwa [Finset.card_pair hva.symm] at this
    have huR : u ∉ R := fun huR => by
      have : 0 < (R.filter (fun z => M z = z)).card :=
        Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨huR, hMu⟩⟩
      omega
    have hL1u : u ∈ ex S (fun z => if z ∈ R then N z else M z) :=
      mem_ex.2 ⟨huS, by simp [huR, hMu]⟩
    have hL1a' : a ∈ ex S (fun z => if z ∈ R then N z else M z) := mem_ex.2 ⟨ha, hL1a⟩
    obtain ⟨L3, hL3, hc3, hL3eq⟩ := add_edge hL1pm hL1a' hL1u hau
    have huv : v ≠ u := fun e => huR (e ▸ hvR)
    refine ⟨hvS, L3, isMax_of_le hM hL3 (by omega), ?_⟩
    rw [hL3eq v hva huv]
    simp [hvR, hNv]
  · exact ⟨hvS, _, isMax_of_le hM hL2pm (by omega), by simp [hvR, hNv]⟩

/-- The complement of `G` restricted to `S`, as a graph on `V`. -/
def HS (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ¬ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, fun h' => h.2.2.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- Gallai's lemma in partner form: a complement-connected `Q` all of whose vertices are in `D`
has deficiency at most one. -/
lemma gallai_pm {G : SimpleGraph V} {S Q : Finset V}
    (hcl : ∀ x ∈ Q, ∀ y ∈ S, CA G x y → y ∈ Q)
    (hconn : ∀ x ∈ Q, ∀ y ∈ Q, (HS G S).Reachable x y)
    (hD : ∀ v ∈ Q, InD G Q v) {p : V → V} (hp : IsMax G Q p) : (ex Q p).card ≤ 1 := by
  classical
  by_contra hlt
  push_neg at hlt
  have hex : ∃ n, ∃ M u w, IsMax G Q M ∧ u ∈ ex Q M ∧ w ∈ ex Q M ∧ u ≠ w ∧
      (HS G S).dist u w = n := by
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.1 hlt
    exact ⟨_, p, u, w, hp, hu, hw, huw, rfl⟩
  obtain ⟨M, u, w, hM, hu, hw, huw, hdist⟩ := Nat.find_spec hex
  have hmin : ∀ M' u' w', IsMax G Q M' → u' ∈ ex Q M' → w' ∈ ex Q M' → u' ≠ w' →
      Nat.find hex ≤ (HS G S).dist u' w' := fun M' u' w' h1 h2 h3 h4 =>
    Nat.find_min' hex ⟨M', u', w', h1, h2, h3, h4, rfl⟩
  have huQ := (mem_ex.1 hu).1
  have hwQ := (mem_ex.1 hw).1
  obtain ⟨wk, hwk⟩ := (hconn u huQ w hwQ).exists_walk_length_eq_dist
  cases wk with
  | nil => exact huw rfl
  | cons hadj wk' =>
    rename_i x1
    have hd1 : (HS G S).dist u x1 ≤ 1 := (SimpleGraph.dist_eq_one_iff_adj.2 hadj).le
    obtain ⟨huS, hx1S, hux1, hnadj⟩ := hadj
    have hx1Q : x1 ∈ Q := hcl u huQ x1 hx1S ⟨hux1, hnadj⟩
    have hd2 : (HS G S).dist x1 w ≤ wk'.length := SimpleGraph.dist_le wk'
    have hwk2 : wk'.length + 1 = (HS G S).dist u w := hwk
    have hr2 : 2 ≤ Nat.find hex := by
      by_contra hlt2
      have h0 : wk'.length = 0 := by omega
      have hx1w := SimpleGraph.Walk.eq_of_length_eq_zero h0
      subst hx1w
      exact hnadj (hM.adj hu hw huw)
    obtain ⟨-, N, hN, hNx1⟩ := hD x1 hx1Q
    obtain ⟨R0, hx1R0, hR0M, hR0N, hcnt0⟩ := orbit_ends M N hM.1.1 hN.1.1 x1 hNx1
    let R := R0.filter (· ∈ Q)
    have hx1R : x1 ∈ R := Finset.mem_filter.2 ⟨hx1R0, hx1Q⟩
    have hRM : ∀ z ∈ R, M z ∈ R := fun z hz => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hR0M z h1, hM.1.mem h2⟩
    have hRN : ∀ z ∈ R, N z ∈ R := fun z hz => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hR0N z h1, hN.1.mem h2⟩
    have hcnt : (R.filter (fun z => M z = z)).card + (R.filter (fun z => N z = z)).card ≤ 2 := by
      have e1 : R.filter (fun z => M z = z) ⊆ R0.filter (fun z => M z = z) := by
        intro z hz
        simp only [R, Finset.mem_filter] at hz ⊢
        exact ⟨hz.1.1, hz.2⟩
      have e2 : R.filter (fun z => N z = z) ⊆ R0.filter (fun z => N z = z) := by
        intro z hz
        simp only [R, Finset.mem_filter] at hz ⊢
        exact ⟨hz.1.1, hz.2⟩
      have := Finset.card_le_card e1
      have := Finset.card_le_card e2
      omega
    have hN1 : 0 < (R.filter (fun z => N z = z)).card :=
      Finset.card_pos.2 ⟨x1, Finset.mem_filter.2 ⟨hx1R, hNx1⟩⟩
    have hL1pm := piece hN.1 hM.1 R hRN hRM
    have hL2pm := piece hM.1 hN.1 R hRM hRN
    have hsum := piece_card (S := Q) N M R
    have hNM := hN.card_eq hM
    have hL2le := hM.2 _ hL2pm
    have hL1 : IsMax G Q (fun z => if z ∈ R then N z else M z) :=
      isMax_of_le hM hL1pm (by omega)
    have hx1e : x1 ∈ ex Q (fun z => if z ∈ R then N z else M z) :=
      mem_ex.2 ⟨hx1Q, by simp [hx1R, hNx1]⟩
    by_cases huR : u ∈ R
    · have hwR : w ∉ R := fun hwR => by
        have hs : ({u, w} : Finset V) ⊆ R.filter (fun z => M z = z) := by
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · exact Finset.mem_filter.2 ⟨huR, (mem_ex.1 hu).2⟩
          · rw [Finset.mem_singleton.1 hz]; exact Finset.mem_filter.2 ⟨hwR, (mem_ex.1 hw).2⟩
        have := Finset.card_le_card hs
        rw [Finset.card_pair huw] at this
        omega
      have hwe : w ∈ ex Q (fun z => if z ∈ R then N z else M z) :=
        mem_ex.2 ⟨hwQ, by simp [hwR, (mem_ex.1 hw).2]⟩
      have hx1w : x1 ≠ w := by
        rintro rfl
        omega
      have := hmin _ x1 w hL1 hx1e hwe hx1w
      omega
    · have hue : u ∈ ex Q (fun z => if z ∈ R then N z else M z) :=
        mem_ex.2 ⟨huQ, by simp [huR, (mem_ex.1 hu).2]⟩
      have := hmin _ u x1 hL1 hue hx1e hux1
      omega

/-- Restricting a matching to a complement-closed part `Q` and to the rest. -/
lemma split_pm {G : SimpleGraph V} {S Q : Finset V} (hQS : Q ⊆ S)
    (hcl : ∀ x ∈ Q, ∀ y ∈ S, CA G x y → y ∈ Q) {p : V → V} (hp : PM G S p) :
    PM G Q (fun z => if z ∈ Q then p z else z) ∧ PM G (S \ Q) (fun z => if z ∈ Q then z else p z) ∧
      (ex S p).card = (ex Q (fun z => if z ∈ Q then p z else z)).card +
        (ex (S \ Q) (fun z => if z ∈ Q then z else p z)).card := by
  have hQ : ∀ z ∈ Q, p z ∈ Q := by
    intro z hz
    by_cases hpz : p z = z
    · rw [hpz]; exact hz
    · have hzS : z ∈ S := by
        by_contra hzS
        exact hpz (hp.2.1 z hzS)
      exact hcl z hz _ (hp.mem hzS) (hp.ca hpz)
  have hnQ : ∀ z, z ∉ Q → p z ∉ Q := fun z hz h => hz (by rw [← hp.1 z]; exact hQ _ h)
  refine ⟨⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩, ⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩, ?_⟩
  · by_cases hz : z ∈ Q
    · simp [hz, hQ z hz, hp.1 z]
    · simp [hz]
  · simp [hz]
  · by_cases hzQ : z ∈ Q
    · simp only [hzQ, if_true] at hz ⊢; exact hp.2.2 z hz
    · simp [hzQ] at hz
  · by_cases hz : z ∈ Q
    · simp [hz]
    · simp [hz, hnQ z hz, hp.1 z]
  · by_cases hzQ : z ∈ Q
    · simp [hzQ]
    · have : z ∉ S := fun h => hz (Finset.mem_sdiff.2 ⟨h, hzQ⟩)
      simp [hzQ, hp.2.1 z this]
  · by_cases hzQ : z ∈ Q
    · simp [hzQ] at hz
    · simp only [hzQ, if_false] at hz ⊢; exact hp.2.2 z hz
  · rw [← Finset.card_filter_add_card_filter_not (s := ex S p) (· ∈ Q)]
    congr 1
    · congr 1
      ext z
      simp only [ex, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h3, by simp [h3, h2]⟩
      · rintro ⟨h3, h2⟩
        have h1 : z ∈ S := hQS h3
        exact ⟨⟨h1, by simpa [h3] using h2⟩, h3⟩
    · congr 1
      ext z
      simp only [ex, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h3⟩, by simp [h3, h2]⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩
        exact ⟨⟨h1, by simpa [h3] using h2⟩, h3⟩

/-- Combining matchings of `Q` and of `S \ Q`. -/
lemma comb_pm {G : SimpleGraph V} {S Q : Finset V} (hQS : Q ⊆ S) {f g : V → V}
    (hf : PM G Q f) (hg : PM G (S \ Q) g) :
    PM G S (fun z => if z ∈ Q then f z else g z) ∧
      (ex S (fun z => if z ∈ Q then f z else g z)).card = (ex Q f).card + (ex (S \ Q) g).card := by
  have hgQ : ∀ z, z ∉ Q → g z ∉ Q := by
    intro z hz h
    by_cases hzS : z ∈ S
    · have := hg.mem (Finset.mem_sdiff.2 ⟨hzS, hz⟩)
      exact (Finset.mem_sdiff.1 this).2 h
    · have : g z = z := hg.2.1 z (fun h' => hzS (Finset.mem_sdiff.1 h').1)
      rw [this] at h
      exact hz h
  refine ⟨⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩, ?_⟩
  · by_cases hz : z ∈ Q
    · simp [hz, hf.mem hz, hf.1 z]
    · simp [hz, hgQ z hz, hg.1 z]
  · have hzQ : z ∉ Q := fun h => hz (hQS h)
    simp [hzQ, hg.2.1 z (fun h => hz (Finset.mem_sdiff.1 h).1)]
  · by_cases hzQ : z ∈ Q
    · simp only [hzQ, if_true] at hz ⊢; exact hf.2.2 z hz
    · simp only [hzQ, if_false] at hz ⊢; exact hg.2.2 z hz
  · rw [← Finset.card_filter_add_card_filter_not (s := ex S (fun z => if z ∈ Q then f z else g z))
      (· ∈ Q)]
    congr 1
    · congr 1
      ext z
      simp only [ex, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h3, by simpa [h3] using h2⟩
      · rintro ⟨h3, h2⟩
        exact ⟨⟨hQS h3, by simp [h3, h2]⟩, h3⟩
    · congr 1
      ext z
      simp only [ex, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h3⟩, by simpa [h3] using h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩
        exact ⟨⟨h1, by simp [h3, h2]⟩, h3⟩

/-- The `D`-closure lemma used when no non-`D` vertex is complement-adjacent to `D`. -/
lemma reach_D {G : SimpleGraph V} {S : Finset V}
    (h2 : ∀ a ∈ S, ¬ InD G S a → ∀ u, InD G S u → ¬ CA G a u) {x y : V}
    (hr : (HS G S).Reachable x y) (hx : InD G S x) : InD G S y := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hx
  | cons h w ih =>
    apply ih
    obtain ⟨h1, h3, h4, h5⟩ := h
    by_contra hn
    exact h2 _ h3 hn _ hx ⟨h4.symm, fun h' => h5 h'.symm⟩

/-- **GE-lite.** A barrier `X` and pairwise disjoint odd complement-closed parts inside `D \ X`,
at least `|X| + deficiency` of them. -/
theorem gel (G : SimpleGraph V) (S : Finset V) : ∃ X ⊆ S, ∃ KK : Finset (Finset V),
    (∀ K ∈ KK, K ⊆ S ∧ Disjoint K X ∧ Odd K.card ∧ (∀ v ∈ K, InD G S v) ∧
       ∀ x ∈ K, ∀ y ∈ S, CA G x y → y ∈ K ∨ y ∈ X) ∧
    (∀ K ∈ KK, ∀ K' ∈ KK, K ≠ K' → Disjoint K K') ∧
    ∀ p, IsMax G S p → X.card + (ex S p).card ≤ KK.card := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
  obtain ⟨p0, hp0⟩ := exists_max G S
  by_cases h0 : (ex S p0).card = 0
  · refine ⟨∅, Finset.empty_subset _, ∅, by simp, by simp, fun p hp => ?_⟩
    have := hp.card_eq hp0
    simp only [Finset.card_empty]
    omega
  by_cases h2 : ∃ a ∈ S, ¬ InD G S a ∧ ∃ u, InD G S u ∧ CA G a u
  · obtain ⟨a, ha, haD, u, hu, hau⟩ := h2
    obtain ⟨X, hXS, KK, hK, hdisj, hcount⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
    have haX : a ∉ X := fun h => by simpa using hXS h
    refine ⟨insert a X, Finset.insert_subset ha (hXS.trans (Finset.erase_subset a S)), KK,
      fun K hKm => ?_, hdisj, fun p hp => ?_⟩
    · obtain ⟨hKS, hKX, hodd, hKD, hKcl⟩ := hK K hKm
      refine ⟨hKS.trans (Finset.erase_subset a S), ?_, hodd,
        fun v hv => stab_mem ha haD hu hau (hKD v hv), ?_⟩
      · rw [Finset.disjoint_insert_right]
        exact ⟨fun h => by simpa using hKS h, hKX⟩
      · intro x hx y hy hxy
        by_cases hya : y = a
        · exact Or.inr (Finset.mem_insert.2 (Or.inl hya))
        · rcases hKcl x hx y (Finset.mem_erase.2 ⟨hya, hy⟩) hxy with h | h
          · exact Or.inl h
          · exact Or.inr (Finset.mem_insert_of_mem h)
    · obtain ⟨q, hq⟩ := exists_max G (S.erase a)
      have h1 := hcount q hq
      have h2 := stab_card ha haD hp hq
      rw [Finset.card_insert_of_notMem haX]
      omega
  · have h2' : ∀ a ∈ S, ¬ InD G S a → ∀ u, InD G S u → ¬ CA G a u := by
      intro a ha haD u hu hau
      exact h2 ⟨a, ha, haD, u, hu, hau⟩
    obtain ⟨d, hd⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
    have hdD : InD G S d := ⟨(mem_ex.1 hd).1, p0, hp0, (mem_ex.1 hd).2⟩
    let Q := S.filter (fun y => (HS G S).Reachable d y)
    have hdQ : d ∈ Q := Finset.mem_filter.2 ⟨hdD.1, SimpleGraph.Reachable.refl d⟩
    have hQS : Q ⊆ S := Finset.filter_subset _ _
    have hQcl : ∀ x ∈ Q, ∀ y ∈ S, CA G x y → y ∈ Q := by
      intro x hx y hy hxy
      obtain ⟨hxS, hr⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hy, hr.trans (SimpleGraph.Adj.reachable ⟨hxS, hy, hxy.1, hxy.2⟩)⟩
    have hQD : ∀ y ∈ Q, InD G S y := fun y hy => reach_D h2' (Finset.mem_filter.1 hy).2 hdD
    have hQconn : ∀ x ∈ Q, ∀ y ∈ Q, (HS G S).Reachable x y := fun x hx y hy =>
      (Finset.mem_filter.1 hx).2.symm.trans (Finset.mem_filter.1 hy).2
    -- maximum matchings split along `Q`
    have hsplitMax : ∀ p, IsMax G S p → IsMax G Q (fun z => if z ∈ Q then p z else z) ∧
        IsMax G (S \ Q) (fun z => if z ∈ Q then z else p z) := by
      intro p hp
      obtain ⟨hpQ, hpR, hc⟩ := split_pm hQS hQcl hp.1
      refine ⟨⟨hpQ, fun f hf => ?_⟩, ⟨hpR, fun g hg => ?_⟩⟩
      · obtain ⟨hcomb, hc2⟩ := comb_pm hQS hf hpR
        have := hp.2 _ hcomb
        omega
      · obtain ⟨hcomb, hc2⟩ := comb_pm hQS hpQ hg
        have := hp.2 _ hcomb
        omega
    have hcombMax : ∀ f g, IsMax G Q f → IsMax G (S \ Q) g →
        IsMax G S (fun z => if z ∈ Q then f z else g z) := by
      intro f g hf hg
      obtain ⟨hcomb, hc2⟩ := comb_pm hQS hf.1 hg.1
      refine ⟨hcomb, fun r hr => ?_⟩
      obtain ⟨hrQ, hrR, hc⟩ := split_pm hQS hQcl hr
      have := hf.2 _ hrQ
      have := hg.2 _ hrR
      omega
    have hQDQ : ∀ v ∈ Q, InD G Q v := by
      intro v hv
      obtain ⟨-, p, hp, hpv⟩ := hQD v hv
      exact ⟨hv, _, (hsplitMax p hp).1, by simp [hv, hpv]⟩
    have hgal : ∀ f, IsMax G Q f → (ex Q f).card ≤ 1 := fun f hf =>
      gallai_pm hQcl hQconn hQDQ hf
    have hQodd : Odd Q.card := by
      obtain ⟨-, f, hf, hfd⟩ := hQDQ d hdQ
      have h1 := hgal f hf
      have h2 : 0 < (ex Q f).card := Finset.card_pos.2 ⟨d, mem_ex.2 ⟨hdQ, hfd⟩⟩
      have h3 := hf.1.card_ex_mod
      rw [Nat.odd_iff]
      omega
    obtain ⟨X, hXS, KK, hK, hdisj, hcount⟩ :=
      ih (S \ Q) (Finset.sdiff_ssubset hQS ⟨d, hdQ⟩)
    have hRD : ∀ v, InD G (S \ Q) v → InD G S v := by
      intro v hv
      obtain ⟨hvR, g, hg, hgv⟩ := hv
      obtain ⟨f, hf⟩ := exists_max G Q
      have hvQ : v ∉ Q := (Finset.mem_sdiff.1 hvR).2
      exact ⟨(Finset.mem_sdiff.1 hvR).1, _, hcombMax f g hf hg, by simp [hvQ, hgv]⟩
    have hQKK : Q ∉ KK := fun hm => by
      have := (hK Q hm).1 hdQ
      exact (Finset.mem_sdiff.1 this).2 hdQ
    refine ⟨X, hXS.trans Finset.sdiff_subset, insert Q KK, fun K hKm => ?_, ?_, fun p hp => ?_⟩
    · rcases Finset.mem_insert.1 hKm with rfl | hKm
      · refine ⟨hQS, ?_, hQodd, hQD, fun x hx y hy hxy => Or.inl (hQcl x hx y hy hxy)⟩
        rw [Finset.disjoint_left]
        intro z hzQ hzX
        exact (Finset.mem_sdiff.1 (hXS hzX)).2 hzQ
      · obtain ⟨hKS, hKX, hodd, hKD, hKcl⟩ := hK K hKm
        refine ⟨hKS.trans Finset.sdiff_subset, hKX, hodd, fun v hv => hRD v (hKD v hv), ?_⟩
        intro x hx y hy hxy
        have hyQ : y ∉ Q := by
          intro hyQ
          have hxQ := hQcl y hyQ x (Finset.sdiff_subset (hKS hx)) hxy.symm
          exact (Finset.mem_sdiff.1 (hKS hx)).2 hxQ
        exact hKcl x hx y (Finset.mem_sdiff.2 ⟨hy, hyQ⟩) hxy
    · intro K hK1 K' hK2 hne
      rcases Finset.mem_insert.1 hK1 with rfl | hK1 <;> rcases Finset.mem_insert.1 hK2 with rfl | hK2
      · exact absurd rfl hne
      · rw [Finset.disjoint_left]
        intro z hz hz'
        exact (Finset.mem_sdiff.1 ((hK K' hK2).1 hz')).2 hz
      · rw [Finset.disjoint_left]
        intro z hz hz'
        exact (Finset.mem_sdiff.1 ((hK K hK1).1 hz)).2 hz'
      · exact hdisj K hK1 K' hK2 hne
    · obtain ⟨hmQ, hmR⟩ := hsplitMax p hp
      obtain ⟨-, -, hc⟩ := split_pm hQS hQcl hp.1
      have h1 := hgal _ hmQ
      have h2 := hcount _ hmR
      rw [Finset.card_insert_of_notMem hQKK]
      omega

/-- Counting along a GE-lite family: every part has exactly one vertex not matched inside it,
so a part containing an exposed vertex is matched inside itself, and `X` is matched into the parts. -/
lemma parts_closed {G : SimpleGraph V} {S X : Finset V} {KK : Finset (Finset V)} {p : V → V}
    (hp : PM G S p)
    (hK : ∀ K ∈ KK, K ⊆ S ∧ Disjoint K X ∧ Odd K.card ∧ ∀ x ∈ K, ∀ y ∈ S, CA G x y → y ∈ K ∨ y ∈ X)
    (hdisj : ∀ K ∈ KK, ∀ K' ∈ KK, K ≠ K' → Disjoint K K')
    (hcount : X.card + (ex S p).card ≤ KK.card) :
    (∀ K ∈ KK, ∀ v ∈ K, p v = v → ∀ y ∈ K, p y ∈ K) ∧ (∀ x ∈ X, ∃ K ∈ KK, p x ∈ K) := by
  classical
  let out : Finset V → Finset V := fun K => K.filter (fun y => p y ∉ K ∨ p y = y)
  have hout : ∀ K ∈ KK, 1 ≤ (out K).card := by
    intro K hK1
    obtain ⟨-, -, hodd, -⟩ := hK K hK1
    have hin := even_card_invol p hp.1 (K.filter (fun y => ¬ (p y ∉ K ∨ p y = y))) (by
      intro y hy
      obtain ⟨hyK, hy2⟩ := Finset.mem_filter.1 hy
      simp only [not_or, not_not] at hy2
      refine ⟨Finset.mem_filter.2 ⟨hy2.1, ?_⟩, hy2.2⟩
      simp only [hp.1 y, not_or, not_not]
      exact ⟨hyK, fun e => hy2.2 e.symm⟩)
    have hsplit := Finset.card_filter_add_card_filter_not (s := K) (fun y => p y ∉ K ∨ p y = y)
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨j, hj⟩ := hin
    change (out K).card + _ = _ at hsplit
    omega
  let O := KK.biUnion out
  have hOcard : O.card = ∑ K ∈ KK, (out K).card :=
    Finset.card_biUnion (fun K hK1 K' hK2 hne =>
      (hdisj K hK1 K' hK2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  let φ : V → V := fun y => if p y = y then y else p y
  have hmemO : ∀ y ∈ O, ∃ K ∈ KK, y ∈ K ∧ (p y ∉ K ∨ p y = y) := by
    intro y hy
    obtain ⟨K, hK1, hyK⟩ := Finset.mem_biUnion.1 hy
    exact ⟨K, hK1, (Finset.mem_filter.1 hyK).1, (Finset.mem_filter.1 hyK).2⟩
  have hφ : ∀ y ∈ O, φ y ∈ ex S p ∪ X := by
    intro y hy
    obtain ⟨K, hK1, hyK, hy2⟩ := hmemO y hy
    obtain ⟨hKS, -, -, hKcl⟩ := hK K hK1
    by_cases hpy : p y = y
    · have hφy : φ y = y := by simp [φ, hpy]
      rw [hφy]
      exact Finset.mem_union_left _ (mem_ex.2 ⟨hKS hyK, hpy⟩)
    · have hpyK : p y ∉ K := by tauto
      have := hKcl y hyK (p y) (hp.mem (hKS hyK)) (hp.ca hpy)
      simp only [φ, hpy, if_false]
      exact Finset.mem_union_right _ (this.resolve_left hpyK)
  have hinj : Set.InjOn φ O := by
    intro y1 hy1 y2 hy2 he
    obtain ⟨K1, hK1, hy1K, -⟩ := hmemO y1 hy1
    obtain ⟨K2, hK2, hy2K, -⟩ := hmemO y2 hy2
    simp only [φ] at he
    by_cases h1 : p y1 = y1 <;> by_cases h2 : p y2 = y2 <;> simp only [h1, h2, if_true, if_false] at he
    · exact he
    · exfalso
      have hX := hφ y2 hy2
      simp only [φ, h2, if_false] at hX
      rcases Finset.mem_union.1 hX with hX | hX
      · have := (mem_ex.1 hX).2
        rw [hp.1 y2] at this
        exact h2 this.symm
      · exact Finset.disjoint_left.1 (hK K1 hK1).2.1 hy1K (by rw [he]; exact hX)
    · exfalso
      have hX := hφ y1 hy1
      simp only [φ, h1, if_false] at hX
      rcases Finset.mem_union.1 hX with hX | hX
      · have := (mem_ex.1 hX).2
        rw [hp.1 y1] at this
        exact h1 this.symm
      · exact Finset.disjoint_left.1 (hK K2 hK2).2.1 hy2K (by rw [← he]; exact hX)
    · rw [← hp.1 y1, he, hp.1 y2]
  have hle : O.card ≤ (ex S p ∪ X).card := Finset.card_le_card_of_injOn φ hφ hinj
  have hU := Finset.card_union_le (ex S p) X
  have heach : ∀ K ∈ KK, (out K).card = 1 := by
    by_contra hne
    push_neg at hne
    obtain ⟨K0, hK0, hne0⟩ := hne
    have hlt : ∑ K ∈ KK, 1 < ∑ K ∈ KK, (out K).card :=
      Finset.sum_lt_sum (fun K hK1 => hout K hK1) ⟨K0, hK0, by have := hout K0 hK0; omega⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt
    omega
  have hsum1 : ∑ K ∈ KK, (out K).card = KK.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl heach
  refine ⟨fun K hK1 v hv hpv y hy => ?_, fun x hx => ?_⟩
  · by_contra hpy
    have hyv : y ≠ v := fun e => hpy (by rw [e, hpv]; exact hv)
    have hs : ({v, y} : Finset V) ⊆ out K := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Finset.mem_filter.2 ⟨hv, Or.inr hpv⟩
      · rw [Finset.mem_singleton.1 hz]; exact Finset.mem_filter.2 ⟨hy, Or.inl hpy⟩
    have := Finset.card_le_card hs
    rw [Finset.card_pair hyv.symm, heach K hK1] at this
    omega
  · have himg : O.image φ = ex S p ∪ X := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
        exact hφ y hy
      · rw [Finset.card_image_of_injOn hinj]
        omega
    have hxi : x ∈ O.image φ := himg ▸ Finset.mem_union_right _ hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hxi
    obtain ⟨K, hK1, hyK, -⟩ := hmemO y hy
    by_cases hpy : p y = y
    · simp only [φ, hpy, if_true] at hyx
      exact absurd (hyx ▸ hx) (Finset.disjoint_left.1 (hK K hK1).2.1 hyK)
    · simp only [φ, hpy, if_false] at hyx
      exact ⟨K, hK1, by rw [← hyx, hp.1 y]; exact hyK⟩

end W6GE

/-! ## proverW6: from partner-function matchings back to W5's subgraph matchings and colourings -/

namespace W6Asm

open W5Gallai W6GE

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The subgraph matching of the complement given by a partner function. -/
lemma toSub {G : SimpleGraph V} {S : Finset V} {p : V → V} (hp : PM G S p) :
    ∃ M : (Hc G S).Subgraph, M.IsMatching ∧ 2 * M.edgeSet.ncard + (ex S p).card = S.card ∧
      (∀ x : S, p x = x → x ∉ M.verts) ∧ (∀ x y : S, M.Adj x y → p x = y) := by
  classical
  let M : (Hc G S).Subgraph :=
    { verts := {x | p x.1 ≠ x.1}
      Adj := fun x y => p x.1 = y.1 ∧ p x.1 ≠ x.1
      adj_sub := fun {x y} h => by
        rw [Hc_adj]
        refine ⟨fun hxy => h.2 (by rw [h.1, hxy]), ?_⟩
        have := hp.2.2 x.1 h.2
        rwa [h.1] at this
      edge_vert := fun {x y} h => h.2
      symm := ⟨fun x y h => by
        refine ⟨by rw [← h.1, hp.1], ?_⟩
        rw [← h.1, hp.1]
        exact fun e => h.2 e.symm⟩ }
  have hM : M.IsMatching := by
    intro v hv
    exact ⟨⟨p v.1, hp.mem v.2⟩, ⟨rfl, hv⟩, fun w hw => Subtype.ext hw.1.symm⟩
  have hverts : M.verts.ncard = (S.filter (fun x => ¬ p x = x)).card := by
    have : M.verts = (Subtype.val : S → V) ⁻¹' ((S.filter (fun x => ¬ p x = x) : Finset V) : Set V) := by
      ext x
      show p x.1 ≠ x.1 ↔ x.1 ∈ ((S.filter (fun x => ¬ p x = x) : Finset V) : Set V)
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
    rw [this, Set.ncard_preimage_of_injective_subset_range Subtype.val_injective,
      Set.ncard_coe_finset]
    intro v hv
    exact ⟨⟨v, (Finset.mem_filter.1 hv).1⟩, rfl⟩
  have h2 := BergeMatching.ncard_verts_eq_two_mul hM
  have h3 := Finset.card_filter_add_card_filter_not (s := S) (fun x => p x = x)
  refine ⟨M, hM, ?_, fun x hx hxM => hxM hx, fun x y h => h.1⟩
  unfold ex
  omega

/-- The partner function of a colouring whose classes have at most two vertices. -/
lemma pm_of_color {G : SimpleGraph V} {S : Finset V} {c : V → ℕ} (hc : Proper G S c)
    (h2 : ∀ i, (cls S c i).card ≤ 2) : ∃ p, PM G S p ∧ (ex S p).card ≤ singletons S c := by
  classical
  let P : V → V → Prop := fun v w => v ∈ S ∧ w ∈ S ∧ w ≠ v ∧ c w = c v
  have huniq : ∀ v w1 w2, P v w1 → P v w2 → w1 = w2 := by
    rintro v w1 w2 ⟨hv, hw1, h1, e1⟩ ⟨-, hw2, h2', e2⟩
    by_contra hne
    have : 2 < (cls S c (c v)).card := Finset.two_lt_card_iff.2
      ⟨v, w1, w2, Finset.mem_filter.2 ⟨hv, rfl⟩, Finset.mem_filter.2 ⟨hw1, e1⟩,
        Finset.mem_filter.2 ⟨hw2, e2⟩, h1.symm, h2'.symm, hne⟩
    have := h2 (c v)
    omega
  have hsymm : ∀ v w, P v w → P w v := by
    rintro v w ⟨hv, hw, h1, e1⟩
    exact ⟨hw, hv, h1.symm, e1.symm⟩
  let p : V → V := fun v => if h : ∃ w, P v w then h.choose else v
  have hp1 : ∀ v, (∃ w, P v w) → P v (p v) := by
    intro v h
    have : p v = h.choose := dif_pos h
    rw [this]
    exact h.choose_spec
  have hp2 : ∀ v, ¬ (∃ w, P v w) → p v = v := fun v h => dif_neg h
  refine ⟨p, ⟨fun v => ?_, fun v hv => hp2 v (fun ⟨w, hw⟩ => hv hw.1), fun v hv => ?_⟩, ?_⟩
  · by_cases h : ∃ w, P v w
    · have h1 := hp1 v h
      have h3 := hp1 (p v) ⟨v, hsymm _ _ h1⟩
      exact huniq _ _ _ h3 (hsymm _ _ h1)
    · rw [hp2 v h, hp2 v h]
  · have h : ∃ w, P v w := by
      by_contra h
      exact hv (hp2 v h)
    obtain ⟨hvS, hpS, -, he⟩ := hp1 v h
    exact fun hadj => hc v hvS (p v) hpS hadj he.symm
  · unfold singletons
    apply Finset.card_le_card_of_injOn c
    · intro v hv
      obtain ⟨hvS, hpv⟩ := mem_ex.1 hv
      refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem c hvS, ?_⟩
      rw [Finset.card_eq_one]
      refine ⟨v, ?_⟩
      ext w
      simp only [cls, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hwS, hwc⟩
        by_contra hwv
        have hP : ∃ w, P v w := ⟨w, hvS, hwS, hwv, hwc⟩
        exact (hp1 v hP).2.2.1 hpv
      · rintro rfl
        exact ⟨hvS, rfl⟩
    · intro u hu v hv huv
      obtain ⟨huS, hpu⟩ := mem_ex.1 hu
      by_contra hne
      have hP : ∃ w, P u w := ⟨v, huS, (mem_ex.1 hv).1, fun h => hne h.symm, huv.symm⟩
      exact (hp1 u hP).2.2.1 hpu

/-- Colouring from the classes of `c` on `X` and a partner-function matching on `W \ X`. -/
theorem color_pm (G : SimpleGraph V) (W X : Finset V) (c : V → ℕ)
    (hc : ∀ u ∈ X, ∀ q ∈ X, G.Adj u q → c u ≠ c q) {p : V → V} (hp : PM G (W \ X) p) :
    ∃ e : V → ℕ, (∀ u ∈ W, ∀ q ∈ W, G.Adj u q → e u ≠ e q) ∧
      2 * (W.image e).card ≤ 2 * (X.image c).card + (W \ X).card + (ex (W \ X) p).card ∧
      (∀ u ∈ X, e u = 2 * c u + 1) ∧ (∀ u, u ∉ X → e u % 2 = 0) ∧
      (∀ x ∈ W \ X, ∀ q ∈ W, e q = e x → q = x ∨ q = p x) := by
  obtain ⟨M, hM, hcnt, -, hMadj⟩ := toSub hp
  obtain ⟨d, hd, hcard, hcls, -⟩ := color_of_matching G (W \ X) M hM
  let e : V → ℕ := fun v => if v ∈ X then 2 * c v + 1 else 2 * d v
  have heX : ∀ v ∈ X, e v = 2 * c v + 1 := fun v hv => if_pos hv
  have heN : ∀ v, v ∉ X → e v = 2 * d v := fun v hv => if_neg hv
  refine ⟨e, ?_, ?_, heX, fun v hv => by rw [heN v hv]; omega, ?_⟩
  · intro u hu q hq huq
    by_cases huX : u ∈ X <;> by_cases hqX : q ∈ X
    · rw [heX u huX, heX q hqX]
      have := hc u huX q hqX huq
      omega
    · rw [heX u huX, heN q hqX]
      omega
    · rw [heN u huX, heX q hqX]
      omega
    · rw [heN u huX, heN q hqX]
      have := hd u (Finset.mem_sdiff.2 ⟨hu, huX⟩) q (Finset.mem_sdiff.2 ⟨hq, hqX⟩) huq
      omega
  · have hsub : W.image e ⊆ (X.image c).image (fun i => 2 * i + 1) ∪
        ((W \ X).image d).image (fun i => 2 * i) := by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      by_cases hvX : v ∈ X
      · apply Finset.mem_union_left
        rw [heX v hvX]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hvX)
      · apply Finset.mem_union_right
        rw [heN v hvX]
        exact Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hv, hvX⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((X.image c).image (fun i => 2 * i + 1))
      (((W \ X).image d).image (fun i => 2 * i))
    have h3 := Finset.card_image_le (s := X.image c) (f := fun i => 2 * i + 1)
    have h4 := Finset.card_image_le (s := (W \ X).image d) (f := fun i => 2 * i)
    omega
  · intro x hx q hq hqx
    have hxX : x ∉ X := (Finset.mem_sdiff.1 hx).2
    rw [heN x hxX] at hqx
    by_cases hqX : q ∈ X
    · rw [heX q hqX] at hqx
      omega
    · rw [heN q hqX] at hqx
      have hq' : q ∈ W \ X := Finset.mem_sdiff.2 ⟨hq, hqX⟩
      rcases hcls ⟨q, hq'⟩ ⟨x, hx⟩ (by simpa using hqx) with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · right
        have hpq : p q = x := hMadj _ _ h
        rw [← hpq, hp.1]

end W6Asm


open W5Gallai in
theorem OMA.solution : OMA.R_Erdos628_erdos_628_R2.H1 := by
  intro V _ _ G W χ hcrit hjoin
  classical
  have hmin : ∀ S : Finset V, IsLeast {n | ∃ c : V → ℕ, (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧
      (S.image c).card = n} (χ S) := fun S => OMA.R_Erdos628_erdos_628_R2.color_minimum G S
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · obtain ⟨c, -, hc⟩ := (hmin ∅).1
    simp only [Finset.image_empty, Finset.card_empty] at hc
    simp only [Finset.card_empty]
    omega
  -- matchings of the complement have at most `|W| - χ W` edges
  have hmax : ∀ M : (Hc G W).Subgraph, M.IsMatching → M.edgeSet.ncard ≤ W.card - χ W ∧
      χ W ≤ W.card := by
    intro M hM
    obtain ⟨c, hc, hcard, -, -⟩ := color_of_matching G W M hM
    have := (hmin W).2 ⟨c, hc, rfl⟩
    omega
  have hkn := (hmax ⊥ (by intro v hv; simp at hv)).2
  -- Case A: an optimal colouring without singleton classes
  by_cases hA : ∃ c : V → ℕ, Proper G W c ∧ (W.image c).card = χ W ∧ singletons W c = 0
  · obtain ⟨c, -, hc, hs⟩ := hA
    have := two_mul_card_image_le W c
    omega
  -- Case B: Sebo's Claim 2 (arXiv 1910.11302): every vertex-deleted subgraph has an optimal
  -- colouring with classes of size at most two.
  have hclaim : ∀ a ∈ W, ∃ c : V → ℕ,
      (∀ p ∈ W.erase a, ∀ q ∈ W.erase a, G.Adj p q → c p ≠ c q) ∧
      ((W.erase a).image c).card = χ W - 1 ∧
      ∀ i, ((W.erase a).filter (fun v => c v = i)).card ≤ 2 := by
    -- T1: an extreme optimal colouring (fewest singleton classes)
    obtain ⟨c0, hc0, hc0card, hext⟩ : ∃ c : V → ℕ, Proper G W c ∧ (W.image c).card = χ W ∧
        ∀ c' : V → ℕ, Proper G W c' → (W.image c').card = χ W →
          singletons W c ≤ singletons W c' := by
      have hne : ∃ k, ∃ c : V → ℕ, Proper G W c ∧ (W.image c).card = χ W ∧ singletons W c = k := by
        obtain ⟨c, hc, he⟩ := (hmin W).1
        exact ⟨_, c, hc, he, rfl⟩
      obtain ⟨c, hc, he, hk⟩ := Nat.find_spec hne
      refine ⟨c, hc, he, fun c' hc' he' => ?_⟩
      rw [hk]
      exact Nat.find_min' hne ⟨c', hc', he', rfl⟩
    -- T2 (Fact E): in an extreme colouring a singleton is G-adjacent to every vertex of a class
    -- with at least three vertices (else move that vertex next to the singleton).
    have factE : ∀ c : V → ℕ, Proper G W c → (W.image c).card = χ W →
        singletons W c = singletons W c0 → ∀ x ∈ W, (cls W c (c x)).card = 1 →
        ∀ y ∈ W, 3 ≤ (cls W c (c y)).card → G.Adj x y := by
      intro c hc hcard hs x hx hx1 y hy hy3
      by_contra hxy
      have hcxy : c x ≠ c y := by
        intro h
        rw [h] at hx1
        omega
      have hxney : x ≠ y := fun h => hcxy (by rw [h])
      have hxcls : ∀ v ∈ W, c v = c x → v = x := by
        intro v hv hvx
        have hv' : v ∈ cls W c (c x) := Finset.mem_filter.2 ⟨hv, hvx⟩
        have hx' : x ∈ cls W c (c x) := Finset.mem_filter.2 ⟨hx, rfl⟩
        exact Finset.card_le_one.1 hx1.le v hv' x hx'
      let c' : V → ℕ := fun v => if v = y then c x else c v
      have hc' : Proper G W c' := by
        intro p hp q hq hpq hpq'
        simp only [c'] at hpq'
        split_ifs at hpq' with h1 h2 h2
        · rw [h1, h2] at hpq
          exact G.irrefl hpq
        · have := hxcls q hq hpq'.symm
          rw [h1, this] at hpq
          exact hxy hpq.symm
        · have := hxcls p hp hpq'
          rw [this, h2] at hpq
          exact hxy hpq
        · exact hc p hp q hq hpq hpq'
      have himg : W.image c' = W.image c := by
        ext i
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨v, hv, rfl⟩
          by_cases hvy : v = y
          · exact ⟨x, hx, by simp [c', hvy]⟩
          · exact ⟨v, hv, by simp [c', hvy]⟩
        · rintro ⟨v, hv, rfl⟩
          by_cases hvy : v = y
          · obtain ⟨u, hu, w, hw, huw⟩ :=
              Finset.one_lt_card.1 (show 1 < (cls W c (c y)).card by omega)
            have hgoal : ∀ z ∈ cls W c (c y), z ≠ y → ∃ a ∈ W, c' a = c v := by
              intro z hz hzy
              obtain ⟨hzW, hzc⟩ := Finset.mem_filter.1 hz
              exact ⟨z, hzW, by simp [c', hzy, hzc, hvy]⟩
            by_cases huy : u = y
            · exact hgoal w hw (fun h => huw (huy.trans h.symm))
            · exact hgoal u hu huy
          · exact ⟨v, hv, by simp [c', hvy]⟩
      have hcls : ∀ i, i ≠ c x → cls W c' i = (cls W c i).erase y := by
        intro i hi
        ext v
        simp only [cls, Finset.mem_filter, Finset.mem_erase, c']
        by_cases hvy : v = y
        · simp only [hvy, if_true, ne_eq, not_true_eq_false, false_and, iff_false, not_and]
          exact fun _ h => hi h.symm
        · simp only [hvy, if_false, ne_eq, not_false_eq_true, true_and]
      have hsub : (W.image c').filter (fun i => (cls W c' i).card = 1) ⊆
          ((W.image c).filter (fun i => (cls W c i).card = 1)).erase (c x) := by
        intro i hi
        obtain ⟨hiI, hi1⟩ := Finset.mem_filter.1 hi
        have hicx : i ≠ c x := by
          intro h
          have hsub2 : ({x, y} : Finset V) ⊆ cls W c' i := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_filter.2 ⟨hx, by simp [c', hxney, h]⟩
            · exact Finset.mem_filter.2 ⟨hy, by simp [c', h]⟩
          have := Finset.card_le_card hsub2
          rw [Finset.card_pair hxney] at this
          omega
        refine Finset.mem_erase.2 ⟨hicx, Finset.mem_filter.2 ⟨himg ▸ hiI, ?_⟩⟩
        rw [hcls i hicx] at hi1
        by_cases hyi : y ∈ cls W c i
        · rw [Finset.card_erase_of_mem hyi] at hi1
          have : i = c y := (Finset.mem_filter.1 hyi).2.symm
          rw [this] at hi1
          omega
        · rwa [Finset.erase_eq_of_notMem hyi] at hi1
      have hlt : singletons W c' < singletons W c := by
        unfold singletons
        have h1 := Finset.card_le_card hsub
        have hmem : c x ∈ (W.image c).filter (fun i => (cls W c i).card = 1) :=
          Finset.mem_filter.2 ⟨Finset.mem_image_of_mem c hx, hx1⟩
        rw [Finset.card_erase_of_mem hmem] at h1
        have := Finset.card_pos.2 ⟨_, hmem⟩
        omega
      have := hext c' hc' (himg ▸ hcard)
      omega
    -- Steps (1)-(3) of NOTES.md for the extreme colouring c0: B = its classes of size >= 3.
    let B : Finset V := W.filter (fun v => 3 ≤ (cls W c0 (c0 v)).card)
    have hBW : B ⊆ W := Finset.filter_subset _ _
    have hBcl : ∀ p ∈ B, ∀ q ∈ W, c0 q = c0 p → q ∈ B := by
      intro p hp q hq hqp
      refine Finset.mem_filter.2 ⟨hq, ?_⟩
      rw [hqp]
      exact (Finset.mem_filter.1 hp).2
    have hclsU : ∀ v ∈ W \ B, cls W c0 (c0 v) = cls (W \ B) c0 (c0 v) := by
      intro v hv
      ext q
      simp only [cls, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hq, hqv⟩
        exact ⟨⟨hq, fun hqB => (Finset.mem_sdiff.1 hv).2
          (hBcl q hqB v (Finset.mem_sdiff.1 hv).1 hqv.symm)⟩, hqv⟩
      · rintro ⟨⟨hq, -⟩, hqv⟩
        exact ⟨hq, hqv⟩
    have hU2 : ∀ i, (cls (W \ B) c0 i).card ≤ 2 := by
      intro i
      by_contra hlt
      push_neg at hlt
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (cls (W \ B) c0 i).card)
      obtain ⟨hvU, hvi⟩ := Finset.mem_filter.1 hv
      have hvB := (Finset.mem_sdiff.1 hvU).2
      apply hvB
      refine Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hvU).1, ?_⟩
      rw [hclsU v hvU, hvi]
      omega
    have hsW : singletons W c0 = singletons (W \ B) c0 := by
      unfold singletons
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, h1⟩
        have hvB : v ∉ B := fun hvB => by
          have := (Finset.mem_filter.1 hvB).2
          omega
        have hvU : v ∈ W \ B := Finset.mem_sdiff.2 ⟨hv, hvB⟩
        refine ⟨⟨v, hvU, rfl⟩, ?_⟩
        rw [← hclsU v hvU]
        exact h1
      · rintro ⟨⟨v, hvU, rfl⟩, h1⟩
        refine ⟨⟨v, (Finset.mem_sdiff.1 hvU).1, rfl⟩, ?_⟩
        rw [hclsU v hvU]
        exact h1
    have himgB : (W.image c0).card = (B.image c0).card + ((W \ B).image c0).card := by
      have hdisj : Disjoint (B.image c0) ((W \ B).image c0) := by
        rw [Finset.disjoint_left]
        intro i hiB hiU
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hiB
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 hiU
        obtain ⟨hqW, hqB⟩ := Finset.mem_sdiff.1 hq
        exact hqB (hBcl p hp q hqW hqp)
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.image_union,
        Finset.union_sdiff_of_subset hBW]
    have hU1 := card_add_singletons_le (W \ B) c0 hU2
    have hU3 := two_mul_card_image_le (W \ B) c0
    -- step (1): matchings of the complement on U = W \ B have at most |M0| edges
    have step1 : ∀ M : (Hc G (W \ B)).Subgraph, M.IsMatching →
        χ W + M.edgeSet.ncard ≤ (B.image c0).card + (W \ B).card := fun M hM =>
      matching_add_le G W B c0 (fun p hp q hq => hc0 p (hBW hp) q (hBW hq)) M hM
    -- steps (2)-(3): a vertex exposed by a maximum matching of H[U] has no H-edge to B
    have step3 : ∀ M : (Hc G (W \ B)).Subgraph, M.IsMatching →
        χ W + M.edgeSet.ncard = (B.image c0).card + (W \ B).card →
        ∀ x : (W \ B : Finset V), x ∉ M.verts → ∀ y ∈ B, G.Adj x y := by
      intro M hM hmaxM x hx y hy
      obtain ⟨e, he, hecard, heB, hexp, hmat⟩ := color_of_big_and_matching G W B c0
        (fun p hp q hq => hc0 p (hBW hp) q (hBW hq)) M hM
      have hek : (W.image e).card = χ W := by
        have := (hmin W).2 ⟨e, he, rfl⟩
        omega
      have hclsB : ∀ p ∈ B, cls W e (e p) = cls W c0 (c0 p) := by
        intro p hp
        ext q
        simp only [cls, Finset.mem_filter]
        constructor
        · rintro ⟨hq, hqe⟩
          exact ⟨hq, ((heB p hp q hq).1 hqe).2⟩
        · rintro ⟨hq, hqc⟩
          exact ⟨hq, (heB p hp q hq).2 ⟨hBcl p hp q hq hqc, hqc⟩⟩
      have hB3 : ∀ p ∈ B, 3 ≤ (cls W e (e p)).card := fun p hp => by
        rw [hclsB p hp]
        exact (Finset.mem_filter.1 hp).2
      have hsing := singletons_add_two_mul G W B e M hM
        (fun p hp => le_trans (by norm_num) (hB3 p hp)) hexp hmat
      have hs_eq : singletons W e = singletons W c0 := by omega
      have hxW : (x : V) ∈ W := (Finset.mem_sdiff.1 x.2).1
      have hx1 : (cls W e (e x)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨x, ?_⟩
        ext q
        simp only [cls, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro h
          exact hexp x hx q h.1 h.2
        · intro h
          subst h
          exact ⟨hxW, rfl⟩
      exact factE e he hek hs_eq x hxW hx1 y (hBW hy) (hB3 y hy)
    -- proverW6: the Gallai-Edmonds statement D = W, from the barrier lemma `W6GE.gel` applied to
    -- the complement on `U = W \ B` (partner-function matchings, converted by `W6Asm.toSub`).
    have hD : ∀ a : W, ∃ M : (Hc G W).Subgraph, M.IsMatching ∧
        W.card ≤ χ W + M.edgeSet.ncard ∧ a ∉ M.verts := by
      have hc0B : ∀ u ∈ B, ∀ q ∈ B, G.Adj u q → c0 u ≠ c0 q :=
        fun u hu q hq => hc0 u (hBW hu) q (hBW hq)
      have hc0U : Proper G (W \ B) c0 :=
        fun u hu q hq => hc0 u (Finset.sdiff_subset hu) q (Finset.sdiff_subset hq)
      obtain ⟨p0, hp0, hp0s⟩ := W6Asm.pm_of_color hc0U hU2
      have hs1 : 1 ≤ singletons W c0 := by
        by_contra h
        exact hA ⟨c0, hc0, hc0card, by omega⟩
      -- maximum matchings: `2 χ W = 2 b + |U| + deficiency`, and the deficiency is `s`
      have hkey : ∀ p, W6GE.IsMax G (W \ B) p →
          2 * χ W = 2 * (B.image c0).card + (W \ B).card + (W6GE.ex (W \ B) p).card ∧
          (W6GE.ex (W \ B) p).card = singletons W c0 := by
        intro p hp
        obtain ⟨M, hM, hcnt, -, -⟩ := W6Asm.toSub hp.1
        have h1 := step1 M hM
        have h2 := hp.2 p0 hp0
        constructor <;> omega
      -- `D(U)` is completely joined to `B` (step 3)
      have hDB : ∀ v, W6GE.InD G (W \ B) v → ∀ y ∈ B, G.Adj v y := by
        rintro v ⟨hv, p, hp, hpv⟩ y hy
        obtain ⟨M, hM, hcnt, hexp, -⟩ := W6Asm.toSub hp.1
        have := (hkey p hp).1
        exact step3 M hM (by omega) ⟨v, hv⟩ (hexp ⟨v, hv⟩ hpv) y hy
      -- the colouring of a maximum matching is optimal
      have hcol : ∀ p, W6GE.IsMax G (W \ B) p → ∃ e : V → ℕ, Proper G W e ∧
          (W.image e).card = χ W ∧ (∀ u ∈ B, e u = 2 * c0 u + 1) ∧ (∀ u, u ∉ B → e u % 2 = 0) ∧
          (∀ x ∈ W \ B, ∀ q ∈ W, e q = e x → q = x ∨ q = p x) := by
        intro p hp
        obtain ⟨e, he, hcard, heB, heN, heU⟩ := W6Asm.color_pm G W B c0 hc0B hp.1
        have hle := (hmin W).2 ⟨e, he, rfl⟩
        have := (hkey p hp).1
        exact ⟨e, he, by omega, heB, heN, heU⟩
      have hYb : ∀ (p : V → V) (e : V → ℕ),
          (∀ x ∈ W \ B, ∀ q ∈ W, e q = e x → q = x ∨ q = p x) →
          ∀ Y ⊆ W \ B, Y.card ≤ 2 * (Y.image e).card := by
        intro p e heU Y hY
        refine Finset.card_le_mul_card_image Y 2 (fun i hi => ?_)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
        calc (Y.filter (fun q => e q = e x)).card ≤ ({x, p x} : Finset V).card := by
              apply Finset.card_le_card
              intro q hq
              obtain ⟨hqY, hqe⟩ := Finset.mem_filter.1 hq
              rcases heU x (hY hx) q (Finset.sdiff_subset (hY hqY)) hqe with h | h
              · rw [h]; exact Finset.mem_insert_self _ _
              · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          _ ≤ 2 := Finset.card_le_two
      -- the barrier `X` and the odd parts
      obtain ⟨X, hXU, KK, hK, hdisj, hcount⟩ := W6GE.gel G (W \ B)
      have hK' : ∀ K ∈ KK, K ⊆ W \ B ∧ Disjoint K X ∧ Odd K.card ∧
          ∀ x ∈ K, ∀ y ∈ W \ B, W6GE.CA G x y → y ∈ K ∨ y ∈ X :=
        fun K hKm => ⟨(hK K hKm).1, (hK K hKm).2.1, (hK K hKm).2.2.1, (hK K hKm).2.2.2.2⟩
      obtain ⟨p1, hp1⟩ := W6GE.exists_max G (W \ B)
      have he1 := (hkey p1 hp1).2
      have hc1 := hcount p1 hp1
      -- a part is completely joined to everything outside it and `X`
      have hjoinK : ∀ K ∈ KK, ∀ u ∈ K, ∀ q ∈ W, q ∉ K → q ∉ X → G.Adj u q := by
        intro K hKm u hu q hq hqK hqX
        obtain ⟨hKU, -, -, hKD, hKcl⟩ := hK K hKm
        by_cases hqB : q ∈ B
        · exact hDB u (hKD u hu) q hqB
        · by_contra hn
          have hca : W6GE.CA G u q := ⟨fun h => hqK (by rw [← h]; exact hu), hn⟩
          rcases hKcl u hu q (Finset.mem_sdiff.2 ⟨hq, hqB⟩) hca with h | h
          · exact hqK h
          · exact hqX h
      -- a nonempty barrier contradicts vertex-criticality: `χ (W \ X) ≥ χ W`
      have hX : X = ∅ := by
        by_contra hXne
        obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.2 hXne
        obtain ⟨KU, hKU⟩ : ∃ KU : Finset V, KU = KK.biUnion id := ⟨_, rfl⟩
        obtain ⟨R, hR⟩ : ∃ R : Finset V, R = ((W \ B) \ X) \ KU := ⟨_, rfl⟩
        obtain ⟨P, hP⟩ : ∃ P : Finset V, P = B ∪ R := ⟨_, rfl⟩
        have hmemKU : ∀ y, y ∈ KU ↔ ∃ K ∈ KK, y ∈ K := by
          intro y
          rw [hKU, Finset.mem_biUnion]
          rfl
        have hKUsub : KU ⊆ (W \ B) \ X := by
          intro y hy
          obtain ⟨K, hKm, hyK⟩ := (hmemKU y).1 hy
          exact Finset.mem_sdiff.2 ⟨(hK K hKm).1 hyK, Finset.disjoint_left.1 (hK K hKm).2.1 hyK⟩
        have hRsub : R ⊆ W \ B := by
          rw [hR]
          exact Finset.sdiff_subset.trans Finset.sdiff_subset
        have hcU : (W \ B).card = X.card + KU.card + R.card := by
          have h1 := Finset.card_sdiff_add_card_eq_card hKUsub
          have h2 := Finset.card_sdiff_add_card_eq_card hXU
          rw [← hR] at h1
          omega
        have hcKU : KU.card = ∑ K ∈ KK, K.card := by
          rw [hKU]
          exact Finset.card_biUnion (fun K hK1 K' hK2 hne => hdisj K hK1 K' hK2 hne)
        -- each odd part needs `(|K| + 1) / 2` colours
        have hKlb : ∀ K ∈ KK, K.card + 1 ≤ 2 * χ K := by
          intro K hKm
          obtain ⟨hKU', -, hodd, hKD, -⟩ := hK K hKm
          obtain ⟨v, hv⟩ : K.Nonempty := Finset.card_pos.1 hodd.pos
          obtain ⟨-, p, hp, hpv⟩ := hKD v hv
          obtain ⟨e, he, heopt, -, -, heU⟩ := hcol p hp
          have hclosed := (W6GE.parts_closed hp.1 hK' hdisj (hcount p hp)).1 K hKm v hv hpv
          have hrep : (K.image e).card ≤ χ K :=
            replace_lb G W K (hKU'.trans Finset.sdiff_subset) e he heopt (by
              intro y hy u hu heu
              rcases heU y (hKU' hy) u hu heu with h | h
              · rw [h]; exact hy
              · rw [h]; exact hclosed y hy)
          have hb := hYb p e heU K hKU'
          have hne : K.card ≠ 2 * (K.image e).card := by
            intro h
            rw [h] at hodd
            exact (Nat.not_even_iff_odd.2 hodd) (even_two_mul _)
          omega
        -- the rest `P = B ∪ R` needs `b + |R| / 2` colours
        have hPlb : 2 * (B.image c0).card + R.card ≤ 2 * χ P := by
          obtain ⟨e, he, heopt, heB, heN, heU⟩ := hcol p1 hp1
          have hpc := W6GE.parts_closed hp1.1 hK' hdisj hc1
          have hRcl : ∀ y ∈ R, p1 y ∈ R := by
            intro y hy
            by_cases hpy : p1 y = y
            · rw [hpy]; exact hy
            rw [hR] at hy ⊢
            obtain ⟨hy1, hyKU⟩ := Finset.mem_sdiff.1 hy
            obtain ⟨hyU, hyX⟩ := Finset.mem_sdiff.1 hy1
            have hpU := hp1.1.mem hyU
            refine Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hpU, fun hpX => ?_⟩, fun hpKU => ?_⟩
            · obtain ⟨K, hKm, hK2⟩ := hpc.2 _ hpX
              rw [hp1.1.1 y] at hK2
              exact hyKU ((hmemKU y).2 ⟨K, hKm, hK2⟩)
            · obtain ⟨K, hKm, hpK⟩ := (hmemKU _).1 hpKU
              have hca := (hp1.1.ca hpy).symm
              rcases (hK K hKm).2.2.2.2 _ hpK y hyU hca with h | h
              · exact hyKU ((hmemKU y).2 ⟨K, hKm, h⟩)
              · exact hyX h
          have hPsub : P ⊆ W := by
            rw [hP]
            exact Finset.union_subset hBW (hRsub.trans Finset.sdiff_subset)
          have hrep : (P.image e).card ≤ χ P :=
            replace_lb G W P hPsub e he heopt (by
              intro y hy u hu heu
              rw [hP] at hy ⊢
              rcases Finset.mem_union.1 hy with hyB | hyR
              · apply Finset.mem_union_left
                by_contra huB
                have h1 := heB y hyB
                have h2 := heN u huB
                omega
              · rcases heU y (hRsub hyR) u hu heu with h | h
                · rw [h]; exact Finset.mem_union_right _ hyR
                · rw [h]; exact Finset.mem_union_right _ (hRcl y hyR))
          have hdBR : Disjoint (B.image e) (R.image e) := by
            rw [Finset.disjoint_left]
            intro i hiB hiR
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hiB
            obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 hiR
            have h1 := heB u hu
            have h2 := heN q (Finset.mem_sdiff.1 (hRsub hq)).2
            omega
          have hBe : (B.image e).card = (B.image c0).card := by
            have : B.image e = (B.image c0).image (fun i => 2 * i + 1) := by
              rw [Finset.image_image]
              apply Finset.image_congr
              intro u hu
              exact heB u hu
            rw [this, Finset.card_image_of_injective _ (fun i j (h : 2 * i + 1 = 2 * j + 1) => by omega)]
          have hPe : (P.image e).card = (B.image c0).card + (R.image e).card := by
            rw [hP, Finset.image_union, Finset.card_union_of_disjoint hdBR, hBe]
          have hRb := hYb p1 e heU R hRsub
          omega
        -- the parts and `P` are mutually completely joined
        have hjoinsum : ∀ LL ⊆ KK, ∑ K ∈ LL, χ K + χ P ≤ χ (LL.biUnion id ∪ P) := by
          intro LL
          induction LL using Finset.induction_on with
          | empty => intro _; simp
          | insert K LL hKL ih =>
            intro hsub
            have hKm : K ∈ KK := hsub (Finset.mem_insert_self K LL)
            have h1 := ih ((Finset.subset_insert K LL).trans hsub)
            have h2 : χ K + χ (LL.biUnion id ∪ P) ≤ χ (K ∪ (LL.biUnion id ∪ P)) :=
              join_lb G K _ (by
                intro u hu q hq
                rcases Finset.mem_union.1 hq with hq | hq
                · obtain ⟨K', hK'm, hqK'⟩ := Finset.mem_biUnion.1 hq
                  have hK'KK := hsub (Finset.mem_insert_of_mem hK'm)
                  have hne : K ≠ K' := fun h => hKL (by rw [h]; exact hK'm)
                  exact hjoinK K hKm u hu q (Finset.sdiff_subset ((hK K' hK'KK).1 hqK'))
                    (Finset.disjoint_right.1 (hdisj K hKm K' hK'KK hne) hqK')
                    (Finset.disjoint_left.1 (hK K' hK'KK).2.1 hqK')
                · rw [hP] at hq
                  rcases Finset.mem_union.1 hq with hqB | hqR
                  · exact hjoinK K hKm u hu q (hBW hqB)
                      (fun hqK => (Finset.mem_sdiff.1 ((hK K hKm).1 hqK)).2 hqB)
                      (fun hqX => (Finset.mem_sdiff.1 (hXU hqX)).2 hqB)
                  · rw [hR] at hqR
                    obtain ⟨hq1, hqKU⟩ := Finset.mem_sdiff.1 hqR
                    obtain ⟨hqU, hqX⟩ := Finset.mem_sdiff.1 hq1
                    exact hjoinK K hKm u hu q (Finset.sdiff_subset hqU)
                      (fun hqK => hqKU ((hmemKU q).2 ⟨K, hKm, hqK⟩)) hqX)
            rw [Finset.sum_insert hKL, Finset.biUnion_insert, Finset.union_assoc]
            exact le_trans (by omega) h2
        have hall := hjoinsum KK (subset_refl _)
        rw [← hKU] at hall
        have hsubW : KU ∪ P ⊆ W.erase x0 := by
          intro y hy
          rw [Finset.mem_erase]
          rcases Finset.mem_union.1 hy with hy | hy
          · have h1 := hKUsub hy
            obtain ⟨h2, h3⟩ := Finset.mem_sdiff.1 h1
            exact ⟨fun h => h3 (by rw [h]; exact hx0), Finset.sdiff_subset h2⟩
          · rw [hP] at hy
            rcases Finset.mem_union.1 hy with hyB | hyR
            · exact ⟨fun h => (Finset.mem_sdiff.1 (hXU (by rw [← h] at hx0; exact hx0))).2 hyB,
                hBW hyB⟩
            · have h1 := hyR
              rw [hR] at h1
              obtain ⟨h2, -⟩ := Finset.mem_sdiff.1 h1
              obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h2
              exact ⟨fun h => h4 (by rw [h]; exact hx0), Finset.sdiff_subset h3⟩
        have hmono : χ (KU ∪ P) ≤ χ (W.erase x0) := chi_mono G hsubW
        have hlt := hcrit x0 (Finset.sdiff_subset (hXU hx0))
        have hsum : ∑ K ∈ KK, (K.card + 1) ≤ ∑ K ∈ KK, 2 * χ K := Finset.sum_le_sum hKlb
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
        have hk := (hkey p1 hp1).1
        omega
      -- no barrier: a part is closed in the connected complement of `W`, so it is all of `W`
      subst hX
      obtain ⟨K, hKm⟩ := Finset.card_pos.1 (by omega : 0 < KK.card)
      obtain ⟨hKU, -, hodd, hKD, -⟩ := hK K hKm
      obtain ⟨v0, hv0⟩ : K.Nonempty := Finset.card_pos.1 hodd.pos
      have hwalk : ∀ (a b : W), (Hc G W).Walk a b → a.1 ∈ K → b.1 ∈ K := by
        intro a b w
        induction w with
        | nil => exact id
        | cons h w ih =>
          intro ha
          apply ih
          by_contra hc
          exact ((Hc_adj G W _ _).1 h).2
            (hjoinK K hKm _ ha _ (Subtype.prop _) hc (Finset.notMem_empty _))
      have hconn := Hc_connected G W hWne hjoin
      have hWK : ∀ y ∈ W, y ∈ K := by
        intro y hy
        have hv0W : v0 ∈ W := Finset.sdiff_subset (hKU hv0)
        obtain ⟨w⟩ := hconn.preconnected ⟨v0, hv0W⟩ ⟨y, hy⟩
        exact hwalk _ _ w hv0
      have hB0 : B = ∅ := Finset.eq_empty_of_forall_notMem (fun y hy =>
        (Finset.mem_sdiff.1 (hKU (hWK y (hBW hy)))).2 hy)
      have hUW : W \ B = W := by rw [hB0, Finset.sdiff_empty]
      intro a
      obtain ⟨-, p, hp, hpa⟩ := hKD a.1 (hWK a.1 a.2)
      have hk := (hkey p hp).1
      have hpW : W6GE.PM G W p := by
        have := hp.1
        rwa [hUW] at this
      obtain ⟨M, hM, hcnt, hexp, -⟩ := W6Asm.toSub hpW
      have hexW : (W6GE.ex W p).card = (W6GE.ex (W \ B) p).card := by rw [hUW]
      have hb0 : (B.image c0).card = 0 := by rw [hB0, Finset.image_empty, Finset.card_empty]
      have hUc : (W \ B).card = W.card := by rw [hUW]
      exact ⟨M, hM, by omega, hexp a hpa⟩
    have core : ∀ a ∈ W, ∃ c : V → ℕ, Proper G W c ∧ (W.image c).card = χ W ∧
        (cls W c (c a)).card = 1 ∧ ∀ i, (cls W c i).card ≤ 2 := by
      intro a ha
      obtain ⟨M, hM, hmaxM, haM⟩ := hD ⟨a, ha⟩
      obtain ⟨c, hc, hcard, hcls, -⟩ := color_of_matching G W M hM
      have hck : (W.image c).card = χ W := by
        have := (hmin W).2 ⟨c, hc, rfl⟩
        omega
      refine ⟨c, hc, hck, ?_, ?_⟩
      · rw [Finset.card_eq_one]
        refine ⟨a, ?_⟩
        ext q
        simp only [cls, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hq, hqa⟩
          rcases hcls ⟨q, hq⟩ ⟨a, ha⟩ hqa with h | h
          · exact congrArg Subtype.val h
          · exact absurd (M.edge_vert h.symm) haM
        · intro h
          subst h
          exact ⟨ha, rfl⟩
      · intro i
        by_contra hlt
        push_neg at hlt
        obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.1 hlt
        obtain ⟨hpW, hpi⟩ := Finset.mem_filter.1 hp
        obtain ⟨hqW, hqi⟩ := Finset.mem_filter.1 hq
        obtain ⟨hrW, hri⟩ := Finset.mem_filter.1 hr
        have adj : ∀ (u : V) (hu : u ∈ W) (w : V) (hw : w ∈ W), u ≠ w → c u = c w →
            M.Adj ⟨u, hu⟩ ⟨w, hw⟩ := by
          intro u hu w hw huw hc'
          rcases hcls ⟨u, hu⟩ ⟨w, hw⟩ hc' with h | h
          · exact absurd (congrArg Subtype.val h) huw
          · exact h
        have h1 := adj p hpW q hqW hpq (hpi.trans hqi.symm)
        have h2 := adj p hpW r hrW hpr (hpi.trans hri.symm)
        have := (hM (M.edge_vert h1)).unique h1 h2
        exact hqr (congrArg Subtype.val this)
    -- T4: delete the singleton class
    intro a ha
    obtain ⟨c, hc, hcard, ha1, h2⟩ := core a ha
    refine ⟨c, ?_, ?_, ?_⟩
    · intro p hp q hq hpq
      exact hc p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hpq
    · have himg : (W.erase a).image c = (W.image c).erase (c a) := by
        ext i
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨v, ⟨hva, hv⟩, rfl⟩
          refine ⟨fun h => hva ?_, v, hv, rfl⟩
          have hv' : v ∈ cls W c (c a) := Finset.mem_filter.2 ⟨hv, h⟩
          have ha' : a ∈ cls W c (c a) := Finset.mem_filter.2 ⟨ha, rfl⟩
          exact Finset.card_le_one.1 ha1.le v hv' a ha'
        · rintro ⟨hne, v, hv, rfl⟩
          exact ⟨v, ⟨fun h => hne (by rw [h]), hv⟩, rfl⟩
      rw [himg, Finset.card_erase_of_mem (Finset.mem_image_of_mem c ha), hcard]
    · intro i
      calc ((W.erase a).filter (fun v => c v = i)).card ≤ (cls W c i).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset a W))
        _ ≤ 2 := h2 i
  have hmiss : ∀ a : W, ∃ M : (Hc G W).Subgraph, M.IsMatching ∧ a ∉ M.verts ∧
      W.card - χ W ≤ M.edgeSet.ncard := by
    intro a
    obtain ⟨c, hc, hcard, h2⟩ := hclaim a.1 a.2
    obtain ⟨M, hM, ha, hle⟩ := matching_of_color G W a.1 c hc h2
    refine ⟨M, hM, ha a.2, ?_⟩
    have := Finset.card_erase_of_mem a.2
    have hpos := Nat.lt_of_le_of_lt (Nat.zero_le _) (hcrit a.1 a.2)
    omega
  have hg := gallai_lemma (Hc G W) (Hc_connected G W hWne hjoin) (W.card - χ W)
    (fun M hM => (hmax M hM).1) hmiss
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hg
  omega
