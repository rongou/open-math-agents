import OMAReductions.R_arxiv_2503_20550_R1

/-!
Proof of H1 (Ore boards special case for arXiv:2503.20550).
Credit: @bigdegenenergy
-/

namespace OMA.Proof_arxiv_2503_20550_R1_H1

private def moveGraph {N : ℕ} (G : SimpleGraph (Fin N)) (n : ℕ) :
    SimpleGraph (Fin n ↪ Fin N) :=
  SimpleGraph.fromRel fun f g =>
    ∃ p, G.Adj (f p) (g p) ∧ ∀ q ≠ p, f q = g q

private def movePebble {N n : ℕ} (f : Fin n ↪ Fin N) (p : Fin n) (b : Fin N)
    (hb : b ∉ Set.range f) : Fin n ↪ Fin N where
  toFun := Function.update f p b
  inj' x y hxy := by
    by_cases hx : x = p <;> by_cases hy : y = p
    · exact hx.trans hy.symm
    · simp [hx, hy] at hxy
      exact False.elim (hb ⟨y, hxy.symm⟩)
    · simp [hx, hy] at hxy
      exact False.elim (hb ⟨x, hxy⟩)
    · simp [hx, hy] at hxy
      exact hxy

@[simp]
private lemma movePebble_self {N n : ℕ} (f : Fin n ↪ Fin N) (p : Fin n) (b : Fin N)
    (hb : b ∉ Set.range f) : movePebble f p b hb p = b := by
  dsimp [movePebble]
  exact Function.update_self p b f

@[simp]
private lemma movePebble_of_ne {N n : ℕ} (f : Fin n ↪ Fin N) (p : Fin n) (b : Fin N)
    (hb : b ∉ Set.range f) {q : Fin n} (hq : q ≠ p) :
    movePebble f p b hb q = f q := by
  dsimp [movePebble]
  exact Function.update_of_ne hq b f

private lemma notMem_range_movePebble_of_ne {N n : ℕ} (f : Fin n ↪ Fin N) (p : Fin n)
    (b : Fin N) (hb : b ∉ Set.range f) {x : Fin N} (hx_ne : x ≠ b) (hx : x ∉ Set.range f) :
    x ∉ Set.range (movePebble f p b hb) := by
  rintro ⟨q, hq⟩
  by_cases hqp : q = p
  · subst hqp
    simp only [movePebble_self] at hq
    exact hx_ne hq.symm
  · rw [movePebble_of_ne f p b hb hqp] at hq
    exact hx ⟨q, hq⟩

private lemma oldPos_notMem_range_movePebble {N n : ℕ} (f : Fin n ↪ Fin N) (p : Fin n)
    (b : Fin N) (hb : b ∉ Set.range f) :
    f p ∉ Set.range (movePebble f p b hb) := by
  rintro ⟨q, hq⟩
  by_cases hqp : q = p
  · rw [hqp, movePebble_self] at hq
    exact hb ⟨p, hq.symm⟩
  · rw [movePebble_of_ne f p b hb hqp] at hq
    exact hqp (f.injective hq)

private lemma moveGraph_adj_movePebble {N n : ℕ} {G : SimpleGraph (Fin N)}
    (f : Fin n ↪ Fin N) (p : Fin n) (b : Fin N) (hb : b ∉ Set.range f)
    (hadj : G.Adj (f p) b) :
    (moveGraph G n).Adj f (movePebble f p b hb) := by
  rw [moveGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨p, ?_, ?_⟩⟩
  · intro heq
    have : f p = movePebble f p b hb p := congrFun (congrArg DFunLike.coe heq) p
    rw [movePebble_self] at this
    exact hb ⟨p, this⟩
  · simpa [movePebble_self] using hadj
  · intro q hq
    exact (movePebble_of_ne f p b hb hq).symm

private lemma ore_common_neighbors {N : ℕ} {G : SimpleGraph (Fin N)}
    (hOre : ∀ u v : Fin N, u ≠ v → ¬ G.Adj u v →
      N ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    {u v : Fin N} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    2 ≤ (G.neighborSet u ∩ G.neighborSet v).ncard := by
  have hsub : G.neighborSet u ∪ G.neighborSet v ⊆ (Set.univ \ ({u, v} : Set (Fin N))) := by
    intro x hx
    refine ⟨Set.mem_univ x, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    rcases hx with hxu | hxv
    · rw [SimpleGraph.mem_neighborSet] at hxu
      refine ⟨(G.ne_of_adj hxu).symm, ?_⟩
      intro h
      subst h
      exact hnadj hxu
    · rw [SimpleGraph.mem_neighborSet] at hxv
      refine ⟨?_, (G.ne_of_adj hxv).symm⟩
      intro h
      subst h
      exact hnadj hxv.symm
  have hcard_sub : (G.neighborSet u ∪ G.neighborSet v).ncard ≤
      (Set.univ \ ({u, v} : Set (Fin N))).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hdiff : (Set.univ \ ({u, v} : Set (Fin N))).ncard + ({u, v} : Set (Fin N)).ncard =
      (Set.univ : Set (Fin N)).ncard := by
    exact Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ ({u, v} : Set (Fin N)))
      (Set.toFinite _)
  have hpair : ({u, v} : Set (Fin N)).ncard = 2 := Set.ncard_pair huv
  have huniv : (Set.univ : Set (Fin N)).ncard = N := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsum := Set.ncard_inter_add_ncard_union (G.neighborSet u) (G.neighborSet v)
  have hore := hOre u v huv hnadj
  omega

private lemma exists_blank {N n : ℕ} (hn : n + 2 ≤ N) (f : Fin n ↪ Fin N) :
    ∃ b : Fin N, b ∉ Set.range f := by
  have hcard : (Finset.univ.image f).card < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨b, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨b, ?_⟩
  rintro ⟨p, rfl⟩
  exact hb.2 (Finset.mem_image_of_mem f (Finset.mem_univ p))

private lemma exists_other_blank {N n : ℕ} (hn : n + 2 ≤ N) (f : Fin n ↪ Fin N)
    (b : Fin N) : ∃ b₂ : Fin N, b₂ ∉ Set.range f ∧ b₂ ≠ b := by
  let occ : Finset (Fin N) := insert b (Finset.univ.image f)
  have hcard : occ.card < (Finset.univ : Finset (Fin N)).card := by
    have hle : occ.card ≤ (Finset.univ.image f).card + 1 := Finset.card_insert_le _ _
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin] at hle
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨b₂, hb₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨b₂, ?_, ?_⟩
  · rintro ⟨p, rfl⟩
    exact hb₂.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ p)))
  · intro heq
    subst heq
    exact hb₂.2 (Finset.mem_insert_self _ _)

private lemma walk_movePebble {N n : ℕ} {G : SimpleGraph (Fin N)} (hn : n + 2 ≤ N)
    (hOre : ∀ u v : Fin N, u ≠ v → ¬ G.Adj u v →
      N ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (f : Fin n ↪ Fin N) (p : Fin n) (b : Fin N) (hb : b ∉ Set.range f) :
    ∃ w : (moveGraph G n).Walk f (movePebble f p b hb), w.length ≤ 6 := by
  by_cases hadj : G.Adj (f p) b
  · exact ⟨SimpleGraph.Walk.cons (moveGraph_adj_movePebble f p b hb hadj) SimpleGraph.Walk.nil,
      by simp⟩
  have hne_ub : f p ≠ b := fun h => hb ⟨p, h⟩
  have hcomm := ore_common_neighbors hOre hne_ub hadj
  by_cases hex_blank : ∃ x ∈ G.neighborSet (f p) ∩ G.neighborSet b, x ∉ Set.range f
  · rcases hex_blank with ⟨x, ⟨hx1, hx2⟩, hxb⟩
    rw [SimpleGraph.mem_neighborSet] at hx1 hx2
    have hxb_ne : x ≠ b := (G.ne_of_adj hx2).symm
    let f1 := movePebble f p x hxb
    have hb1 : b ∉ Set.range f1 := notMem_range_movePebble_of_ne f p x hxb hxb_ne.symm hb
    let f2 := movePebble f1 p b hb1
    have hf2 : f2 = movePebble f p b hb := by
      refine DFunLike.ext _ _ fun q => ?_
      by_cases hqp : q = p
      · simp [f2, hqp]
      · simp [f2, f1, hqp]
    have ha1 : (moveGraph G n).Adj f f1 := moveGraph_adj_movePebble f p x hxb hx1
    have ha2 : (moveGraph G n).Adj f1 f2 := by
      refine moveGraph_adj_movePebble f1 p b hb1 ?_
      simpa [f1] using hx2.symm
    refine ⟨(SimpleGraph.Walk.cons ha1 (SimpleGraph.Walk.cons ha2 SimpleGraph.Walk.nil)).copy rfl hf2,
      by simp⟩
  · push Not at hex_blank
    have hnonempty : (G.neighborSet (f p) ∩ G.neighborSet b).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Set.ncard_empty] at hcomm
      omega
    rcases hnonempty with ⟨w, hw1, hw2⟩
    have hw_range : w ∈ Set.range f := hex_blank w ⟨hw1, hw2⟩
    rw [SimpleGraph.mem_neighborSet] at hw1 hw2
    obtain ⟨q, hfq⟩ := hw_range
    have hqp : q ≠ p := by
      intro h
      subst h
      rw [hfq] at hw1
      exact G.loopless.irrefl _ hw1
    obtain ⟨b₂, hb2, hb2_ne⟩ := exists_other_blank hn f b
    by_cases hadj_wb2 : G.Adj w b₂
    · let f1 := movePebble f q b₂ hb2
      have hw1' : w ∉ Set.range f1 := by
        simpa [f1, hfq] using oldPos_notMem_range_movePebble f q b₂ hb2
      have hb1' : b ∉ Set.range f1 := notMem_range_movePebble_of_ne f q b₂ hb2 hb2_ne.symm hb
      let f2 := movePebble f1 p w hw1'
      have hb2' : b ∉ Set.range f2 :=
        notMem_range_movePebble_of_ne f1 p w hw1' (G.ne_of_adj hw2) hb1'
      let f3 := movePebble f2 p b hb2'
      have hw3' : w ∉ Set.range f3 := by
        simpa [f3, f2] using oldPos_notMem_range_movePebble f2 p b hb2'
      let f4 := movePebble f3 q w hw3'
      have hf4 : f4 = movePebble f p b hb := by
        refine DFunLike.ext _ _ fun x => ?_
        by_cases hxp : x = p
        · simp [f4, f3, hxp, hqp.symm]
        · by_cases hxq : x = q
          · simp [f4, hxq, hqp, hfq]
          · simp [f4, f3, f2, f1, hxp, hxq]
      have ha1 : (moveGraph G n).Adj f f1 := by
        refine moveGraph_adj_movePebble f q b₂ hb2 ?_
        simpa [hfq] using hadj_wb2
      have ha2 : (moveGraph G n).Adj f1 f2 := by
        refine moveGraph_adj_movePebble f1 p w hw1' ?_
        simpa [f1, hqp.symm] using hw1
      have ha3 : (moveGraph G n).Adj f2 f3 := by
        refine moveGraph_adj_movePebble f2 p b hb2' ?_
        simpa [f2] using hw2.symm
      have ha4 : (moveGraph G n).Adj f3 f4 := by
        refine moveGraph_adj_movePebble f3 q w hw3' ?_
        simpa [f3, f2, f1, hqp] using hadj_wb2.symm
      refine ⟨(SimpleGraph.Walk.cons ha1 (SimpleGraph.Walk.cons ha2
        (SimpleGraph.Walk.cons ha3 (SimpleGraph.Walk.cons ha4 SimpleGraph.Walk.nil)))).copy
        rfl hf4, by simp⟩
    · have hne_wb2 : w ≠ b₂ := fun h => hb2 ⟨q, hfq.trans h⟩
      have hcomm2 := ore_common_neighbors hOre hne_wb2 hadj_wb2
      have hex_w' : ∃ w' ∈ G.neighborSet w ∩ G.neighborSet b₂, w' ≠ f p ∧ w' ≠ b := by
        by_contra hnone
        push Not at hnone
        have hsub : G.neighborSet w ∩ G.neighborSet b₂ ⊆ ({f p, b} : Set (Fin N)) := by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          by_cases hxfp : x = f p
          · exact Or.inl hxfp
          · exact Or.inr (hnone x hx hxfp)
        have hfp_mem : f p ∈ G.neighborSet w ∩ G.neighborSet b₂ := by
          by_contra hnot
          have hsub_b : G.neighborSet w ∩ G.neighborSet b₂ ⊆ ({b} : Set (Fin N)) := by
            intro x hx
            have := hsub hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
            rcases this with rfl | rfl
            · exact False.elim (hnot hx)
            · rfl
          have hle := Set.ncard_le_ncard hsub_b (Set.toFinite _)
          rw [Set.ncard_singleton] at hle
          omega
        have hb_mem : b ∈ G.neighborSet w ∩ G.neighborSet b₂ := by
          by_contra hnot
          have hsub_fp : G.neighborSet w ∩ G.neighborSet b₂ ⊆ ({f p} : Set (Fin N)) := by
            intro x hx
            have := hsub hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
            rcases this with rfl | rfl
            · rfl
            · exact False.elim (hnot hx)
          have hle := Set.ncard_le_ncard hsub_fp (Set.toFinite _)
          rw [Set.ncard_singleton] at hle
          omega
        have hb2_comm : b₂ ∈ G.neighborSet (f p) ∩ G.neighborSet b := by
          refine ⟨?_, ?_⟩
          · rw [SimpleGraph.mem_neighborSet]
            exact (SimpleGraph.mem_neighborSet _ _ _).mp hfp_mem.2 |>.symm
          · rw [SimpleGraph.mem_neighborSet]
            exact (SimpleGraph.mem_neighborSet _ _ _).mp hb_mem.2 |>.symm
        exact hb2 (hex_blank b₂ hb2_comm)
      rcases hex_w' with ⟨w', ⟨hw'1, hw'2⟩, hw'_ne_fp, hw'_ne_b⟩
      rw [SimpleGraph.mem_neighborSet] at hw'1 hw'2
      by_cases hw'_blank : w' ∉ Set.range f
      · let f1 := movePebble f q w' hw'_blank
        have hw1' : w ∉ Set.range f1 := by
          simpa [f1, hfq] using oldPos_notMem_range_movePebble f q w' hw'_blank
        have hb1' : b ∉ Set.range f1 :=
          notMem_range_movePebble_of_ne f q w' hw'_blank hw'_ne_b.symm hb
        let f2 := movePebble f1 p w hw1'
        have hb2' : b ∉ Set.range f2 :=
          notMem_range_movePebble_of_ne f1 p w hw1' (G.ne_of_adj hw2) hb1'
        let f3 := movePebble f2 p b hb2'
        have hw3' : w ∉ Set.range f3 := by
          simpa [f3, f2] using oldPos_notMem_range_movePebble f2 p b hb2'
        let f4 := movePebble f3 q w hw3'
        have hf4 : f4 = movePebble f p b hb := by
          refine DFunLike.ext _ _ fun x => ?_
          by_cases hxp : x = p
          · simp [f4, f3, hxp, hqp.symm]
          · by_cases hxq : x = q
            · simp [f4, hxq, hqp, hfq]
            · simp [f4, f3, f2, f1, hxp, hxq]
        have ha1 : (moveGraph G n).Adj f f1 := by
          refine moveGraph_adj_movePebble f q w' hw'_blank ?_
          simpa [hfq] using hw'1
        have ha2 : (moveGraph G n).Adj f1 f2 := by
          refine moveGraph_adj_movePebble f1 p w hw1' ?_
          simpa [f1, hqp.symm] using hw1
        have ha3 : (moveGraph G n).Adj f2 f3 := by
          refine moveGraph_adj_movePebble f2 p b hb2' ?_
          simpa [f2] using hw2.symm
        have ha4 : (moveGraph G n).Adj f3 f4 := by
          refine moveGraph_adj_movePebble f3 q w hw3' ?_
          simpa [f3, f2, f1, hqp] using hw'1.symm
        refine ⟨(SimpleGraph.Walk.cons ha1 (SimpleGraph.Walk.cons ha2
          (SimpleGraph.Walk.cons ha3 (SimpleGraph.Walk.cons ha4 SimpleGraph.Walk.nil)))).copy
          rfl hf4, by simp⟩
      · push Not at hw'_blank
        obtain ⟨r, hfr⟩ := hw'_blank
        have hrp : r ≠ p := by
          intro h; subst h; exact hw'_ne_fp hfr.symm
        have hrq : r ≠ q := by
          intro h; subst h
          rw [hfr] at hfq
          exact G.ne_of_adj hw'1 hfq.symm
        let f1 := movePebble f r b₂ hb2
        have hw'1_blank : w' ∉ Set.range f1 := by
          simpa [f1, hfr] using oldPos_notMem_range_movePebble f r b₂ hb2
        have hb1' : b ∉ Set.range f1 :=
          notMem_range_movePebble_of_ne f r b₂ hb2 hb2_ne.symm hb
        let f2 := movePebble f1 q w' hw'1_blank
        have hw2' : w ∉ Set.range f2 := by
          have hfq1 : f1 q = w := by simp [f1, hrq.symm, hfq]
          simpa [f2, hfq1] using oldPos_notMem_range_movePebble f1 q w' hw'1_blank
        have hb2' : b ∉ Set.range f2 :=
          notMem_range_movePebble_of_ne f1 q w' hw'1_blank hw'_ne_b.symm hb1'
        let f3 := movePebble f2 p w hw2'
        have hb3' : b ∉ Set.range f3 :=
          notMem_range_movePebble_of_ne f2 p w hw2' (G.ne_of_adj hw2) hb2'
        let f4 := movePebble f3 p b hb3'
        have hw4' : w ∉ Set.range f4 := by
          simpa [f4, f3] using oldPos_notMem_range_movePebble f3 p b hb3'
        let f5 := movePebble f4 q w hw4'
        have hw'5 : w' ∉ Set.range f5 := by
          have hf4q : f4 q = w' := by simp [f4, f3, f2, hqp]
          simpa [f5, hf4q] using oldPos_notMem_range_movePebble f4 q w hw4'
        let f6 := movePebble f5 r w' hw'5
        have hf6 : f6 = movePebble f p b hb := by
          refine DFunLike.ext _ _ fun x => ?_
          by_cases hxp : x = p
          · simp [f6, f5, f4, hxp, hrp.symm, hqp.symm]
          · by_cases hxq : x = q
            · simp [f6, f5, hxq, hrq.symm, hqp, hfq]
            · by_cases hxr : x = r
              · simp [f6, hxr, hrp, hfr]
              · simp [f6, f5, f4, f3, f2, f1, hxp, hxq, hxr]
        have ha1 : (moveGraph G n).Adj f f1 := by
          refine moveGraph_adj_movePebble f r b₂ hb2 ?_
          simpa [hfr] using hw'2.symm
        have ha2 : (moveGraph G n).Adj f1 f2 := by
          refine moveGraph_adj_movePebble f1 q w' hw'1_blank ?_
          simpa [f1, hrq.symm, hfq] using hw'1
        have ha3 : (moveGraph G n).Adj f2 f3 := by
          refine moveGraph_adj_movePebble f2 p w hw2' ?_
          simpa [f2, f1, hrp.symm, hqp.symm] using hw1
        have ha4 : (moveGraph G n).Adj f3 f4 := by
          refine moveGraph_adj_movePebble f3 p b hb3' ?_
          simpa [f3] using hw2.symm
        have ha5 : (moveGraph G n).Adj f4 f5 := by
          refine moveGraph_adj_movePebble f4 q w hw4' ?_
          simpa [f4, f3, f2, hqp] using hw'1.symm
        have ha6 : (moveGraph G n).Adj f5 f6 := by
          refine moveGraph_adj_movePebble f5 r w' hw'5 ?_
          simpa [f5, f4, f3, f2, f1, hrq, hrp] using hw'2
        refine ⟨(SimpleGraph.Walk.cons ha1 (SimpleGraph.Walk.cons ha2
          (SimpleGraph.Walk.cons ha3 (SimpleGraph.Walk.cons ha4
          (SimpleGraph.Walk.cons ha5 (SimpleGraph.Walk.cons ha6 SimpleGraph.Walk.nil)))))).copy
          rfl hf6, by simp⟩

private lemma walk_dist_le_aux {N n : ℕ} {G : SimpleGraph (Fin N)} (hn : n + 2 ≤ N)
    (hOre : ∀ u v : Fin N, u ≠ v → ¬ G.Adj u v →
      N ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (g : Fin n ↪ Fin N) :
    ∀ (k : ℕ) (f : Fin n ↪ Fin N),
      (Finset.univ.filter fun p => f p ≠ g p).card ≤ k →
      ∃ w : (moveGraph G n).Walk f g, w.length ≤ 12 * k := by
  intro k
  induction k with
  | zero =>
    intro f hk
    have hempty : Finset.univ.filter (fun p => f p ≠ g p) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    have heq : f = g := by
      refine DFunLike.ext f g fun p => ?_
      by_contra hne
      have hp : p ∈ Finset.univ.filter (fun p => f p ≠ g p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩
      rw [hempty] at hp
      exact Finset.notMem_empty p hp
    subst heq
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ k ih =>
    intro f hk
    by_cases hfg : f = g
    · subst hfg
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    let M := Finset.univ.filter (fun p => f p ≠ g p)
    have hM_nonempty : M.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hfg
      refine DFunLike.ext f g fun p => ?_
      by_contra hne
      have hp : p ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩
      rw [hempty] at hp
      exact Finset.notMem_empty p hp
    by_cases hblank_target : ∃ p ∈ M, g p ∉ Set.range f
    · rcases hblank_target with ⟨p, hpM, hgp_blank⟩
      obtain ⟨w1, hw1⟩ := walk_movePebble hn hOre f p (g p) hgp_blank
      let f' := movePebble f p (g p) hgp_blank
      have hsub : (Finset.univ.filter fun q => f' q ≠ g q) ⊆ M.erase p := by
        intro q hq
        rw [Finset.mem_filter] at hq
        rw [Finset.mem_erase]
        by_cases hqp : q = p
        · subst hqp
          simp [f'] at hq
        · refine ⟨hqp, Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩⟩
          simpa [f', hqp] using hq.2
      have hk' : (Finset.univ.filter fun q => f' q ≠ g q).card ≤ k := by
        have hle := Finset.card_le_card hsub
        have herase : (M.erase p).card = M.card - 1 := Finset.card_erase_of_mem hpM
        have hMle : M.card ≤ k + 1 := hk
        omega
      obtain ⟨w2, hw2⟩ := ih f' hk'
      refine ⟨w1.append w2, ?_⟩
      rw [SimpleGraph.Walk.length_append]
      omega
    · push Not at hblank_target
      obtain ⟨p0, hp0M⟩ := hM_nonempty
      have hp0_ne : f p0 ≠ g p0 := (Finset.mem_filter.mp hp0M).2
      have hgp0_range : g p0 ∈ Set.range f := hblank_target p0 hp0M
      obtain ⟨p1, hp1_eq⟩ := hgp0_range
      have hp1_ne_p0 : p1 ≠ p0 := by
        intro h; subst h; exact hp0_ne hp1_eq
      have hp1_M : p1 ∈ M := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p1, ?_⟩
        intro heq
        have : g p0 = g p1 := hp1_eq.symm.trans heq
        exact hp1_ne_p0 (g.injective this).symm
      obtain ⟨b, hb⟩ := exists_blank hn f
      obtain ⟨w1, hw1⟩ := walk_movePebble hn hOre f p1 b hb
      let f1 := movePebble f p1 b hb
      have hgp0_blank1 : g p0 ∉ Set.range f1 := by
        simpa [f1, hp1_eq] using oldPos_notMem_range_movePebble f p1 b hb
      obtain ⟨w2, hw2⟩ := walk_movePebble hn hOre f1 p0 (g p0) hgp0_blank1
      let f2 := movePebble f1 p0 (g p0) hgp0_blank1
      have hsub : (Finset.univ.filter fun q => f2 q ≠ g q) ⊆ M.erase p0 := by
        intro q hq
        rw [Finset.mem_filter] at hq
        rw [Finset.mem_erase]
        by_cases hqp0 : q = p0
        · subst hqp0
          simp [f2] at hq
        · refine ⟨hqp0, ?_⟩
          by_cases hqp1 : q = p1
          · subst hqp1; exact hp1_M
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
            simpa [f2, f1, hqp0, hqp1] using hq.2
      have hk' : (Finset.univ.filter fun q => f2 q ≠ g q).card ≤ k := by
        have hle := Finset.card_le_card hsub
        have herase : (M.erase p0).card = M.card - 1 := Finset.card_erase_of_mem hp0M
        have hMle : M.card ≤ k + 1 := hk
        omega
      obtain ⟨w3, hw3⟩ := ih f2 hk'
      refine ⟨(w1.append w2).append w3, ?_⟩
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append]
      omega

end OMA.Proof_arxiv_2503_20550_R1_H1

theorem OMA.solution : OMA.R_arxiv_2503_20550_R1.H1 := by
  intro N n G hn hOre
  have hediam : (OMA.Proof_arxiv_2503_20550_R1_H1.moveGraph G n).ediam ≤ (12 * n : ℕ) := by
    refine SimpleGraph.ediam_le_of_edist_le fun f g => ?_
    have hcard : (Finset.univ.filter fun p => f p ≠ g p).card ≤ n := by
      calc
        (Finset.univ.filter fun p => f p ≠ g p).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_filter_le _ _
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    obtain ⟨w, hw⟩ := OMA.Proof_arxiv_2503_20550_R1_H1.walk_dist_le_aux hn hOre g n f hcard
    exact le_trans (SimpleGraph.edist_le w) (Nat.cast_le.mpr hw)
  change (OMA.Proof_arxiv_2503_20550_R1_H1.moveGraph G n).diam ≤ 12 * n
  rw [SimpleGraph.diam_def, ← SimpleGraph.ediam_def]
  exact ENat.toNat_le_of_le_natCast hediam
