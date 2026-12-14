import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1
import Mathlib

/-
Reduction R2 of RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4 (extremal book edge).
1. The core data of H4 rebuild a 25-vertex graph with no K4 and no independent 5-set
   (19 core vertices, four independent pages, the two spine ends).
2. Among its edges with four common neighbours, pick one that minimises the smaller end degree
   and then maximises the larger one.
3. If some such edge has an end of degree at most 11, deleting its book gives an instance of
   regime H1, H2 or H3 of R2.H2.R1 (restated verbatim as H1-H3 here).
4. Otherwise every such edge has both end degrees at least 12, and the extremal edge is an
   instance of H4 below.
-/

section
namespace R45Extremal
open SimpleGraph

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/RamseyNumbers.ramsey_number_four_five.R2.lean
lemma common_independent {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    {a b x y} (ab : G.Adj a b) (ax : G.Adj a x) (bx : G.Adj b x)
    (ay : G.Adj a y) (by' : G.Adj b y) : ¬ G.Adj x y := by
  intro xy
  have edge : G.IsNClique 2 {a,b} :=
    ⟨by simpa only [Finset.coe_insert, Finset.coe_singleton, isClique_pair] using
          (fun _ : a ≠ b => ab), Finset.card_pair ab.ne⟩
  have tri := edge.insert (a := x) (by simpa [forall_and] using And.intro ax.symm bx.symm)
  exact hG _ (tri.insert (a := y) (by simpa using And.intro xy.symm (And.intro ay.symm by'.symm)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/RamseyNumbers.ramsey_number_four_five.R2.lean
lemma send_clique {n m k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (f : G ↪g H) {s : Finset (Fin n)} (hs : G.IsNClique k s) :
    H.IsNClique k (s.map f.toEmbedding) := by
  refine ⟨?_, (Finset.card_map _).trans hs.card_eq⟩
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
  exact f.map_adj_iff.mpr (hs.isClique hi hj (fun h => hab (congrArg f h)))

/-- Rebuild the 25-vertex graph from the core data: core `inl x`, page `inr (inl i)`,
spine ends `inr (inr true)` (cone `X`) and `inr (inr false)` (cone `Y`). -/
lemma reconstruct (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)) (hC4 : C.CliqueFree 4)
    (hN : ∀ i t, C.IsNClique 3 t → ¬ t ⊆ N i)
    (hcov : ∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4)
    (X Y : Finset (Fin 19))
    (hX : (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧ (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X))
    (hY : (∀ t, C.IsNClique 3 t → ¬ t ⊆ Y) ∧ (∀ i, C.IsIndepSet (↑(Y ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t Y))
    (hdis : Disjoint X Y) :
    ∃ G : SimpleGraph (Fin 25), G.CliqueFree 4 ∧ Gᶜ.CliqueFree 5 ∧
      ∃ a b, G.Adj a b ∧ ∃ p : Fin 4 ↪ Fin 25, ∀ i, G.Adj a (p i) ∧ G.Adj b (p i) := by
  let r : Fin 19 ⊕ (Fin 4 ⊕ Bool) → Fin 19 ⊕ (Fin 4 ⊕ Bool) → Prop := fun v w =>
    Sum.elim (fun x => Sum.elim (fun y => C.Adj x y)
        (Sum.elim (fun i => x ∈ N i) (fun β => cond β (x ∈ X) (x ∈ Y))) w)
      (fun k => Sum.elim (fun _ => False) (fun l => k.isRight = true ∨ l.isRight = true) w) v
  let G := SimpleGraph.fromRel r
  have cc (x y : Fin 19) : G.Adj (.inl x) (.inl y) ↔ C.Adj x y := by
    simp only [G, r, fromRel_adj, Sum.elim_inl, ne_eq, Sum.inl.injEq]
    exact ⟨fun h => h.2.elim id (fun h' => h'.symm), fun h => ⟨h.ne, Or.inl h⟩⟩
  have cp (x : Fin 19) (i : Fin 4) : G.Adj (.inl x) (.inr (.inl i)) ↔ x ∈ N i := by
    simp [G, r, fromRel_adj]
  have cu (x : Fin 19) : G.Adj (.inl x) (.inr (.inr true)) ↔ x ∈ X := by
    simp [G, r, fromRel_adj]
  have cw (x : Fin 19) : G.Adj (.inl x) (.inr (.inr false)) ↔ x ∈ Y := by
    simp [G, r, fromRel_adj]
  have pp (i j : Fin 4) : ¬ G.Adj (.inr (.inl i)) (.inr (.inl j)) := by
    simp [G, r, fromRel_adj]
  have pe (i : Fin 4) (β : Bool) : G.Adj (.inr (.inr β)) (.inr (.inl i)) := by
    simp [G, r, fromRel_adj]
  have uw : G.Adj (.inr (.inr true)) (.inr (.inr false)) := by
    simp [G, r, fromRel_adj]
  have hK : G.CliqueFree 4 := by
    intro s hs
    have hcl := hs.isClique
    have hcard := hs.card_eq
    rw [← Finset.card_toLeft_add_card_toRight (u := s),
      ← Finset.card_toLeft_add_card_toRight (u := s.toRight)] at hcard
    have adj : ∀ v w, v ∈ s → w ∈ s → v ≠ w → G.Adj v w :=
      fun v w hv hw hvw => hcl (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hw) hvw
    have Acl : C.IsClique (↑s.toLeft : Set (Fin 19)) := by
      intro x hx y hy hxy
      exact (cc x y).mp (adj _ _ (Finset.mem_toLeft.mp (Finset.mem_coe.mp hx))
        (Finset.mem_toLeft.mp (Finset.mem_coe.mp hy)) (fun h => hxy (Sum.inl_injective h)))
    have Pone : s.toRight.toLeft.card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun i hi j hj => ?_)
      by_contra hij
      exact pp i j (adj _ _ (Finset.mem_toRight.mp (Finset.mem_toLeft.mp hi))
        (Finset.mem_toRight.mp (Finset.mem_toLeft.mp hj)) (by simpa using hij))
    have inPage : ∀ i ∈ s.toRight.toLeft, ∀ x ∈ s.toLeft, x ∈ N i := by
      intro i hi x hx
      exact (cp x i).mp (adj _ _ (Finset.mem_toLeft.mp hx)
        (Finset.mem_toRight.mp (Finset.mem_toLeft.mp hi)) (by simp))
    have inU : true ∈ s.toRight.toRight → ∀ x ∈ s.toLeft, x ∈ X := by
      intro ht x hx
      exact (cu x).mp (adj _ _ (Finset.mem_toLeft.mp hx)
        (Finset.mem_toRight.mp (Finset.mem_toRight.mp ht)) (by simp))
    have inW : false ∈ s.toRight.toRight → ∀ x ∈ s.toLeft, x ∈ Y := by
      intro hf x hx
      exact (cw x).mp (adj _ _ (Finset.mem_toLeft.mp hx)
        (Finset.mem_toRight.mp (Finset.mem_toRight.mp hf)) (by simp))
    have side : ∀ Z : Finset (Fin 19), (∀ t, C.IsNClique 3 t → ¬ t ⊆ Z) →
        (∀ i, C.IsIndepSet (↑(Z ∩ N i) : Set (Fin 19))) → (∀ x ∈ s.toLeft, x ∈ Z) →
        3 ≤ s.toLeft.card + s.toRight.toLeft.card → False := by
      intro Z hZ1 hZ2 hAZ h3
      rcases s.toRight.toLeft.eq_empty_or_nonempty with hP | ⟨i, hi⟩
      · rw [hP, Finset.card_empty] at h3
        obtain ⟨t, htA, ht3⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.toLeft.card by omega)
        exact hZ1 t ⟨Acl.subset (Finset.coe_subset.mpr htA), ht3⟩ (fun x hx => hAZ x (htA hx))
      · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < s.toLeft.card by omega)
        exact hZ2 i (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hAZ x hx, inPage i hi x hx⟩))
          (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hAZ y hy, inPage i hi y hy⟩)) hxy
          (Acl (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy)
    have hB2 : s.toRight.toRight.card ≤ 2 := by
      simpa using Finset.card_le_univ s.toRight.toRight
    by_cases ht : true ∈ s.toRight.toRight
    · by_cases hf : false ∈ s.toRight.toRight
      · have hA0 : s.toLeft = ∅ := Finset.eq_empty_of_forall_notMem
          (fun x hx => Finset.disjoint_left.mp hdis (inU ht x hx) (inW hf x hx))
        rw [hA0, Finset.card_empty] at hcard
        omega
      · have hB1 : s.toRight.toRight.card ≤ 1 := by
          refine Finset.card_le_one.mpr (fun β hβ γ hγ => ?_)
          cases β
          · exact absurd hβ hf
          · cases γ
            · exact absurd hγ hf
            · rfl
        exact side X hX.1 hX.2.1 (inU ht) (by omega)
    · by_cases hf : false ∈ s.toRight.toRight
      · have hB1 : s.toRight.toRight.card ≤ 1 := by
          refine Finset.card_le_one.mpr (fun β hβ γ hγ => ?_)
          cases β
          · cases γ
            · rfl
            · exact absurd hγ ht
          · exact absurd hβ ht
        exact side Y hY.1 hY.2.1 (inW hf) (by omega)
      · have hB0 : s.toRight.toRight = ∅ := by
          refine Finset.eq_empty_of_forall_notMem (fun β hβ => ?_)
          cases β
          · exact hf hβ
          · exact ht hβ
        rw [hB0, Finset.card_empty] at hcard
        rcases s.toRight.toLeft.eq_empty_or_nonempty with hP | ⟨i, hi⟩
        · rw [hP, Finset.card_empty] at hcard
          exact hC4 s.toLeft ⟨Acl, by omega⟩
        · obtain ⟨t, htA, ht3⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.toLeft.card by omega)
          exact hN i t ⟨Acl.subset (Finset.coe_subset.mpr htA), ht3⟩
            (fun x hx => inPage i hi x (htA hx))
  have hI : Gᶜ.CliqueFree 5 := by
    intro s hs
    have hcl := hs.isClique
    have hcard := hs.card_eq
    rw [← Finset.card_toLeft_add_card_toRight (u := s),
      ← Finset.card_toLeft_add_card_toRight (u := s.toRight)] at hcard
    have non : ∀ v w, v ∈ s → w ∈ s → v ≠ w → ¬ G.Adj v w := fun v w hv hw hvw =>
      ((compl_adj G v w).mp (hcl (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hw) hvw)).2
    have Aind : Cᶜ.IsClique (↑s.toLeft : Set (Fin 19)) := by
      intro x hx y hy hxy
      exact (compl_adj C x y).mpr ⟨hxy, fun h => non _ _
        (Finset.mem_toLeft.mp (Finset.mem_coe.mp hx)) (Finset.mem_toLeft.mp (Finset.mem_coe.mp hy))
        (fun e => hxy (Sum.inl_injective e)) ((cc x y).mpr h)⟩
    have endSide : ∀ (β : Bool) (Z : Finset (Fin 19)), (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t Z) →
        β ∈ s.toRight.toRight → (∀ x, G.Adj (.inl x) (.inr (.inr β)) ↔ x ∈ Z) → False := by
      intro β Z hZ hβ hadj
      have hβs : (Sum.inr (Sum.inr β) : Fin 19 ⊕ (Fin 4 ⊕ Bool)) ∈ s :=
        Finset.mem_toRight.mp (Finset.mem_toRight.mp hβ)
      have hP0 : s.toRight.toLeft = ∅ := Finset.eq_empty_of_forall_notMem (fun i hi =>
        non _ _ hβs (Finset.mem_toRight.mp (Finset.mem_toLeft.mp hi)) (by simp) (pe i β))
      have hB1 : s.toRight.toRight.card ≤ 1 := by
        refine Finset.card_le_one.mpr (fun γ hγ δ hδ => ?_)
        by_contra hne
        apply non _ _ (Finset.mem_toRight.mp (Finset.mem_toRight.mp hγ))
          (Finset.mem_toRight.mp (Finset.mem_toRight.mp hδ)) (by simpa using hne)
        cases γ <;> cases δ
        · exact absurd rfl hne
        · exact uw.symm
        · exact uw
        · exact absurd rfl hne
      have hdisj : Disjoint s.toLeft Z := Finset.disjoint_left.mpr (fun x hx hxZ =>
        non _ _ (Finset.mem_toLeft.mp hx) hβs (by simp) ((hadj x).mpr hxZ))
      rw [hP0, Finset.card_empty] at hcard
      obtain ⟨t, htA, ht4⟩ := Finset.exists_subset_card_eq (show 4 ≤ s.toLeft.card by omega)
      exact hZ t ⟨Aind.subset (Finset.coe_subset.mpr htA), ht4⟩
        (Finset.disjoint_of_subset_left htA hdisj)
    by_cases ht : true ∈ s.toRight.toRight
    · exact endSide true X hX.2.2 ht cu
    · by_cases hf : false ∈ s.toRight.toRight
      · exact endSide false Y hY.2.2 hf cw
      · have hB0 : s.toRight.toRight = ∅ := by
          refine Finset.eq_empty_of_forall_notMem (fun β hβ => ?_)
          cases β
          · exact hf hβ
          · exact ht hβ
        rw [hB0, Finset.card_empty] at hcard
        have hPsub : s.toRight.toLeft ⊆ Finset.univ.filter (fun i => Disjoint s.toLeft (N i)) := by
          intro i hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr (fun x hx hxi => ?_)⟩
          exact non _ _ (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp (Finset.mem_toLeft.mp hi))
            (by simp) ((cp x i).mpr hxi)
        have h1 := hcov s.toLeft Aind
        have h2 := Finset.card_le_card hPsub
        omega
  have hV : Fintype.card (Fin 19 ⊕ (Fin 4 ⊕ Bool)) = 25 := by simp
  let e := Fintype.equivFinOfCardEq hV
  let emb := SimpleGraph.Embedding.comap e.symm.toEmbedding G
  refine ⟨G.comap e.symm.toEmbedding, CliqueFree.comap emb.isContained hK,
    CliqueFree.comap (SimpleGraph.Embedding.complEquiv emb).isContained hI,
    e (.inr (.inr true)), e (.inr (.inr false)), ?_,
    ⟨fun i => e (.inr (.inl i)), fun i j h => by simpa using h⟩, fun i => ⟨?_, ?_⟩⟩
  · simpa [SimpleGraph.comap_adj] using uw
  · show G.Adj (e.symm (e (.inr (.inr true)))) (e.symm (e (.inr (.inl i))))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact pe i true
  · show G.Adj (e.symm (e (.inr (.inr false)))) (e.symm (e (.inr (.inl i))))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact pe i false

/-- Adapted from `exclude_book` of R2: the two cones of a book whose first spine end has degree
at most 11 form an instance of regime H1, H2 or H3 of R2.H2.R1. -/
lemma exclude_low (h1 : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1.H1)
    (h2 : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1.H2)
    (h3 : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1.H3)
    (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5) {a b : Fin 25} (ab : G.Adj a b)
    (p : Fin 4 ↪ Fin 25) (hp : ∀ i, G.Adj a (p i) ∧ G.Adj b (p i))
    (low : G.degree a ≤ 11) : False := by
  let pages := Finset.univ.map p
  have not_page {v} (h : ∀ i, G.Adj v (p i)) : v ∉ pages := by
    rintro hv
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hv
    exact (h i).ne hi.symm
  have ha := not_page (fun i => (hp i).1)
  have hb := not_page (fun i => (hp i).2)
  let anchor := insert a (insert b pages)
  have anchor_size : anchor.card = 6 := by
    simp [anchor, ab.ne, ha, hb, pages, Finset.card_insert_of_notMem]
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 19)
    (s := anchorᶜ) (by simp [Finset.card_compl, anchor_size])
  have outside (x : Fin 19) : f x ≠ a ∧ f x ≠ b ∧ f x ∉ pages := by
    simpa [anchor, and_comm, and_assoc, and_left_comm] using hf ⟨x, rfl⟩
  have off_page (x : Fin 19) (i : Fin 4) : f x ≠ p i := by
    intro eq
    exact (outside x).2.2 (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, eq.symm⟩)
  let C := G.comap f
  let emb := SimpleGraph.Embedding.comap f G
  let embc := SimpleGraph.Embedding.complEquiv emb
  let around := fun (v : Fin 25) => Finset.univ.filter (fun x : Fin 19 => G.Adj v (f x))
  have mem (v x) : x ∈ around v ↔ G.Adj v (f x) := by simp [around]
  have triangle (v t) (ht : C.IsNClique 3 t) : ¬ t ⊆ around v := by
    intro h
    apply hG _ ((send_clique emb ht).insert (a := v) ?_)
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    exact (mem v x).mp (h hx)
  have independent (t : Finset (Fin 19)) (ht : Cᶜ.IsClique t) :
      t.card + (Finset.univ.filter (fun i => Disjoint t (around (p i)))).card ≤ 4 := by
    let missed := Finset.univ.filter (fun i => Disjoint t (around (p i)))
    let left := t.map f
    let right := missed.map p
    have sep : Disjoint left right := by
      refine Finset.disjoint_left.mpr ?_
      intro z hl hr
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hl
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hr
      exact off_page x i hi.symm
    have full : Gᶜ.IsClique (↑(left ∪ right) : Set (Fin 25)) := by
      let _ : Std.Symm Gᶜ.Adj := Gᶜ.symm
      rw [Finset.coe_union, isClique_iff, Set.pairwise_union_of_symm]
      refine ⟨(send_clique embc (show Cᶜ.IsNClique t.card t from ⟨ht, rfl⟩)).isClique, ?_, ?_⟩
      · intro u hu v hv huv
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
        exact ⟨huv, common_independent hG ab (hp i).1 (hp i).2 (hp j).1 (hp j).2⟩
      · intro u hu v hv huv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
        exact ⟨huv, fun ad => (Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2 hx)
          ((mem _ _).mpr ad.symm)⟩
    have size : (left ∪ right).card ≤ 4 := by
      by_contra! big
      exact hI.mono big _ ⟨full, rfl⟩
    simpa only [Finset.card_union_of_disjoint sep, left, right, Finset.card_map, missed] using size
  have pole (v : Fin 25) (hv : ∀ i, G.Adj v (p i)) (hvout : ∀ x, v ≠ f x) :
      (∀ t, C.IsNClique 3 t → ¬ t ⊆ around v) ∧
      (∀ i, C.IsIndepSet (↑(around v ∩ around (p i)) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t (around v)) := by
    refine ⟨triangle v, ?_, ?_⟩
    · intro i x hx y hy _
      obtain ⟨hxv, hxi⟩ := Finset.mem_inter.mp hx
      obtain ⟨hyv, hyi⟩ := Finset.mem_inter.mp hy
      exact common_independent hG (hv i) ((mem _ _).mp hxv) ((mem _ _).mp hxi)
        ((mem _ _).mp hyv) ((mem _ _).mp hyi)
    · intro t ht dis
      apply hI _ ((send_clique embc ht).insert (a := v) ?_)
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
      exact ⟨hvout x, fun ad => Finset.disjoint_left.mp dis hx ((mem _ _).mpr ad)⟩
  have hA := pole a (fun i => (hp i).1) (fun x => (outside x).1.symm)
  have hB := pole b (fun i => (hp i).2) (fun x => (outside x).2.1.symm)
  have hd : Disjoint (around a) (around b) := by
    refine Finset.disjoint_left.mpr ?_
    intro x xa xb
    have ax := (mem _ _).mp xa
    have bx := (mem _ _).mp xb
    have four : Gᶜ.IsNClique 4 pages := by
      refine ⟨?_, by simp [pages]⟩
      intro u hu v hv huv
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
      exact ⟨huv, common_independent hG ab (hp i).1 (hp i).2 (hp j).1 (hp j).2⟩
    apply hI _ (four.insert (a := f x) ?_)
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact ⟨off_page x i, common_independent hG ab ax bx (hp i).1 (hp i).2⟩
  have hsize : (around a).card ≤ 6 := by
    have hsub : (around a).map f ∪ insert b pages ⊆ G.neighborFinset a := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h
        exact (G.mem_neighborFinset _ _).mpr ((mem a x).mp hx)
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact (G.mem_neighborFinset _ _).mpr ab
        · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
          exact (G.mem_neighborFinset _ _).mpr (hp i).1
    have hdisj : Disjoint ((around a).map f) (insert b pages) := by
      refine Finset.disjoint_left.mpr ?_
      intro z hz1 hz2
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz1
      rcases Finset.mem_insert.mp hz2 with h | h
      · exact (outside x).2.1 h
      · exact (outside x).2.2 h
    have hpages : pages.card = 4 := by simp [pages]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_insert_of_notMem hb,
      hpages, card_neighborFinset_eq_degree] at hle
    omega
  have hC4' : C.CliqueFree 4 := CliqueFree.comap emb.isContained hG
  have hC5 := R45BookCones.compl_cliqueFree_five independent
  have hN13 : ∀ i, (around (p i)).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ around (p i) :=
    fun i => ⟨R45BookCones.page_card_le_thirteen hC5 (fun i => triangle (p i)) i, triangle (p i)⟩
  have hcover := R45BookCones.cover_all independent
  have dispatch : ∀ S T : Finset (Fin 19),
      ((∀ t, C.IsNClique 3 t → ¬ t ⊆ S) ∧
        (∀ i, C.IsIndepSet (↑(S ∩ around (p i)) : Set (Fin 19))) ∧
        (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t S)) →
      ((∀ t, C.IsNClique 3 t → ¬ t ⊆ T) ∧
        (∀ i, C.IsIndepSet (↑(T ∩ around (p i)) : Set (Fin 19))) ∧
        (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t T)) →
      Disjoint S T → S.card ≤ T.card → S.card ≤ 6 → False := by
    intro S T hS hT hST hab h6
    have ha2 : 2 ≤ S.card := R45BookCones.cone_card_ge_two hC4' hS.2.2
    have hb8 : T.card ≤ 8 := R45BookCones.disjoint_cone_card_le_eight hT.1 hS.2.2 hST.symm
    have hint : ∀ i, (S ∩ around (p i)).card ≤ 3 ∧ (T ∩ around (p i)).card ≤ 3 := fun i =>
      ⟨R45BookCones.inter_page_le_three hS.2.1 hT.2.2 hST i,
       R45BookCones.inter_page_le_three hT.2.1 hS.2.2 hST.symm i⟩
    have hcases : (2 ≤ S.card ∧ S.card ≤ 3) ∨ (4 ≤ S.card ∧ S.card ≤ 5) ∨ S.card = 6 := by omega
    rcases hcases with ⟨hl, hu⟩ | ⟨hl, hu⟩ | heq6
    · exact h1 C (fun i => around (p i)) hC4' hC5 hN13 hcover independent S T hS hT hST hl hu
        hab hb8 hint
    · exact h2 C (fun i => around (p i)) hC4' hC5 hN13 hcover independent S T hS hT hST hl hu
        hab hb8 hint
    · exact h3 C (fun i => around (p i)) hC4' hC5 hN13 hcover independent S T hS hT hST heq6
        hab hb8 hint
  rcases le_total (around a).card (around b).card with hle | hle
  · exact dispatch _ _ hA hB hd hle hsize
  · exact dispatch _ _ hB hA hd.symm hle (hle.trans hsize)

end R45Extremal
end

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R2

/-- Regime 1 of R2.H2.R1 (verbatim): smaller cone has cardinality `2` or `3`. -/
def H1 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)),
    C.CliqueFree 4 → Cᶜ.CliqueFree 5 →
    (∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i) →
    (∀ v : Fin 19, ∃ i, v ∈ N i) →
    (∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) →
    let cone := fun X : Finset (Fin 19) =>
      (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
      (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    ∀ X Y : Finset (Fin 19), cone X → cone Y → Disjoint X Y →
      2 ≤ X.card → X.card ≤ 3 → X.card ≤ Y.card → Y.card ≤ 8 →
      (∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) → False

/-- Regime 2 of R2.H2.R1 (verbatim): smaller cone has cardinality `4` or `5`. -/
def H2 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)),
    C.CliqueFree 4 → Cᶜ.CliqueFree 5 →
    (∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i) →
    (∀ v : Fin 19, ∃ i, v ∈ N i) →
    (∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) →
    let cone := fun X : Finset (Fin 19) =>
      (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
      (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    ∀ X Y : Finset (Fin 19), cone X → cone Y → Disjoint X Y →
      4 ≤ X.card → X.card ≤ 5 → X.card ≤ Y.card → Y.card ≤ 8 →
      (∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) → False

/-- Regime 3 of R2.H2.R1 (verbatim): smaller cone has cardinality `6`. -/
def H3 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)),
    C.CliqueFree 4 → Cᶜ.CliqueFree 5 →
    (∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i) →
    (∀ v : Fin 19, ∃ i, v ∈ N i) →
    (∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) →
    let cone := fun X : Finset (Fin 19) =>
      (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
      (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    ∀ X Y : Finset (Fin 19), cone X → cone Y → Disjoint X Y →
      X.card = 6 → X.card ≤ Y.card → Y.card ≤ 8 →
      (∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) → False

/-- Extremal book edge: no `(4,5)`-graph on 25 vertices has an edge `a b` with four common
neighbours such that every edge with four common neighbours has both end degrees at least 12,
a smaller end degree at least that of `a b`, and, on a tie, a larger end degree at most that
of `a b`. -/
def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    ∀ a b, G.Adj a b → 4 ≤ (G.neighborFinset a ∩ G.neighborFinset b).card →
    (∀ c d, G.Adj c d → 4 ≤ (G.neighborFinset c ∩ G.neighborFinset d).card →
      12 ≤ G.degree c ∧ 12 ≤ G.degree d ∧
      (min (G.degree a) (G.degree b) < min (G.degree c) (G.degree d) ∨
        (min (G.degree a) (G.degree b) = min (G.degree c) (G.degree d) ∧
          max (G.degree c) (G.degree d) ≤ max (G.degree a) (G.degree b)))) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1.H4 := by
  intro h1 h2 h3 h4 C N hC4 _ hN13 _ hcov cone X Y hX hY hdis _ _ _ _ _
  classical
  obtain ⟨G, hG, hI, u, w, uw, p, hp⟩ :=
    R45Extremal.reconstruct C N hC4 (fun i => (hN13 i).2) hcov X Y hX hY hdis
  let E := (Finset.univ : Finset (Fin 25 × Fin 25)).filter
    (fun e => G.Adj e.1 e.2 ∧ 4 ≤ (G.neighborFinset e.1 ∩ G.neighborFinset e.2).card)
  have huw : (u, w) ∈ E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, uw, ?_⟩
    have hsub : Finset.univ.map p ⊆ G.neighborFinset u ∩ G.neighborFinset w := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
      simp [(hp i).1, (hp i).2]
    simpa using Finset.card_le_card hsub
  obtain ⟨⟨a, b⟩, habE, hmin⟩ := E.exists_min_image
    (fun e => 32 * min (G.degree e.1) (G.degree e.2) + (24 - max (G.degree e.1) (G.degree e.2)))
    ⟨_, huw⟩
  obtain ⟨-, ab, hab⟩ := Finset.mem_filter.mp habE
  have deg24 : ∀ v, G.degree v ≤ 24 := fun v => by
    have := G.degree_lt_card_verts v
    simp only [Fintype.card_fin] at this
    omega
  by_cases hlow : ∃ c d, G.Adj c d ∧ 4 ≤ (G.neighborFinset c ∩ G.neighborFinset d).card ∧
      G.degree c ≤ 11
  · obtain ⟨c, d, cd, hcd, hc⟩ := hlow
    obtain ⟨q, hq⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 4)
      (s := G.neighborFinset c ∩ G.neighborFinset d) (by rw [Fintype.card_fin]; exact hcd)
    refine R45Extremal.exclude_low h1 h2 h3 G hG hI cd q (fun i => ?_) hc
    simpa using hq ⟨i, rfl⟩
  · push_neg at hlow
    refine h4 G hG hI a b ab hab (fun c d cd hcd => ?_)
    have hc := hlow c d cd hcd
    have hd := hlow d c cd.symm (by rwa [Finset.inter_comm])
    have hm := hmin (c, d) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, cd, hcd⟩)
    have := deg24 a
    have := deg24 b
    have := deg24 c
    have := deg24 d
    simp only at hm
    refine ⟨by omega, by omega, by omega⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R2
